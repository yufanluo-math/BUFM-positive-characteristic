import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Artinian.Module
import CoreBatch00312
import CoreBatch00302
import Mathlib.RingTheory.Flat.Basic
import BUFM.TateLaws
import BUFM.LocalPrescription
import BUFM.FinitePontryagin
import BUFM.ArtinEvaluation
import BUFM.CompactDecomposition
import CoreBatch00308


-- Positive.TensorOfSeparableFields
section



/-! # Extending a finite separable field gives a finite product of fields -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 350000

structure FieldProduct (A : Type u) [CommRing A] where
  I : Type u
  [finite : Finite I]
  F : I → Type u
  [field : ∀ t, Field (F t)]
  [zero : ∀ t, CharZero (F t)]
  iso : A ≃+* ∀ t, F t

attribute [instance] FieldProduct.finite FieldProduct.field FieldProduct.zero

namespace FieldProduct

def of_artinian (E A : Type u) [Field E] [CharZero E] [CommRing A] [Algebra E A]
    [IsArtinianRing A] [IsReduced A] : FieldProduct A where
  I := MaximalSpectrum A
  F t := A ⧸ t.asIdeal
  field t := Ideal.Quotient.field t.asIdeal
  zero t := charZero_of_injective_algebraMap (algebraMap E (A ⧸ t.asIdeal)).injective
  iso := IsArtinianRing.equivPi A

def baseChange (k : Type v) [Field k] [CharZero k] (E F : Type u)
    [Field E] [Field F] [Algebra k E] [Algebra k F] [Module.Finite k F] :
    FieldProduct (E ⊗[k] F) := by
  haveI := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI := Algebra.FormallyUnramified.of_isSeparable k F
  haveI := IsArtinianRing.of_finite E (E ⊗[k] F)
  haveI := Algebra.FormallyUnramified.isReduced_of_field E (E ⊗[k] F)
  exact of_artinian E _

end FieldProduct

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.RationalPeriodAlgebra
section



/-! # A single rational period ring before changing coefficients -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 350000

/-- A single rational period ring with its fixed field. In the crystalline
case these are B_cris and the maximal unramified subfield of the local field. -/
structure RationalPeriods (k : Type v) [Field k] (G : Type u) [Group G] where
  R : Type u
  [ring : CommRing R]
  [nt : Nontrivial R]
  [base : Algebra k R]
  σ : G →* (R ≃ₐ[k] R)
  F : Type u
  [field : Field F]
  [scalars : Algebra k F]
  [finite : Module.Finite k F]
  j : F →ₐ[k] R
  fixed : ∀ x, (∀ g, σ g x = x) ↔ ∃ y, j y = x

attribute [instance] RationalPeriods.ring RationalPeriods.nt RationalPeriods.base
  RationalPeriods.field RationalPeriods.scalars RationalPeriods.finite

namespace RationalPeriods

open ScalarExtension
variable {k : Type v} [Field k] {G : Type u} [Group G] (B : RationalPeriods k G)
    (E : Type u) [Field E] [Algebra k E]

def inc : E ⊗[k] B.F →ₐ[E] E ⊗[k] B.R := extend E B.j

theorem inc_injective : Function.Injective (B.inc E) :=
  ScalarExtension.injective _ B.j.injective

theorem fixed_after_extension (x : E ⊗[k] B.R) :
    letI := action E B.σ
    (∀ g : G, g • x = x) ↔ ∃ y, B.inc E y = x :=
  invariant (fun g ↦ (B.σ g).toAlgHom) B.j B.j.injective B.fixed x

theorem includes_coefficients : Function.Injective (algebraMap E (E ⊗[k] B.R)) :=
  Algebra.TensorProduct.includeLeft_injective (S:=E) (A:=E) (algebraMap k B.R).injective

end RationalPeriods

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.PeriodAlgebraCoefficientChange
section




/-! # Deriving the crystalline fixed algebra over the coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 350000

namespace RationalPeriods

open ScalarExtension
variable {k : Type v} [Field k] {G : Type u} [Group G] (B : RationalPeriods k G)
    (E : Type u) [Field E] [Algebra k E]

variable {O : Type u} [CommRing O]

def realize (D : FieldProduct (E ⊗[k] B.F)) (i : O →+* E) (hi : Function.Injective i) :
    RingData G O where
  R := E ⊗[k] B.R
  action := action E B.σ
  i := (algebraMap E _).comp i
  inj := (B.includes_coefficients E).comp hi
  fixed := fun g x ↦ ScalarExtension.fixed E B.σ g (i x)
  I := D.I
  F := D.F
  j := (B.inc E).toRingHom.comp D.iso.symm.toRingHom
  injective := (B.inc_injective E).comp D.iso.symm.injective
  invariant := by
    intro x
    apply (B.fixed_after_extension E x).trans
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨D.iso y,?_⟩
      change B.inc E (D.iso.symm (D.iso y)) = _
      rw [D.iso.symm_apply_apply]
    rintro ⟨y,hy⟩
    exact ⟨D.iso.symm y,hy⟩

def coefficients [CharZero k] (i : O →+* E) (hi : Function.Injective i) : RingData G O :=
  B.realize E (FieldProduct.baseChange k E B.F) i hi

end RationalPeriods

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.CohomologyDescent
section


/-! # Descending maps from cycles through a surjective class map -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

def descent (q : X →+ Y) (hq : Function.Surjective q) (f : X →+ Z)
    (hf : ∀ x, q x = 0 → f x = 0) : Y →+ Z :=
  q.liftOfSurjective hq ⟨f,fun x h ↦ hf x h⟩

theorem descent_apply (q : X →+ Y) (hq : Function.Surjective q) (f : X →+ Z)
    (hf : ∀ x, q x = 0 → f x = 0) (x : X) : descent q hq f hf (q x) = f x := by
  simp [descent]

variable {B C : AddSubgroup X}
abbrev coho (B C : AddSubgroup X) := (toClasses B C).range
abbrev cl (B C : AddSubgroup X) : C →+ coho B C := (toClasses B C).rangeRestrict

theorem onto (B C : AddSubgroup X) : Function.Surjective (cl B C) :=
  AddMonoidHom.rangeRestrict_surjective _

theorem zero_iff (x : C) : cl B C x = 0 ↔ x.val ∈ B :=
  ⟨fun h ↦ (QuotientAddGroup.eq_zero_iff x.val).mp (congrArg Subtype.val h),
    fun h ↦ Subtype.ext ((QuotientAddGroup.eq_zero_iff x.val).mpr h)⟩

theorem same_iff (x y : C) : cl B C x = cl B C y ↔ x.val - y.val ∈ B := by
  rw [← sub_eq_zero,← map_sub,zero_iff]
  rfl

theorem classes_finite (B C : AddSubgroup X) [Finite C] : Finite (coho B C) :=
  Finite.of_surjective _ (onto B C)

end BUFM.CompactSupport.Segment

end
end


-- Positive.FirstLocalization
section


/-! # Global and local degree-one classes and the localization homomorphism -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}

set_option synthInstance.maxHeartbeats 90000

abbrev HOne (A : Action G M) : Type u := ↥(classes A (cocycles A))
abbrev qOne (A : Action G M) := cl (dZero A).range (cocycles A)
abbrev LOne (A : Action G M) (S : Places G V) := ∀ v, HOne (A.comp (S.i v))
abbrev LZOne (A : Action G M) (S : Places G V) := ∀ v, ↥(cocycles (A.comp (S.i v)))

def localOne (A : Action G M) (S : Places G V) : LZOne A S →+ LOne A S where
  toFun z v := qOne _ (z v)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem localOne_onto (A : Action G M) (S : Places G V) :
    Function.Surjective (localOne A S) := by
  intro z
  choose y hy using fun v ↦ onto _ _ (z v)
  exact ⟨y,funext hy⟩

def resOne (A : Action G M) (S : Places G V) : cocycles A →+ LZOne A S where
  toFun x v := ⟨x.val ∘ S.i v, Z₁.restrict x.property S v⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem resOne_vanish (x : cocycles A) (h : qOne A x = 0) :
    localOne A S (resOne A S x) = 0 := by
  obtain ⟨m,hm⟩ := (zero_iff x).mp h
  exact funext fun v ↦ (zero_iff (B := (dZero (A.comp (S.i v))).range) (resOne A S x v)).mpr
    ⟨m,congrArg (fun f ↦ f ∘ S.i v) hm⟩

def locOne (A : Action G M) (S : Places G V) : HOne A →+ LOne A S :=
  descent (qOne A) (onto _ _) ((localOne A S).comp (resOne A S)) resOne_vanish

theorem locOne_apply (x : cocycles A) :
    locOne A S (qOne A x) = localOne A S (resOne A S x) := descent_apply _ _ _ _ x

end BUFM.CompactSupport.Segment

end
end


-- Positive.CompactConnectingOne
section



/-! # The connecting homomorphism from local degree one -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

abbrev qc (A : Action G M) (S : Places G V) :=
  cl (boundaries A S) (compactCycles A S)

def includeOne (A : Action G M) (S : Places G V) : LZOne A S →+ compactCycles A S where
  toFun z := ⟨embed S (fun v ↦ (z v).val),embed_cycle (fun v ↦ (z v).property)⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero _).symm rfl)

theorem includeOne_vanish (z : LZOne A S) (h : localOne A S z = 0) :
    qc A S (includeOne A S z) = 0 := by
  have hn (v : V) : ∃ x, dZero (A.comp (S.i v)) x = (z v).val :=
    (zero_iff (B := (dZero (A.comp (S.i v))).range) (z v)).mp (congrFun h v)
  choose x hx using hn
  rw [qc,zero_iff]
  refine ⟨0,IsLocallyConstant.const _, -x,Prod.ext ?_ ?_⟩
  · funext g k
    exact (by simp [d₁] : (0 : M) = d₁ A 0 g k)
  funext v g
  change (z v).val g = 0 - d₀ (A.comp (S.i v)) (-x v) g
  rw [← hx v]
  simp [dZero,d₀]
  abel

def connectOne (A : Action G M) (S : Places G V) : LOne A S →+ HcTwo A S :=
  descent (localOne A S) (localOne_onto A S)
    ((qc A S).comp (includeOne A S)) includeOne_vanish

theorem connectOne_apply (z : LZOne A S) :
    connectOne A S (localOne A S z) = qc A S (includeOne A S z) := descent_apply _ _ _ _ _

end BUFM.CompactSupport.Segment

end
end


-- Positive.ExactAtLocalOne
section


/-! # Exactness of the cone sequence at the product of the local first cohomology groups -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

theorem local_one_exact (A : Action G M) (S : Places G V) :
    (connectOne A S).ker = (locOne A S).range := by
  ext z
  obtain ⟨y,rfl⟩ := localOne_onto A S z
  rw [AddMonoidHom.mem_ker,connectOne_apply,qc,zero_iff]
  constructor
  · rintro ⟨f,hf,x,he⟩
    have hz : Z₁ A f := ⟨hf,fun g k ↦ congrFun (congrFun (congrArg Prod.fst he.symm) g) k⟩
    let t : cocycles A := ⟨f,hz⟩
    refine ⟨qOne A t,?_⟩
    rw [locOne_apply]
    funext v
    apply (same_iff (B := (dZero (A.comp (S.i v))).range) (resOne A S t v) (y v)).mpr
    refine ⟨x v,?_⟩
    funext g
    have hu : (y v).val g = f (S.i v g) - d₀ (A.comp (S.i v)) (x v) g :=
      congrFun (congrFun (congrArg Prod.snd he) v) g
    change d₀ _ _ _ = f (S.i v g) - (y v).val g
    rw [hu,sub_sub_cancel]
  · rintro ⟨w,hw⟩
    obtain ⟨t,rfl⟩ := onto _ _ w
    rw [← zero_iff,← show connectOne A S (localOne A S y) = _ from connectOne_apply y]
    change connectOne A S (localOne A S y) = 0
    rw [← hw,locOne_apply,connectOne_apply,qc,zero_iff]
    refine ⟨t.val,t.property.1,0,Prod.ext ?_ ?_⟩
    · funext g k
      exact (t.property.2 g k).symm
    funext v g
    change t.val (S.i v g) = t.val (S.i v g) - d₀ (A.comp (S.i v)) 0 g
    simp [d₀]

end BUFM.CompactSupport.Segment

end
end


-- Positive.StrictLocalizationKernel
section


/-! # The first localization kernel is exactly the group of strict classes -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

theorem locOne_strict (x : cocycles A) :
    locOne A S (qOne A x) = 0 ↔ x.val ∈ strictCycles A S := by
  rw [locOne_apply,strict_iff]
  constructor
  · intro h
    refine ⟨x.property,fun v ↦ ?_⟩
    exact (zero_iff (B := (dZero (A.comp (S.i v))).range) (resOne A S x v)).mp (congrFun h v)
  · rintro ⟨_,h⟩
    exact funext fun v ↦ (zero_iff (B := (dZero (A.comp (S.i v))).range)
      (resOne A S x v)).mpr (h v)

theorem strict_order (A : Action G M) (S : Places G V) :
    Nat.card (locOne A S).ker = Nat.card (strictClasses A S) := by
  have h (x : HOne A) : x ∈ (locOne A S).ker ↔ x.val ∈ strictClasses A S := by
    obtain ⟨x,rfl⟩ := onto _ _ x
    rw [AddMonoidHom.mem_ker,locOne_strict]
    refine ⟨fun hx ↦ ⟨⟨x.val,hx⟩,rfl⟩,?_⟩
    rintro ⟨y,he⟩
    let z : cocycles A := ⟨y.val,(strict_iff.mp y.property).1⟩
    have ez : qOne A z = qOne A x := Subtype.ext he
    exact (locOne_strict x).mp (ez ▸ (locOne_strict z).mpr y.property)
  have j : strictClasses A S ≤ classes A (cocycles A) := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨y.val,(strict_iff.mp y.property).1⟩,rfl⟩
  apply Nat.card_congr
  exact {
    toFun x := ⟨x.val.val,(h x.val).mp x.property⟩
    invFun y := ⟨⟨y.val,j y.property⟩,(h _).mpr y.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

end BUFM.CompactSupport.Segment

end
end


-- Positive.ChangeOfConeCoordinates
section


/-! # Transport of cohomology under negation of the local term -/
noncomputable section
namespace BUFM.CompactSupport.Segment.Lim
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
variable {G V M W : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup W]

variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]

abbrev sign (X Y : Type u) [AddCommGroup X] [AddCommGroup Y] : X × Y ≃+ X × Y :=
  (AddEquiv.refl X).prodCongr (AddEquiv.neg Y)

theorem sign_sign (x : X × Y) : sign X Y (sign X Y x) = x :=
  Prod.ext rfl (neg_neg _)

abbrev changed (C : AddSubgroup (X × Y)) :=
  C.comap (sign X Y).toAddMonoidHom

def forward (C : AddSubgroup (X × Y)) : changed C →+ C :=
  ((sign X Y).toAddMonoidHom.comp (changed C).subtype).codRestrict C fun x ↦ x.property

def reverse (C : AddSubgroup (X × Y)) : C →+ changed C :=
  ((sign X Y).toAddMonoidHom.comp C.subtype).codRestrict (changed C) fun x ↦ by
    change sign X Y (sign X Y x.val) ∈ C
    rw [sign_sign]
    exact x.property

theorem forward_reverse (C : AddSubgroup (X × Y)) (x : C) :
    forward C (reverse C x) = x := Subtype.ext (sign_sign x.val)

variable (B C : AddSubgroup (X × Y))

abbrev inCoordinates := coho (changed B) (changed C)

def toPositive : inCoordinates B C →+ coho B C :=
  descent _ (onto (changed B) (changed C)) ((cl B C).comp (forward C))
    (fun x h ↦ (zero_iff _).mpr ((zero_iff x).mp h))

theorem toPositive_apply (x : changed C) :
    toPositive B C (cl (changed B) (changed C) x) = cl B C (forward C x) := by
  unfold toPositive
  rw [descent_apply]
  rfl

def identify : inCoordinates B C ≃+ coho B C :=
  AddEquiv.ofBijective (toPositive B C) (by
    constructor
    · intro x y h
      obtain ⟨x,rfl⟩ := onto _ _ x
      obtain ⟨y,rfl⟩ := onto _ _ y
      rw [toPositive_apply,toPositive_apply,same_iff] at h
      rw [same_iff]
      change sign X Y (x.val - y.val) ∈ B
      rw [map_sub]
      exact h
    · intro y
      obtain ⟨x,rfl⟩ := onto _ _ y
      refine ⟨cl (changed B) (changed C) (reverse C x),?_⟩
      rw [toPositive_apply,forward_reverse])

theorem identify_apply (x : changed C) :
    identify B C (cl (changed B) (changed C) x) = cl B C (forward C x) :=
  toPositive_apply B C x

theorem inverse_apply (x : C) :
    (identify B C).symm (cl B C x) = cl (changed B) (changed C) (reverse C x) := by
  apply (identify B C).injective
  rw [AddEquiv.apply_symm_apply,identify_apply,forward_reverse]

end BUFM.CompactSupport.Segment.Lim

end
end


-- Positive.FractionCharacter
section


/-! # The rational character of a finite cyclic group -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport

def fraction (n : ℕ) [NeZero n] : ZMod n →+ Circle :=
  ZMod.lift n ⟨zmultiplesHom Circle ((1/(n : ℚ) : ℚ) : Circle),by
    rw [zmultiplesHom_apply,natCast_zsmul]
    haveI : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
    have h := addOrderOf_nsmul_eq_zero ((1/(n : ℚ) : ℚ) : Circle)
    rw [AddCircle.addOrderOf_period_div (p := (1:ℚ)) (NeZero.pos n)] at h
    exact h⟩

theorem fraction_apply {n : ℕ} [NeZero n] (x : ZMod n) :
    fraction n x = ((x.val / (n : ℚ) : ℚ) : Circle) := by
  have e : ((ZMod.lift n).symm (fraction n)).val =
      zmultiplesHom Circle ((1/(n : ℚ) : ℚ) : Circle) := by
    unfold fraction
    rw [Equiv.symm_apply_apply]
  have eq := DFunLike.congr_fun e (x.val : ℤ)
  change fraction n (((x.val : ℤ)) : ZMod n) = (x.val : ℤ) • ((1/(n : ℚ) : ℚ) : Circle) at eq
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,natCast_zsmul,← AddCircle.coe_nsmul,
    nsmul_eq_mul,← mul_div_assoc,mul_one] at eq
  exact eq

end BUFM.Primes.NormSymbol

end
end


-- Positive.RootsAndExponents
section


/-! # Coordinates on the Tate coefficient attached to a primitive root -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable {ζ : AlgebraicClosure K}

def element (h : IsPrimitiveRoot ζ (p^b)) : Mu K p b := by
  let u := Units.mk0 ζ (h.ne_zero (NeZero.ne _))
  refine ⟨Additive.ofMul u,?_⟩
  change p^b • Additive.ofMul u = 0
  apply Additive.toMul.injective
  rw [toMul_nsmul]
  exact Units.ext ((Units.val_pow_eq_pow_val u _).trans h.pow_eq_one)

def expRoot (h : IsPrimitiveRoot ζ (p^b)) : ZMod (p^b) →+ Mu K p b where
  toFun r := r • element h
  map_zero' := zero_smul _ _
  map_add' r s := add_smul r s _

def valMu (x : Mu K p b) := (Additive.toMul x.val).val

omit [Fact p.Prime] in
theorem valMu_injective : Function.Injective (valMu (K := K) (p := p) (b := b)) :=
  fun _ _ e ↦ Subtype.ext (Additive.toMul.injective (Units.ext e))

theorem scalar_valMu (x : Mu K p b) (r : ZMod (p^b)) :
    valMu (r • x) = valMu x ^ r.val := by
  have e : r • x = r.val • x := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p^b)),ZMod.natCast_zmod_val]
  rw [e,valMu,AddSubgroup.coe_nsmul,toMul_nsmul,Units.val_pow_eq_pow_val]
  rfl

theorem exp_val (h : IsPrimitiveRoot ζ (p^b)) (r : ZMod (p^b)) :
    valMu (expRoot h r) = ζ ^ r.val := scalar_valMu (element h) r

omit [Fact p.Prime] in
theorem val_power (x : Mu K p b) : valMu x ^ (p^b) = 1 := by
  rw [valMu,← Units.val_pow_eq_pow_val,← toMul_nsmul, show p^b • x.val = 0 from x.property]
  rfl

def identify (h : IsPrimitiveRoot ζ (p^b)) : ZMod (p^b) ≃+ Mu K p b :=
  AddEquiv.ofBijective (expRoot h) (by
    constructor
    · intro x y e
      have he := congrArg valMu e
      rw [exp_val,exp_val] at he
      exact ZMod.val_injective _ (h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he)
    intro x
    obtain ⟨n,hn,e⟩ := h.eq_pow_of_pow_eq_one (val_power x)
    exact ⟨n,valMu_injective (by rw [exp_val,ZMod.val_natCast_of_lt hn,e])⟩)

end BUFM.Primes.NormSymbol

end
end


-- Positive.CyclicNormSymbol
section



/-! # The cyclic norm-residue formula for a character and a Kummer class -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable {ζ : AlgebraicClosure K}
variable {G V : Type u} [Group G] [TopologicalSpace G] {S : Places G V}
  {v : V} {ε : G →* ℤ_[p]} {l : S.D v →* GK K}
  {t : ClassTrace (Tate K ε b) S} {ξ : AlgebraicClosure K} {x : S.D v}

def normCup (D : Action G (Mu K p b)) (S : Places G V) (v : V)
    (χ : S.D v → ZMod (p^b)) (r : S.D v → Mu K p b) (g h : S.D v) :=
  χ g • D (S.i v g) (r h)

def Formula (t : ClassTrace (Tate K ε b) S) (v : V) (l : S.D v →* GK K)
    (ξ : AlgebraicClosure K) (x : S.D v) : Prop :=
  ∀ β : AlgebraicClosure K, β^(p^b) = ξ →
    ∀ r : S.D v → Mu K p b, (∀ g, actOn (l g) β = valMu (r g) * β) →
      ∀ χ : S.D v → ZMod (p^b), IsLocallyConstant χ →
        (∀ g h, χ (g*h) = χ g + χ h) →
        ∀ hc : LocalTwo (Tate K ε b) S v (normCup (Tate K ε b) S v χ r),
          t.atPlace v _ hc = fraction (p^b) (χ x)

theorem scalar_exchange (h : IsPrimitiveRoot ζ (p^b)) (a : ZMod (p^b)) (x : Mu K p b) :
    a • x = (identify h).symm x • expRoot h a := by
  obtain ⟨y,rfl⟩ := (identify h).surjective x
  rw [AddEquiv.symm_apply_apply]
  exact smul_comm a y (element h)

theorem cup_exchange (h : IsPrimitiveRoot ζ (p^b))
    (z : S.D v → Mu K p b) (k : S.D v → ZMod (p^b)) :
    cup₁ ((1 : Action G (Mu K p b)).comp (S.i v)) ((Tate K ε b).comp (S.i v))
      z (scalarCocycle (Additive (AlgebraicClosure K)ˣ) k) =
    normCup (Tate K ε b) S v (fun g ↦ (identify h).symm (z g)) (fun g ↦ expRoot h (k g)) := by
  funext g j
  change Tate K ε b (S.i v g) (k j • z g) = _
  rw [scalar_exchange h,ZMod.map_smul]
  rfl

end BUFM.Primes.NormSymbol

end
end


-- Positive.BocksteinCarries
section



/-! # Continuity of radical orbits and an integral lift of the connecting map -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable {ζ : AlgebraicClosure K}
variable {D : Type u} [Group D] [TopologicalSpace D] {n : ℕ} [NeZero n]
    {l : D →* GK K} {χ : D → ZMod n} {β ξ : AlgebraicClosure K}

theorem radical_lc (x : AlgebraicClosure K) :
    IsLocallyConstant (fun g : GK K ↦ actOn g x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  let E := IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K))
  haveI := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := K) x)
  refine ⟨_,E.fixingSubgroup_isOpen.leftCoset g,⟨1,E.fixingSubgroup.one_mem',mul_one g⟩,?_⟩
  rintro _ ⟨h,hh,rfl⟩
  exact congrArg (actOn g) ((E.mem_fixingSubgroup_iff h).mp hh x
    (IntermediateField.mem_adjoin_simple_self K x))

def carry (χ : D → ZMod n) (g h : D) : ℕ := ((χ g).val + (χ h).val) / n

omit [TopologicalSpace D] in
theorem carry_identity (e : ∀ g h, χ (g*h) = χ g + χ h) (g h : D) :
    (χ (g*h)).val + n * carry χ g h = (χ g).val + (χ h).val := by
  rw [e,ZMod.val_add,carry,Nat.mod_add_div]

def adjustment (l : D →* GK K) (χ : D → ZMod n) (β : AlgebraicClosure K) (g : D) :=
  actOn (l g) β ^ (χ g).val

omit [NeZero n] in
theorem adjustment_lc (hl : Continuous l) (hc : IsLocallyConstant χ) :
    IsLocallyConstant (adjustment l χ β) :=
  ((radical_lc β).comp_continuous hl).comp₂ hc (fun t r ↦ t ^ r.val)

end BUFM.Primes.NormSymbol

end
end


-- Positive.KummerCoboundary
section


/-! # The Kummer pairing and the Bockstein pairing differ by a continuous coboundary -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable {ζ : AlgebraicClosure K}
variable {D : Type u} [Group D] [TopologicalSpace D] {n : ℕ} [NeZero n]
    {l : D →* GK K} {χ : D → ZMod n} {β ξ : AlgebraicClosure K}

omit [TopologicalSpace D] in
theorem correction_eq (he : β^n = ξ) (hf : ∀ g, actOn (l g) ξ = ξ)
    (e : ∀ g h, χ (g*h) = χ g + χ h)
    {r : D → AlgebraicClosure K} (hr : ∀ g, actOn (l g) β = r g * β)
    (g h : D) :
    actOn (l g) (r h) ^ (χ g).val * adjustment l χ β g *
      actOn (l g) (adjustment l χ β h) =
        ξ ^ carry χ g h * adjustment l χ β (g*h) := by
  have a : actOn (l (g*h)) β = actOn (l g) (actOn (l h) β) := by rw [map_mul]; rfl
  have b : actOn (l (g*h)) β ^ n = ξ := by rw [← map_pow,he,hf]
  unfold adjustment
  rw [← mul_pow,← map_mul,← hr h,← a,map_pow,← a,← pow_add,← carry_identity e,
    pow_add,pow_mul,b,mul_comm]

omit [TopologicalSpace D] [NeZero n] in
theorem correction_ne (hb : β ≠ 0) (g : D) : adjustment l χ β g ≠ 0 :=
  pow_ne_zero _ ((map_ne_zero _).mpr hb)

end BUFM.Primes.NormSymbol

end
end


-- Positive.ArtinEvaluationBySymbol
section


/-! # Passage from a cyclic character to the original scalar-valued cocycle -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Reduction
variable {K : Type u} [Field K]  {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000
variable {ζ : AlgebraicClosure K}
variable {G V : Type u} [Group G] [TopologicalSpace G] {S : Places G V}
  {v : V} {ε : G →* ℤ_[p]} {l : S.D v →* GK K}
  {t : ClassTrace (Tate K ε b) S} {ξ : AlgebraicClosure K} {x : S.D v}

theorem same_trace {c d : S.D v → S.D v → Mu K p b} (e : c = d)
    (h : LocalTwo (Tate K ε b) S v c) :
    t.atPlace v c h = t.atPlace v d (e ▸ h) := by
  subst d
  rfl

theorem artin_evaluation (h : Formula t v l ξ x) : ArtinEvaluation t v l ξ x := by
  intro _ β ζ he hζ k hk
  let r := fun g ↦ expRoot hζ (k g)
  have hr (g) : actOn (l g) β = valMu (r g) * β := by rw [hk,exp_val]
  refine ⟨(fraction _).comp (identify hζ).symm.toAddMonoidHom,?_⟩
  intro z hz hc
  let χ := fun g ↦ (identify hζ).symm (z g)
  have hadd (g j) : χ (g*j) = χ g + χ j := by
    unfold χ
    rw [hz.rule]
    exact map_add _ _ _
  exact (same_trace (cup_exchange hζ z k) hc).trans
    (h β he r hr χ (hz.1.comp _) hadd _)

end BUFM.Primes.NormSymbol

end
end


-- Positive.InertialRootRepresentatives
section



/-! # Inertial representatives of local torsion classes chosen at all exponents -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Ordinary Reduction
variable {K : Type u} [Field K] [NumberField K] {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000

structure Representative (R : Reciprocity w) {ξ : AlgebraicClosure K}
    (h : IsPrimitiveRoot ξ (p^a)) (x : decomp w) : Prop where
  inertia : InertiaAt w x.val
  torsion : TorsionClass p a x
  agreement : ∀ hf : ∀ g : decomp w, actOn g.val ξ = ξ,
    projection _ x = R.art (fixedOf (NeZero.pos (p^a)) h.pow_eq_one hf)

theorem representative (R : Reciprocity w) {ξ : AlgebraicClosure K}
    (h : IsPrimitiveRoot ξ (p^a)) : ∃ x : decomp w, Representative R h x := by
  by_cases hf : ∀ g : decomp w, actOn g.val ξ = ξ
  · obtain ⟨x,hx,he⟩ := R.units (fixedOf (NeZero.pos (p^a)) h.pow_eq_one hf)
    refine ⟨x,hx,torsion_of_projection ?_,fun _ ↦ he⟩
    rw [he,← map_pow,fixed_pow,map_one]
  · refine ⟨1,(inertia w).one_mem,torsion_of_projection ?_,fun h' ↦ False.elim (hf h')⟩
    rw [map_one,one_pow]

variable {G V : Type u} [Group G] [TopologicalSpace G] {S : Places G V} {v : V}
    {ε : G →* ℤ_[p]} {t : ClassTrace (Tate K ε b) S}

def Matches (t : ClassTrace (Tate K ε b) S) (v : V) (l : S.D v →* GK K)
    (j : S.D v →* decomp w) (R : Reciprocity w) : Prop :=
  ∀ u : fixedRoots w, ∀ x : S.D v,
    projection _ (j x) = R.art u → Formula t v l u.val.val x

end BUFM.Primes.NormSymbol

end
end
