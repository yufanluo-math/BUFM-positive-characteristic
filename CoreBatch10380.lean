import CoreBatch10293
import CoreBatch00737
import CoreBatch00734
import CoreBatch00101
import CoreBatch10297
import Mathlib.NumberTheory.PrimesCongruentOne
import CoreBatch10340
import CoreBatch10374
import CoreBatch10375
import BUFM.ChosenView
import CoreBatch10347


-- Positive.TheLocalFieldGeneratedByAGlobalExtension
section



/-! # The composite with a completion inside its algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
namespace Completions
open RationalSet PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
variable {L A : Type u} [Field L] [NumberField L] [Field A] [NumberField A]
    [Algebra L A] {v : Place L} {w : RootIdeal L} {C : Chart v w}
    {T : OpenNormalSubgroup (GK L)} {R : FieldView L A}

/-- Over the completion of L, adjoin the image of A given by the
chosen prolongation. For finite A/L this is the corresponding
completion of A. -/
def compositeAt (C : Chart v w) (R : FieldView L A) :
    IntermediateField (FractionRing (O v)) (Ω v) :=
  IntermediateField.adjoin _ (Set.range fun x ↦ C.i (R.subfield x))

omit [NumberField A] in
theorem fixing_composite (hw : Above w v) (C : Chart v w) (R : FieldView L A) :
    (compositeAt C R).fixingSubgroup = R.emb.range.comap C.ρ := by
  apply le_antisymm
  · intro α hα
    apply (R.mem_range _).mpr
    intro x
    apply C.i.injective
    have h : C.i (R.subfield x) ∈ compositeAt C R :=
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self x)
    exact (C.compatibility hw α _).symm.trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hα _ h)
  rw [← IntermediateField.le_iff_le,compositeAt,IntermediateField.adjoin_le_iff]
  rintro _ ⟨x,rfl⟩
  rw [SetLike.mem_coe,IntermediateField.mem_fixedField_iff]
  intro α hα
  exact (C.compatibility hw α _).trans (congrArg C.i ((R.mem_range _).mp hα x))

end Completions
end BUFM.PositiveBG

end
end


-- Positive.PrescriptionsOverTheCompletedBase
section


/-! # Finite Galois extensions of the completed base cut out by open subgroups -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
namespace Completions
open RationalSet PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
variable {L A : Type u} [Field L] [NumberField L] [Field A] [NumberField A]
    [Algebra L A] {v : Place L} {w : RootIdeal L} {C : Chart v w}
    {T : OpenNormalSubgroup (GK L)} {R : FieldView L A}

def localTarget (C : Chart v w) (T : OpenNormalSubgroup (GK L)) :
    IntermediateField (FractionRing (O v)) (Ω v) :=
  IntermediateField.fixedField (T.toSubgroup.comap C.ρ)

theorem local_open (C : Chart v w) (T : OpenNormalSubgroup (GK L)) :
    IsOpen ((T.toSubgroup.comap C.ρ) : Set (Chart.Loc v)) :=
  T.toOpenSubgroup.isOpen.preimage C.cont

theorem fixing_localTarget (C : Chart v w) (T : OpenNormalSubgroup (GK L)) :
    (localTarget C T).fixingSubgroup = T.toSubgroup.comap C.ρ :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨_,Subgroup.isClosed_of_isOpen _ (local_open C T)⟩

theorem local_galois (C : Chart v w) (T : OpenNormalSubgroup (GK L)) :
    FiniteDimensional (FractionRing (O v)) (localTarget C T) ∧
    IsGalois (FractionRing (O v)) (localTarget C T) := by
  rw [← InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois,fixing_localTarget]
  exact ⟨local_open C T,T.isNormal'.comap _⟩

end Completions
end BUFM.PositiveBG

end
end


-- Positive.EqualityOfNormalCompletions
section


/-! # Using normality to compare local fields inside one algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
namespace Completions
open RationalSet PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
variable {L A : Type u} [Field L] [NumberField L] [Field A] [NumberField A]
    [Algebra L A] {v : Place L} {w : RootIdeal L} {C : Chart v w}
    {T : OpenNormalSubgroup (GK L)} {R : FieldView L A}

theorem equal_of_iso {k E : Type u} [Field k] [Field E] [Algebra k E]
    {U V : IntermediateField k E} [Normal k U] (e : U ≃ₐ[k] V) : V = U := by
  let f : U →ₐ[k] E := V.val.comp e.toAlgHom
  refine Eq.trans ?_ (AlgHom.fieldRange_of_normal f)
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := e.surjective ⟨x,hx⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  rintro ⟨a,rfl⟩
  exact (e a).property

omit [NumberField A] in
theorem local_identification (hw : Above w v)
    (h : Nonempty (localTarget C T ≃ₐ[FractionRing (O v)] compositeAt C R)) :
    ∀ g ∈ decomp w, g ∈ R.emb.range ↔ g ∈ T.toSubgroup := by
  obtain ⟨e⟩ := h
  haveI := (local_galois C T).2
  have h₀ := congrArg IntermediateField.fixingSubgroup (equal_of_iso e)
  rw [fixing_composite hw,fixing_localTarget] at h₀
  intro g hg
  obtain ⟨α,hα⟩ := (C.onto hw).surjective ⟨g,hg⟩
  have he : C.ρ α = g := congrArg Subtype.val hα
  rw [← he]
  exact SetLike.ext_iff.mp h₀ α

omit [NumberField A] in
theorem local_split (hw : Above w v)
    (h : finrank (FractionRing (O v)) (compositeAt C R) = 1) : decomp w ≤ R.emb.range := by
  have he := congrArg IntermediateField.fixingSubgroup
    (IntermediateField.finrank_eq_one_iff.mp h)
  rw [fixing_composite hw,IntermediateField.fixingSubgroup_bot] at he
  intro g hg
  obtain ⟨α,hα⟩ := (C.onto hw).surjective ⟨g,hg⟩
  have e : C.ρ α = g := congrArg Subtype.val hα
  rw [← e]
  exact he.ge (Subgroup.mem_top α)

end Completions
end BUFM.PositiveBG

end
end


-- Positive.PrescriptionAtAllProlongations
section




/-! # Transport of a local prescription to all prolongations -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
namespace Completions
open RationalSet PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
variable {L A : Type u} [Field L] [NumberField L] [Field A] [NumberField A]
    [Algebra L A] {v : Place L} {w : RootIdeal L} {C : Chart v w}
    {T : OpenNormalSubgroup (GK L)} {R : FieldView L A}

theorem move_test {l : RootIdeal L} (hw : Above w v) (hl : Above l v)
    {g : GK L} (hg : g ∈ decomp l) :
    ∃ a ∈ decomp w, ∀ H : Subgroup (GK L), H.Normal → (g ∈ H ↔ a ∈ H) := by
  obtain ⟨s,hs⟩ := IntegralLevels.transitive v w l hw hl
  have he : l.comap (ringAt s) = w := Ideal.ext hs
  have h := IsolatingPrime.decomp_conj hg s
  rw [he] at h
  refine ⟨_,h,fun H hH ↦ ?_⟩
  exact Subgroup.mem_normalizer_iff''.mp
    (show s ∈ H.normalizer by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) g

variable [IsGalois L A]
theorem identify_everywhere (hw : Above w v)
    (h : Nonempty (localTarget C T ≃ₐ[FractionRing (O v)] compositeAt C R)) :
    ∀ l, Above l v → ∀ g ∈ decomp l, g ∈ R.emb.range ↔ g ∈ T.toSubgroup := by
  intro l hl g hg
  obtain ⟨a,ha,h₀⟩ := move_test hw hl hg
  exact (h₀ _ (normal_range R)).trans
    ((local_identification hw h _ ha).trans (h₀ _ T.isNormal').symm)

theorem split_everywhere (hw : Above w v)
    (h : finrank (FractionRing (O v)) (compositeAt C R) = 1) : SplitAt R v := by
  intro l hl g hg
  obtain ⟨a,ha,h₀⟩ := move_test hw hl hg
  exact (h₀ _ (normal_range R)).mpr (local_split hw h ha)

end Completions
end BUFM.PositiveBG

end
end


-- Positive.SolubleExtensionsAtTheActualCompletions
section


/-! # Soluble and cyclic extensions with specified completions -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
namespace Completions
open RationalSet PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
variable {L A : Type u} [Field L] [NumberField L] [Field A] [NumberField A]
    [Algebra L A] {v : Place L} {w : RootIdeal L} {C : Chart v w}
    {T : OpenNormalSubgroup (GK L)} {R : FieldView L A}

open Reduction.Avoidance
structure Prolongation (v : Place L) where
  w : RootIdeal L
  over : Above w v
  chart : Chart v w

def point (v : Place L) : Prolongation v :=
  let hw := (prime_above v).choose_spec
  ⟨_,hw,(chart_exists hw).some⟩

/-- BLGGT14, Lemmas A.2.1 and A.2.2, with the real places split.
At a finite place only a single isomorphism of local fields is
requested, with no map on absolute Galois groups. -/
structure FieldPrescriptions.{a} : Prop where
  localize : ∀ (L : Type a) [Field L] [NumberField L], RealBase L →
    ∀ B : AlgebraicField L, FiniteDimensional L B → IsGalois L B →
    ∀ S : Set (Place L), S.Finite →
    ∀ E : ∀ v : Place L, IntermediateField (FractionRing (O v)) (Ω v),
    (∀ v ∈ S, FiniteDimensional (FractionRing (O v)) (E v) ∧ IsGalois (FractionRing (O v)) (E v)) →
    ∃ (A : Type a) (_ : Field A) (_ : NumberField A) (_ : Algebra L A)
      (_ : IsGalois L A) (R : FieldView L A), IsSolvable (A ≃ₐ[L] A) ∧
      RealBase A ∧ R.subfield.fieldRange ⊓ B = ⊥ ∧
      ∀ v ∈ S, Nonempty (E v ≃ₐ[FractionRing (O v)] compositeAt (point v).chart R)
  cyclic : ∀ (L : Type a) [Field L] [NumberField L], RealBase L →
    ∀ B : AlgebraicField L, FiniteDimensional L B → IsGalois L B →
    ∀ S : Set (Place L), S.Finite → ∀ m : ℕ, 0 < m →
    ∃ (A : Type a) (_ : Field A) (_ : NumberField A) (_ : Algebra L A)
      (_ : IsGalois L A) (R : FieldView L A), IsCyclic (A ≃ₐ[L] A) ∧
      Module.finrank L A = m ∧ RealBase A ∧ R.subfield.fieldRange ⊓ B = ⊥ ∧
      ∀ v ∈ S, finrank (FractionRing (O v)) (compositeAt (point v).chart R) = 1

theorem FieldPrescriptions.subgroups (h : FieldPrescriptions.{u}) : SolubleLaws.{u} := by
  constructor
  · intro L _ _ hr B hf hg S hs T
    obtain ⟨A,hA,nA,iA,gA,R,a,b,c,d⟩ := h.localize L hr B hf hg S hs
      (fun v ↦ localTarget (point v).chart (T v)) (fun _ _ ↦ local_galois _ _)
    exact ⟨A,hA,nA,iA,gA,R,a,b,c,fun v hv ↦ identify_everywhere (point v).over (d v hv)⟩
  intro L _ _ hr B hf hg S hs m hm
  obtain ⟨A,hA,nA,iA,gA,R,a,b,c,d,e⟩ := h.cyclic L hr B hf hg S hs m hm
  exact ⟨A,hA,nA,iA,gA,R,a,b,c,d,fun v hv ↦ split_everywhere (point v).over (e v hv)⟩

end Completions
end BUFM.PositiveBG

end
end


-- Positive.AnEvenCyclicQuotientOfUnits
section




/-! # An even cyclic quotient at an auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG.Completions
open Module Reduction Primes
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
open NumberField Reduction.Avoidance Dwork.Binary InductionDomain SinglePlace.Induction
namespace AuxiliaryCyclotomy
variable {K : Type u} [Field K] [NumberField K] {m p q : ℕ}

/-- A cyclic group whose order is a multiple of twice the prescribed
degree has a cyclic quotient of that degree trivial on involutions. -/
theorem even_quotient (G : Type*) [Group G] [Finite G] [IsCyclic G]
    (h : 2 * m ∣ Nat.card G) :
    ∃ f : G →* Multiplicative (ZMod m), Function.Surjective f ∧
      ∀ x, x ^ 2 = 1 → f x = 1 := by
  let e := (zmodCyclicMulEquiv (G := G) inferInstance).symm
  let a := ZMod.castHom ((dvd_mul_left m 2).trans h) (ZMod m)
  let f := (AddMonoidHom.toMultiplicative a.toAddMonoidHom).comp e.toMonoidHom
  refine ⟨f,?_,?_⟩
  · intro y
    obtain ⟨z,hz⟩ := ZMod.ringHom_surjective a y.toAdd
    obtain ⟨x,hx⟩ := e.surjective (Multiplicative.ofAdd z)
    refine ⟨x,?_⟩
    change Multiplicative.ofAdd (a (e x).toAdd) = y
    rw [hx]
    exact congrArg Multiplicative.ofAdd hz
  intro x hx
  have hx' : e x * e x = 1 := by rw [← map_mul,← sq,hx,map_one]
  change (e x).toAdd + (e x).toAdd = 0 at hx'
  haveI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (e x).toAdd
  have hd : Nat.card G ∣ 2 * n := by
    rw [← CharP.cast_eq_zero_iff (ZMod (Nat.card G)),Nat.cast_mul,Nat.cast_ofNat,two_mul,hn]
    exact hx'
  have hd' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (h.trans hd)
  change a (e x).toAdd = 0
  rw [← hn,map_natCast,CharP.cast_eq_zero_iff (ZMod m) m]
  exact hd'

theorem prime_quotient [Fact p.Prime] (hp : p ≡ 1 [MOD 2 * m]) :
    ∃ f : (ZMod (p ^ 1))ˣ →* Multiplicative (ZMod m), Function.Surjective f ∧
      ∀ x, x ^ 2 = 1 → f x = 1 := by
  rw [pow_one]
  apply even_quotient
  rw [Nat.card_eq_fintype_card,ZMod.card_units]
  exact (Nat.modEq_iff_dvd' (Fact.out : p.Prime).one_le).mp hp.symm

end AuxiliaryCyclotomy
end BUFM.PositiveBG.Completions

end
end


-- Positive.TwoAuxiliaryPrimesWithTheSameValues
section


/-! # Matching the Frobenius values at finitely many places -/
noncomputable section
namespace BUFM.PositiveBG.Completions
open Module Reduction Primes
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
open NumberField Reduction.Avoidance Dwork.Binary InductionDomain SinglePlace.Induction
namespace AuxiliaryCyclotomy
variable {K : Type u} [Field K] [NumberField K] {m p q : ℕ}

omit [NumberField K] in
/-- Given finitely many Galois elements, there are two distinct primes
beyond any prescribed bound whose even quotients agree on those elements. -/
theorem matching {ι : Type*} [Finite ι] (x : ι → GK K) (N : ℕ) (hm : 0 < m) :
    ∃ (p q : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime)
      (f : (ZMod (p ^ 1))ˣ →* Multiplicative (ZMod m))
      (g : (ZMod (q ^ 1))ˣ →* Multiplicative (ZMod m)),
      N < p ∧ N < q ∧ p ≠ q ∧ Function.Surjective f ∧
      (∀ y, y ^ 2 = 1 → f y = 1) ∧ (∀ y, y ^ 2 = 1 → g y = 1) ∧
      ∀ i, f (epsBar K p (x i)) = g (epsBar K q (x i)) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  let J := {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 2 * m]} \ Set.Iic N
  have hJ : J.Infinite := (Nat.infinite_setOf_prime_modEq_one (by positivity :
    2 * m ≠ 0)).diff (Set.finite_Iic N)
  letI : ∀ p : J, Fact p.val.Prime := fun p ↦ ⟨p.prop.1.1⟩
  let a := fun p : J ↦ prime_quotient p.prop.1.2
  let f := fun p : J ↦ (a p).choose
  let F := fun (p : J) (i : ι) ↦ f p (epsBar K p.val (x i))
  have hn : ¬ Function.Injective F := by
    intro hf
    exact hJ (Finite.of_injective F hf)
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨p,q,he,hne⟩ := hn
  exact ⟨p,q,inferInstance,inferInstance,f p,f q,lt_of_not_ge p.prop.2,lt_of_not_ge q.prop.2,
    fun h ↦ hne (Subtype.ext h),(a p).choose_spec.1,(a p).choose_spec.2,(a q).choose_spec.2,
    congrFun he⟩

end AuxiliaryCyclotomy
end BUFM.PositiveBG.Completions

end
end


-- Positive.CyclicSatakeOnFields
section




/-! # Weak base change written on the actual intermediate fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

variable {D F : Type u} [Field D] [NumberField D] [Algebra K D]
    [Field F] [NumberField F] [Algebra K F]
    {V₁ : FieldView K D} {V₂ : FieldView K F}
    {ι' : Type u} [Fintype ι'] [LinearOrder ι']
    {b : Labelling K ℓ n}
    {u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ} {u₂ : (F →ₐ[ℚ] Y.C) → ι' → ℤ}

variable {m : ℕ} {R : Data D n} {S : Data F m}

/-- At good primes the self-twist and weak base change are tests on
the characteristic polynomials of the class parameters themselves.
The two powers convert the norm of the original prime to the norms
in the two fields. -/
def OnFields (q : GK K →* X) (t : X → GK K) (d : U →* P)
    (V₁ : FieldView K D) (V₂ : FieldView K F)
    (R : Data D n) (S : Data F m) :=
  ∃ χ : d.range →* ℂˣ, Function.Injective χ ∧
  AtGood fun z : Frobenius K ↦ ∀ (f : ℕ) (hf : FirstReturn q z.φ⁻¹ U f)
    (v : Place F) (a : ℕ), AtReturnPrime V₂ z f v a →
    let c := relative d hf
    let M := ((S.good v)^a).val
    M.charpoly = ((χ c).val • M).charpoly ∧
    ∀ [Fintype d.range] (s : d.range → U), Function.RightInverse s d.rangeRestrict →
      ∀ (w : d.range → Place D) (b : d.range → ℕ),
      (∀ i, AtReturnPrime V₁ (z.moved (t (s i).val)⁻¹) (f*orderOf c) (w i) (b i)) →
        (M ^ orderOf c).charpoly =
          (blockDiagonal' (fun i ↦ ((R.good (w i))^(b i)).val)).charpoly

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RecoverWeakLift
section


/-! # Reading the weak induction identities in any trace coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

variable {D F : Type u} [Field D] [NumberField D] [Algebra K D]
    [Field F] [NumberField F] [Algebra K F]
    {V₁ : FieldView K D} {V₂ : FieldView K F}
    {ι' : Type u} [Fintype ι'] [LinearOrder ι']
    {b : Labelling K ℓ n}
    {u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ} {u₂ : (F →ₐ[ℚ] Y.C) → ι' → ℤ}

variable {m : ℕ} {R : Data D n} {S : Data F m}

omit [NumberField K] [Fintype X] in
theorem weak_on_fields (hW : W = d.ker.map U.subtype) (ha : Y.readsOver V₁ R A)
    (hb : Y.readsOver V₂ S B) (hc : OnFields q t d V₁ V₂ R S) :
    Y.WeakLift t d A B := by
  obtain ⟨χ,hi,hc⟩ := hc
  obtain ⟨Z,hZ,hz⟩ := hc
  obtain ⟨X₁,hX₁,h₁⟩ := ha
  obtain ⟨X₂,hX₂,h₂⟩ := hb
  refine ⟨χ,hi,_,hZ.union (hX₁.union hX₂),?_⟩
  intro z h f hf m' _ T hT
  obtain ⟨v,a,hv,hv'⟩ := Y.actual_power h₂ (z:=z) (fun h' ↦ h (.inr (.inr h'))) hf.1 hf.2.1
  obtain ⟨ht,hsum⟩ := hz z (fun h' ↦ h (.inl h')) f hf v a hv
  have he (r : ℕ) (hr : 0 < r) := (hv' r hr).symm.trans (hT r hr)
  refine ⟨TracePairing.transport_twist S.positive _ he ht,?_⟩
  intro _ s hs r _ V hV
  have hall (i : d.range) := Y.actual_power h₁ (z:=z.moved (t (s i).val)⁻¹)
    (fun h' ↦ h (.inr (.inl h'))) (Nat.mul_pos hf.1 (orderOf_pos _))
    (moved_return z hf hW (t (s i).val)⁻¹)
  choose w b hw hpow using hall
  exact TracePairing.transport_sum S.positive _ he (r:=fun _ ↦ n) (fun _ ↦ R.positive)
    (fun i ↦ R.good (w i) ^ b i) V
    (fun i l hl ↦ (hpow i l hl).symm.trans (hV i l hl)) (hsum s hs w b hw)

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SeparatedArchimedeanWeights
section


/-! # Disjoint archimedean parameters for the conjugate classes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

variable {D F : Type u} [Field D] [NumberField D] [Algebra K D]
    [Field F] [NumberField F] [Algebra K F]
    {V₁ : FieldView K D} {V₂ : FieldView K F}
    {ι' : Type u} [Fintype ι'] [LinearOrder ι']
    {b : Labelling K ℓ n}
    {u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ} {u₂ : (F →ₐ[ℚ] Y.C) → ι' → ℤ}


def Separated (t : X → GK K) (d : U →* P) (V₁ : FieldView K D)
    (u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ) :=
  ∀ (f : AlgebraicClosure K →+* Y.C) (g : GK K) (x y : U), d x ≠ d y →
    Disjoint (Set.range (u₁ (Y.along V₁ f (g * t x.val))))
      (Set.range (u₁ (Y.along V₁ f (g * t y.val))))

omit [NumberField K] [Fintype X] [IsCyclic X] [Fact ℓ.Prime] [Fintype ι] [LinearOrder ι] in
theorem separated_of_labels (h : Y.labelled V₁ a u₁) (hW : W = d.ker.map U.subtype)
    (hd : ∀ v g (x y : U), x.val⁻¹ * y.val ∉ W →
      Disjoint (a v (g * t x.val)) (a v (g * t y.val))) : Y.Separated t d V₁ u₁ := by
  intro f g x y hxy
  obtain ⟨v,hv⟩ := h f
  obtain ⟨ex,hx⟩ := hv (g * t x.val)
  obtain ⟨ey,hy⟩ := hv (g * t y.val)
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨i,rfl⟩ ⟨j,he⟩
  rw [hy,hx] at he
  have he' : (ey j).val = (ex i).val := Fin.ext (Int.ofNat_injective he)
  have hr : d.rangeRestrict x ≠ d.rangeRestrict y :=
    fun h ↦ hxy (congrArg Subtype.val h)
  exact Set.disjoint_left.mp (hd v g x y (different hW hr)) (ex i).property
    (he' ▸ (ey j).property)

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.PrimeFieldClasses
section


/-! # Induction and restriction of actual cuspidal isomorphism classes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

variable {D F : Type u} [Field D] [NumberField D] [Algebra K D]
    [Field F] [NumberField F] [Algebra K F]
    {V₁ : FieldView K D} {V₂ : FieldView K F}
    {ι' : Type u} [Fintype ι'] [LinearOrder ι']
    {b : Labelling K ℓ n}
    {u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ} {u₂ : (F →ₐ[ℚ] Y.C) → ι' → ℤ}


/-- The prime-degree induction theorem for regular cuspidal classes.
Its good-prime clause is weak lifting with the defining self-twist.
Its other two local clauses are archimedean restriction and
unramifiedness over a split prime. -/
def PrimeInduction : Prop :=
  ∀ {K X : Type u} [Field K] [NumberField K] [Group X] [Fintype X] [IsCyclic X]
    {ℓ : ℕ} [Fact ℓ.Prime] (q : GK K →* X) (t : X → GK K)
    (U W : Subgroup X) {P : Type u} [CommGroup P] (d : U →* P)
    {D F : Type u} [Field D] [NumberField D] [Algebra K D] [Field F] [NumberField F]
    [Algebra K F] (V₁ : FieldView K D) (V₂ : FieldView K F)
    {ι : Type u} [Fintype ι] [LinearOrder ι] (π : (Y.classes D (Fintype.card ι)).Rep)
    (u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ),
    IsLocallyConstant q → (∀ x, q (t x) = x) →
    (∀ v : PointAt K ℓ, decomp v.w ≤ q.ker) →
    (Nat.card P).Prime → d ≠ 1 → W = d.ker.map U.subtype →
    V₁.emb.range = W.comap q → V₂.emb.range = U.comap q →
    (Y.classes D _).unramifiedAt ℓ π → Y.labels π u₁ → Y.Separated t d V₁ u₁ →
    ∃ (ι' : Type u) (_ : Fintype ι') (_ : LinearOrder ι')
      (π₂ : (Y.classes F (Fintype.card ι')).Rep) (u₂ : (F →ₐ[ℚ] Y.C) → ι' → ℤ),
      (Y.classes F _).unramifiedAt ℓ π₂ ∧ Y.labels π₂ u₂ ∧
      Y.DirectSum d t V₁ V₂ u₁ u₂ ∧
      OnFields q t d V₁ V₂ ((Y.classes D _).parameter π) ((Y.classes F _).parameter π₂)

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SubgroupsAtPrimeStep
section



/-! # The two Galois subgroups in a prime step -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

variable {D F : Type u} [Field D] [NumberField D] [Algebra K D]
    [Field F] [NumberField F] [Algebra K F]
    {V₁ : FieldView K D} {V₂ : FieldView K F}
    {ι' : Type u} [Fintype ι'] [LinearOrder ι']
    {b : Labelling K ℓ n}
    {u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ} {u₂ : (F →ₐ[ℚ] Y.C) → ι' → ℤ}


omit [NumberField K] [Fintype X] [IsCyclic X] in
theorem proper_above (hs : ∀ x, q (t x) = x) (hn : d ≠ 1) (hW : W = d.ker.map U.subtype) :
    W.comap q ≠ ⊤ := by
  intro he
  apply hn
  ext x
  have hx : q (t x.val) ∈ W := show t x.val ∈ W.comap q from he.symm ▸ Subgroup.mem_top _
  rw [hs,hW] at hx
  obtain ⟨y,hy,hxy⟩ := hx
  have e : y = x := Subtype.ext hxy
  subst y
  exact hy

omit [Fintype X] [IsCyclic X] in
theorem field_below (hq : IsLocallyConstant q) (U : Subgroup X) :
    Nonempty (Extension (U.comap q)) :=
  realization (hq (U : Set X))

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.InduceThroughFields
section



/-! # From prime induction of classes to the tower of labelled parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

variable {D F : Type u} [Field D] [NumberField D] [Algebra K D]
    [Field F] [NumberField F] [Algebra K F]
    {V₁ : FieldView K D} {V₂ : FieldView K F}
    {ι' : Type u} [Fintype ι'] [LinearOrder ι']
    {b : Labelling K ℓ n}
    {u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ} {u₂ : (F →ₐ[ℚ] Y.C) → ι' → ℤ}


theorem weak_induction (hY : Y.Weights) (h : Y.PrimeInduction) : Y.WeakInduction := by
  intro K X _ _ _ _ _ ℓ n _ q t U W P _ d j a b A _ _ _ hq hs hd hp hn hW hA ha hb
    hdis _ hu
  have hproper := proper_above hs hn hW
  obtain ⟨D,_,_,_,V₁,ι,_,_,π,u₁,he,hl,hw,hi,hr⟩ := (Y.proper (a:=a) (j:=j) hproper A).mp hA
  have hsep := Y.separated_of_labels hi hW hdis
  by_cases htop : U.comap q = ⊤
  · have hv : (FieldView.identity K).emb.range = U.comap q := FieldView.id_range.trans htop.symm
    obtain ⟨ι',_,_,π₂,u₂,hl',hw',hi',hh⟩ :=
      h q t U W d V₁ (FieldView.identity K) π u₁ hq hs hd hp hn hW he hv hl hw hsep
    have h₂ := Y.labelled_sum hi hW ha hb hdis hu hi'
    obtain ⟨B,hB⟩ := Y.values_original (H:=U.comap q) ((Y.classes K _).parameter π₂)
    refine ⟨B,?_,Y.weak_on_fields hW hr hB hh⟩
    classical
    by_cases ht : terminal (U.comap q) b
    · exact (Y.final_level ht B).mpr (Y.cusp_original hY ht hl' hw' h₂ hB)
    · simp only [tower,if_neg ht]
      exact ⟨K,_,_,_,_,ι',_,_,π₂,u₂,hv,hl',hw',h₂,hB⟩
  obtain ⟨F⟩ := field_below hq U
  obtain ⟨ι',_,_,π₂,u₂,hl',hw',hi',hh⟩ :=
    h q t U W d V₁ F.view π u₁ hq hs hd hp hn hW he F.image hl hw hsep
  obtain ⟨B,hB⟩ := Y.values_proper htop F.image ((Y.classes F.E _).parameter π₂)
  refine ⟨B,(Y.proper htop B).mpr ?_,Y.weak_on_fields hW hr hB hh⟩
  exact ⟨F.E,_,_,_,F.view,ι',_,_,π₂,u₂,F.image,hl',hw',Y.labelled_sum hi hW ha hb hdis hu hi',hB⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SystemsOnCuspidalClasses
section


/-! # Global systems and the linear side on the original cuspidal classes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


open DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators
variable {U : DefiniteCatalogue.{u}}

def LinearSide (P : Y.WeilTable) (U : DefiniteCatalogue.{u}) : Prop :=
  ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.classes N (Fintype.card ι)).Rep), CM Q →
    (Y.classes N _).weightZero π → Y.ConjugateSelfDual π →
      ∃ σ, LinearComponents P π (U.components Q ι) σ

theorem ambient_families (E : Arithmetic.{u}) (h : Theorems Y.space) {P : Y.WeilTable}
    (hP : Y.Comparisons P) (hu : Y.LinearSide P U) : AmbientFamilies Y.packets U where
  real := by
    rintro N ι _ _ _ _ _ hr ⟨_,π,hπ,hd,rfl⟩
    exact ⟨P.values π,join_comparisons E (hP.real π hr hπ hd) False.elim⟩
  cm := by
    rintro L N ι _ _ _ _ _ _ _ Q _ ⟨hq,π,hp,hw,rfl⟩
    have hc := (Y.class_csd h Q π).mp
    refine ⟨P.values π,join_comparisons E (hP.cm Q π hq hw hp)
      (fun hπ ↦ hP.periods Q π hq hw (hc hπ)),?_⟩
    intro hπ
    obtain ⟨σ,hσ⟩ := hu (ι:=ι) Q π hq hw (hc hπ)
    exact ⟨σ,hσ.cusp,hσ.weight,hσ.local_tests⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end
