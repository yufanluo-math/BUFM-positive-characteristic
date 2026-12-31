import CoreBatch10405
import CoreBatch10415
import CoreBatch10350
import CoreBatch10370
import CoreBatch10335
import CoreBatch10395
import CoreBatch10412
import BUFM.FrobDescent


-- Positive.InverseReciprocityIndependence
section



/-! # Inverse reciprocity on a split Weil group is independent of the lift of Frobenius -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


open CMOrientation DescentPrime
variable {P : FieldView F L} {u₀ : Place F} (e : Reduction.below F w = u₀)


include e in
theorem detected (E : Arithmetic.{u}) (h : RealPart F J) (B : GlobalSymbol L (GK L))
    (hs : SplitAt P u₀) {x y : (panel u₀).Fˣ}
    (hx : B.ρ (putAt u₀ w x) = B.ρ (putAt u₀ w y)) : x = y := by
  have ht : putAt u₀ w (x/y) = 1 := by
    apply split_kernel E h B (P:=P) (w:=w) (by rw [e]; exact hs)
    · exact put_off u₀ w _
    rw [map_div,map_div,div_eq_one]
    exact hx
  rw [map_div,div_eq_one] at ht
  have he := congrArg (fun t ↦ (component w t).val) ht
  dsimp only at he
  rw [put_here e,put_here e] at he
  exact (identify u₀).injective (Units.ext ((fields e).injective he))

open LocalWeil
theorem independent (E : Arithmetic.{u}) [IsGalois F L] (h : RealPart F J)
    (T : Transport W) (B : ArtinCompatibility W L)
    {a : RootIdeal F} {g g' : GK F} (hs : SplitAt P u₀)
    (hg : IsFrobenius a u₀ g) (hg' : IsFrobenius a u₀ g')
    (x : group (⟨u₀,a,g,hg⟩ : Frobenius F))
    (y : group (⟨u₀,a,g',hg'⟩ : Frobenius F)) (he : x.val = y.val) :
    (W.atFrob _).toUnits x = (W.atFrob _).toUnits y := by
  obtain ⟨b,hb⟩ := hs _ hg.1 (inside _ x.prop)
  apply detected (Split.is_over hg.1 P) E h B.toGlobalSymbol hs
  exact (split_artin E T B _ hs x hb).trans (split_artin E T B _ hs y (hb.trans he)).symm

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.MatchingWeilGroups
section



/-! # The two Weil groups at matching primes of residue degree one -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm


open LocalWeil
structure OverFrob (P : FieldView F L) (z : Frobenius F) (f : Frobenius L) : Prop where
  root : f.w = P.transfer z.w
  above : Reduction.below F f.v = z.v
  degree : Primes.norm f.v = Primes.norm z.v
  project : IsFrobenius z.w z.v (P.emb f.φ)

namespace OverFrob
variable {P : FieldView F L} {z : Frobenius F} {f : Frobenius L}
    (h : OverFrob P z f)

include h in
omit [NumberField L] in
theorem inert {g : GK L} (hg : g ∈ inertia f.w) : P.emb g ∈ inertia z.w := by
  rw [h.root] at hg
  exact P.inert.mpr hg

def restrict : group f →* group z :=
  (P.emb.comp (group f).subtype).codRestrict _ fun g ↦ by
    have hi : inertia f.w ≤ (group z).comap P.emb := fun _ he ↦ contains z (h.inert he)
    have hf : f.φ ∈ (group z).comap P.emb :=
      change_lift z (contains z) h.project z.frob (frob z).prop
    exact lifted_iff hi hf g.prop

def atInertia (g : inertia f.w) : inertia z.w := ⟨_,h.inert g.prop⟩

include h in
omit [NumberField L] in
theorem onto (hs : SplitAt P z.v) : Function.Surjective h.restrict := by
  let M := (group f).map P.emb
  have hi : inertia z.w ≤ M := by
    rw [← inertia_lifts z hs,← h.root]
    exact Subgroup.map_mono (contains f)
  have hf : P.emb f.φ ∈ M := ⟨f.φ,(frob f).prop,rfl⟩
  have hg : group z ≤ M := lifted_iff hi (change_lift z hi z.frob h.project hf)
  intro g
  obtain ⟨x,hx,he⟩ := hg g.prop
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

end OverFrob

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdentifiedLocalParameter
section




/-! # One Weil–Deligne comparison in the local Langlands basis -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module Reduction Primes
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 280000

variable {n : ℕ} {N A B : Square n} {x : ℂ}
open PlaceRing LocalWeil Common
variable {K : Type u} [Field K] {p : ℕ} {R : Satake.Data K n}
    {W : Weil R} {f : Frobenius K} {r : GK K →* Square n}

/-- A fixed tame coordinate, extended by the choice of Frobenius at
each prolongation. The same choice is used at every rank. Only values
on the Weil group are used in the comparison. -/
structure Coordinates (K : Type u) [Field K] (p : ℕ) where
  ratio : RootIdeal K → GK K → ℂ
  t : RootIdeal K → GK K → ℂ
  inertiaPart : ∀ w : RootIdeal K, inertia w →* Multiplicative ℂ
  restrict : ∀ (w : RootIdeal K) (x : inertia w), t w x.val = (inertiaPart w x).toAdd
  nonzero : ∀ f : Frobenius K, Primes.below f.v ≠ p → inertiaPart f.w ≠ 1
  scales : ∀ f : Frobenius K, Primes.below f.v ≠ p → TamePart.Scaled f (inertiaPart f.w)

/-- Local compatibility away from p, expressed in an isomorphism with
the normalized complex Frobenius-semisimplified parameter. -/
structure Identification (C : Coordinates K p) (W : Weil R)
    (r : GK K →* Square n) (f : Frobenius K) where
  frame : GL (Fin n) ℂ
  w : group f →* Square n
  ss : group f →* Square n
  twist : ∀ g, R.monodromy f.v * w g = C.ratio f.w g.val • (w g * R.monodromy f.v)
  formula : ∀ g : group f, frame.val * r g.val * frame.inv =
    w g * series (C.t f.w g.val • R.monodromy f.v)
  unipotent : ∀ g, ∃ U, Commute (ss g) U ∧ IsNilpotent (U-1) ∧ w g = ss g * U
  inertia_ss : ∀ i : inertia f.w, ss (incl f i) = (R.finitePart.act f.v f.w f.frob.1 i).val
  inertia_w : ∀ i : inertia f.w, w (incl f i) = ss (incl f i)
  geometric : ss (frob f)⁻¹ = W.Φ f

namespace Identification
variable {C : Coordinates K p} (D : Identification C W r f)

include D in
theorem trace_ss (g : group f) : (r g.val).trace = (D.ss g).trace := by
  rw [← Matrix.trace_units_conj D.frame (r g.val)]
  change trace (D.frame.val * r g.val * D.frame.inv) = _
  rw [D.formula,trace_exp (D.twist g) ⟨n,W.nil f.v⟩]
  obtain ⟨U,hc,hn,he⟩ := D.unipotent g
  rw [he,trace_unipotent hc hn]

include D in
theorem polynomial : (r f.φ⁻¹).charpoly = (W.Φ f).charpoly := by
  haveI : Nonempty (Fin n) := ⟨⟨0,R.positive⟩⟩
  apply TracePairing.charpoly
  intro i _
  rw [← D.geometric,← map_pow,← map_pow]
  exact D.trace_ss ((frob f)⁻¹ ^ i)

end Identification
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.RationalQuadraticCharacter
section



/-! # The action on a chosen square root as a rational quadratic character -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

structure Radical (d : L) where
  root : AlgebraicClosure L
  square : root^2 = algebraMap L _ d
  nz : root ≠ 0

namespace Radical
variable (r : Radical d)
def applied (g : GK L) :=
  (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g) r.root

def sign (g : GK L) : ℚˣ := if r.applied g = r.root then 1 else -1

omit [NumberField L] in
theorem formula (g : GK L) : r.applied g = (↑(r.sign g).val : AlgebraicClosure L) * r.root := by
  have h : r.applied g ^ 2 = r.root ^ 2 := by
    unfold applied
    rw [← map_pow,r.square,AlgEquiv.commutes]
  unfold sign
  split
  · rw [Units.val_one,Rat.cast_one,one_mul]
    assumption
  · rw [Units.val_neg,Units.val_one,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (by assumption)

theorem detect (g : GK L) (q : ℚˣ) (h : r.applied g = (↑q.val : AlgebraicClosure L) * r.root) :
    r.sign g = q := by
  apply Units.ext
  exact Rat.cast_injective (α:=AlgebraicClosure L) (mul_right_cancel₀ r.nz ((r.formula g).symm.trans h))

def character : GK L →* ℚˣ where
  toFun := r.sign
  map_one' := r.detect 1 1 (by rw [Units.val_one,Rat.cast_one,one_mul]; rfl)
  map_mul' g h := by
    apply r.detect
    change (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g) (r.applied h) = _
    rw [r.formula h,map_mul,map_ratCast,Units.val_mul,Rat.cast_mul,mul_assoc]
    change _ * r.applied g = _
    rw [r.formula,mul_left_comm]

theorem fixed (g : GK L) : r.character g = 1 ↔ r.applied g = r.root := by
  refine ⟨fun h ↦ ?_,fun h ↦ r.detect g 1 (by simp [h])⟩
  change r.sign g = 1 at h
  simpa only [h,Units.val_one,Rat.cast_one,one_mul] using r.formula g

theorem locally : IsLocallyConstant r.character := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  let E := IntermediateField.adjoin L ({r.root} : Set (AlgebraicClosure L))
  haveI := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := L) r.root)
  refine ⟨_,E.fixingSubgroup_isOpen.leftCoset g,⟨1,E.fixingSubgroup.one_mem',mul_one g⟩,?_⟩
  rintro _ ⟨h,hh,rfl⟩
  have hx := (E.mem_fixingSubgroup_iff h).mp hh r.root
    (IntermediateField.mem_adjoin_simple_self L r.root)
  change r.character (g * (show GK L from h)) = _
  rw [map_mul,(r.fixed h).mpr hx,mul_one]

end Radical

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.QuadraticOnFiniteIdeles
section


/-! # The finite idele character of a square root via the common Artin map -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

namespace Radical
variable (r : Radical d) (X : Symbol W L)

def abelian : TopologicalAbelianization (GK L) →* ℚˣ :=
  QuotientGroup.lift (commutator (GK L)).topologicalClosure r.character
    (Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker r.character)
      (r.locally.isClosed_fiber 1))

def symbol : Ideles L →* ℚˣ := r.abelian.comp X.ρ

theorem smooth : IsLocallyConstant (r.symbol X) := by
  have h : IsLocallyConstant r.abelian := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro y
    apply (QuotientGroup.isQuotientMap_mk (commutator (GK L)).topologicalClosure).isOpen_preimage.mp
    exact r.locally.isOpen_fiber y
  exact h.comp_continuous X.continuous

theorem image (t : Ideles L) (g : GK L) (h : X.ρ t = NormSymbol.projection _ g) :
    r.symbol X t = r.character g := by
  rw [symbol,MonoidHom.comp_apply,h]
  rfl

theorem narrow_one (t : Ideles L) (h : t ∈ narrow L) : r.symbol X t = 1 := by
  rw [symbol,MonoidHom.comp_apply,(X.kernel t).mpr (subset_closure h),map_one]

theorem lifts (t : Ideles L) : ∃ g : GK L, X.ρ t = NormSymbol.projection _ g := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (commutator (GK L)).topologicalClosure (X.ρ t)
  exact ⟨g,hg.symm⟩

theorem square_one (t : Ideles L) : (r.symbol X t)^2 = 1 := by
  obtain ⟨g,hg⟩ := lifts X t
  rw [r.image X t g hg]
  change (r.sign g)^2 = 1
  unfold sign
  split <;> simp

theorem same_sign (x y : Lˣ) (h : ∀ τ : L →+* ℝ, 0 < τ (x/y).val) :
    r.symbol X (diagonal L x) = r.symbol X (diagonal L y) := by
  apply div_eq_one.mp
  rw [← map_div,← map_div]
  exact r.narrow_one X _ ⟨x/y,h,rfl⟩

end Radical

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.PrincipalValueAtFiniteLevel
section



/-! # Reduction of a principal value to its prime factors at a fixed finite level -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open RationalModulus Dwork.Hecke
variable {q : ℕ} {b : 𝓞 L} {φ : Ideles L →* ℚˣ}

theorem factor_value (hq : q ≠ 0) (hφ : rayBase L q ≤ φ.ker)
    (hb : b ≠ 0) (hc : (q : 𝓞 L) ∣ b-1)
    (ht : ∀ v : Place L, b ∈ v.val → φ (slot v (panel v).uniformizer) = 1) :
    φ (diagonal L (asUnit hb)) = 1 := by
  let x := asUnit hb
  have hm : InRay q x := by
    refine ⟨b,1,hb,one_ne_zero,hc,by simp,?_⟩
    exact (mul_one (b:L)).symm
  let I : RayAvatar.Id L q := ⟨_,RayAvatar.principal_away hm⟩
  have hv : divisor (diagonal L x) = divisor (representative L I.val) := by
    apply Finsupp.ext
    intro v
    change values (diagonal L x) v = values (representative L I.val) v
    rw [← val_principal,val_representative]
  obtain ⟨f,hf⟩ := same hv
  have he : integralUnits L f * representative L I.val = diagonal L x := by
    rw [hf,div_mul_cancel]
  have hu := hφ ((principal_test hq I he).2.mpr hm)
  change φ (diagonal L x) = 1
  rw [← he,map_mul,MonoidHom.mem_ker.mp hu,one_mul]
  change φ (∏ᶠ v, RationalModulus.factor I.val v) = 1
  rw [MonoidHom.map_finprod _ (RationalModulus.factors I.val)]
  apply finprod_eq_one_of_forall_eq_one
  intro w
  rw [RationalModulus.factor,map_zpow]
  by_cases h : b ∈ (place w).val
  · rw [ht _ h,one_zpow]
  have h₀ : CMNorm.exponent (place w) b = 0 := by
    by_contra hn
    apply h
    simpa only [pow_one] using (exp_iff _ hb 1).mp (Nat.one_le_iff_ne_zero.mpr hn)
  rw [show I.val = Dwork.Hecke.principal L (asUnit hb) from rfl,principal_integer,h₀,
    Nat.cast_zero,zpow_zero]

theorem slot_compare (hq : q ≠ 0) (hφ : rayBase L q ≤ φ.ker) (hv : v ∉ atPrime L q)
    (x y : (panel v).Fˣ) (h : (panelVal v).order x = (panelVal v).order y) :
    φ (slot v x) = φ (slot v y) := by
  have he : (panelVal v).order (x * y⁻¹) = 0 := by
    rw [(panelVal v).mul,(panelVal v).inverse,h,add_neg_cancel]
  obtain ⟨b,hb⟩ := LocalWeil.unit_of_zero (panelVal v) _ he
  obtain ⟨a,rfl⟩ := (unitsCopy v).surjective b
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← map_inv,← map_mul,← hb,slot_unit]
  exact hφ (off_level hq hv _)

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IntegralNormTest
section


/-! # The integral norm polynomial and its possible prime factors -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open RationalModulus Dwork.Hecke
variable {q : ℕ} {b : 𝓞 L} {φ : Ideles L →* ℚˣ}

def testElement {A : Type*} [CommRing A] (m b u t : A) :=
  (1 + (2*m*b*t) * u)^2 - b*((2*m*b*t) * t)^2

theorem congruent {A : Type*} [CommRing A] (m b u t : A) :
    m ∣ testElement m b u t - 1 := by
  refine ⟨4 * b*t*u + 4*m*b^2*t^2*u^2 - 4*m*b^3*t^4,?_⟩
  unfold testElement
  ring

theorem excludes {A : Type*} [CommRing A] (m b u t : A) (I : Ideal A)
    (hi : I.IsPrime) (h : testElement m b u t ∈ I) :
    (2 : A) ∉ I ∧ m ∉ I ∧ b ∉ I ∧ t ∉ I := by
  have hn : 2*m*b*t ∉ I := by
    intro he
    apply hi.ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    have hz : Ideal.Quotient.mk I (2*m*b*t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    have hf := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [testElement,map_sub,map_pow,map_add,map_one,map_mul,hz,zero_mul,add_zero,one_pow,
      map_mul,map_pow,map_mul,hz,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hf
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_one])
  exact ⟨fun h₂ ↦ hn (I.mul_mem_right _ (I.mul_mem_right _ (I.mul_mem_right _ h₂))),
    fun hm ↦ hn (I.mul_mem_right _ (I.mul_mem_right _ (I.mul_mem_left _ hm))),
    fun hb ↦ hn (I.mul_mem_right _ (I.mul_mem_left _ hb)),fun ht ↦ hn (I.mul_mem_left _ ht)⟩

theorem split_test (v : Place L) {u t : 𝓞 L} (h : testElement (q:𝓞 L) b u t ∈ v.val) :
    v ∉ atPrime L q ∧ (2 : 𝓞 L) ∉ v.val ∧ b ∉ v.val ∧
      ∃ y : residueAt v, y^2 = Ideal.Quotient.mk v.val b := by
  obtain ⟨h₂,hq,hb,ht⟩ := excludes _ _ _ _ _ v.prop.1 h
  haveI := res_max v
  letI := Ideal.Quotient.field v.val
  let f : 𝓞 L →+* residueAt v := Ideal.Quotient.mk v.val
  let a := 2*(q : 𝓞 L)*b*t
  have hn : f (a*t) ≠ 0 := by
    apply mt Ideal.Quotient.eq_zero_iff_mem.mp
    have nn {c d : 𝓞 L} (hc : c ∉ v.val) (hd : d ∉ v.val) : c*d ∉ v.val :=
      fun h ↦ (v.prop.1.mem_or_mem h).elim hc hd
    exact nn (nn (nn (nn h₂ hq) hb) ht) ht
  refine ⟨hq,h₂,hb,f (1+a*u) / f (a*t),?_⟩
  have he : f ((1+a*u)^2 - b*(a*t)^2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_sub,map_pow,map_mul,map_pow,sub_eq_zero] at he
  rw [div_pow,div_eq_iff (pow_ne_zero 2 hn)]
  exact he

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.RealSignsOfNormTests
section


/-! # The signs of a single sequence of integral quadratic norms at the real places -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

theorem real_identity {q b t : ℝ} (hq : 0 < q) (hb : 0 < b) (ht : 0 < t) (u : ℝ) :
    testElement q b u t =
      ((2*q*b*t)*t)^2 * (((u/t + ((2*q*b*t)*t)⁻¹)^2) - b) := by
  unfold testElement
  have h : 0 < 2*q*b*t*t := by positivity
  field_simp
  ring

theorem real_sign {q b B c : ℝ} (hq : 0 < q) (hb : 0 < b) (hB : 1 < B)
    (h : 0 < B+c) (hc : c ≠ 0) :
    ∀ᶠ n : ℕ in atTop, 0 < testElement q b ((B+c)^n) (B^n) * c := by
  have hp : 0 < B := by linarith
  have hh (n : ℕ) : 0 < 2*q*b*B^n*B^n := by positivity
  rcases lt_or_gt_of_ne hc with hn|hn
  · have he := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos h hp).le
      ((div_lt_one hp).mpr (show B+c < B by linarith))
    have ht : Tendsto (fun n : ℕ ↦ (2*q*b*B^n*B^n)⁻¹) atTop (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      have ht := tendsto_pow_atTop_atTop_of_one_lt hB
      exact (ht.const_mul_atTop (show 0 < 2*q*b by positivity)).atTop_mul_atTop₀ ht
    have hs := (he.add ht).pow 2
    rw [add_zero,zero_pow (by decide : 2 ≠ 0)] at hs
    filter_upwards [hs.eventually_lt_const hb] with n he'
    rw [real_identity hq hb (pow_pos hp n),← div_pow]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (pow_pos (hh n) 2)
      (sub_neg.mpr he')) hn
  · have he := tendsto_pow_atTop_atTop_of_one_lt
      ((one_lt_div hp).mpr (show B < B+c by linarith))
    filter_upwards [he.eventually (eventually_gt_atTop (b+1))] with n he'
    rw [real_identity hq hb (pow_pos hp n),← div_pow]
    refine mul_pos (mul_pos (pow_pos (hh n) 2) (sub_pos.mpr ?_)) hn
    have h₁ : b+1 < ((B+c)/B)^n + (2*q*b*B^n*B^n)⁻¹ :=
      lt_add_of_lt_of_nonneg he' (inv_pos.mpr (hh n)).le
    nlinarith

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SplitQuadraticFrobenius
section



/-! # Frobenius on an integral square root at a prime with split reduction -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

variable {q : ℕ} {b : 𝓞 L} {φ : Ideles L →* ℚˣ}

namespace Radical
variable (r : Radical (b:L))

def integer : AInt L := ⟨r.root,by
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [r.square]
  exact (embedInt L b).property⟩

omit [NumberField L] in
theorem integer_sq : r.integer^2 = embedInt L b := Subtype.ext r.square

omit [NumberField L] in
theorem reduced (z : Primes.Frobenius L)
    (hs : ∃ y : residueAt z.v, y^2 = Ideal.Quotient.mk z.v.val b) :
    ∃ y : residueAt z.v, res_map z.frob.1 y = Ideal.Quotient.mk z.w r.integer := by
  haveI := z.frob.1.1
  obtain ⟨y,hy⟩ := hs
  have he : Ideal.Quotient.mk z.w r.integer ^ 2 = res_map z.frob.1 y ^ 2 := by
    rw [← map_pow,← map_pow,hy,r.integer_sq]
    rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨_,h.symm⟩
  exact ⟨-y,by rw [map_neg,h]⟩

theorem split_frobenius (z : Primes.Frobenius L) (h₂ : (2 : 𝓞 L) ∉ z.v.val)
    (hb : b ∉ z.v.val) (hs : ∃ y : residueAt z.v, y^2 = Ideal.Quotient.mk z.v.val b) :
    r.character z.φ = 1 := by
  haveI := z.frob.1.1
  haveI := res_max z.v
  letI := Ideal.Quotient.field z.v.val
  letI := @Fintype.ofFinite _ (res_finite z.v)
  obtain ⟨y,hy⟩ := r.reduced z hs
  have e : Ideal.Quotient.mk z.w (applyInt z.φ r.integer) = Ideal.Quotient.mk z.w r.integer := by
    rw [frob_red z.frob,← hy,← map_pow]
    change res_map z.frob.1 (y ^ Nat.card (residueAt z.v)) = _
    rw [Nat.card_eq_fintype_card,FiniteField.pow_card]
  apply (r.fixed _).mpr
  refine Classical.byContradiction fun hn ↦ ?_
  have he : applyInt z.φ r.integer = -r.integer := by
    apply Subtype.ext
    change r.applied z.φ = -r.root
    rw [r.formula,sign,if_neg hn,Units.val_neg,Units.val_one,Rat.cast_neg,Rat.cast_one,neg_one_mul]
  have h₀ : (2 : AInt L ⧸ z.w) ≠ 0 := by
    have ht : (↑(2:ℕ) : AInt L ⧸ z.w) ≠ 0 := by
      rw [← map_natCast (Ideal.Quotient.mk z.w),Ne,Ideal.Quotient.eq_zero_iff_mem,
        ← above_nat z.frob.1]
      simpa using h₂
    simpa using ht
  have hv : Ideal.Quotient.mk z.w r.integer ≠ 0 := by
    intro h
    have he' : res_map z.frob.1 (Ideal.Quotient.mk z.v.val b) = 0 := by
      change Ideal.Quotient.mk z.w (embedInt L b) = 0
      rw [← r.integer_sq,map_pow,h,zero_pow (by decide : 2 ≠ 0)]
    exact hb (Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff _ (res_map z.frob.1).injective).mp he'))
  rw [he,map_neg] at e
  exact mul_ne_zero h₀ hv (by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact e)

end Radical

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ValueAtSplitRadical
section



/-! # Prime factors that are split in the quadratic field contribute trivially -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open RationalModulus Dwork.Hecke
variable {q : ℕ} {b : 𝓞 L} {φ : Ideles L →* ℚˣ}

namespace Radical
variable (r : Radical (b:L)) (X : Symbol W L)

theorem split_slot (hq : q ≠ 0) (hφ : rayBase L q ≤ (r.symbol X).ker)
    (hv : v ∉ atPrime L q) (h₂ : (2 : 𝓞 L) ∉ v.val)
    (hb : b ∉ v.val) (hs : ∃ y : residueAt v, y^2 = Ideal.Quotient.mk v.val b) :
    r.symbol X (slot v (panel v).uniformizer) = 1 := by
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hg⟩ := IntegralLevels.frobenius v w hw
  let z : Primes.Frobenius L := ⟨v,w,g,hg⟩
  let u := (W.atFrob z).toUnits (LocalWeil.frob z)⁻¹
  have ho : (panelVal v).order u = 1 := by
    change (panelVal z.v).order ((W.atFrob z).toUnits (LocalWeil.frob z)⁻¹) = _
    rw [map_inv,(panelVal z.v).inverse,(W.atFrob z).valuation,neg_neg]
  refine (slot_compare hq hφ hv (panel v).uniformizer u ((panelVal v).uniformizer.trans ho.symm)).trans ?_
  refine (r.image X _ _ (X.local_map z (LocalWeil.frob z)⁻¹)).trans ?_
  change r.character (z.φ⁻¹) = 1
  rw [map_inv,r.split_frobenius z h₂ hb hs,inv_one]

end Radical

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.PrincipalDyadicAction
section



/-! # The cyclotomic action of a principal finite idele at the prime two -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Cyclotomy Coefficient
variable {p : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] {P : AdicPlace p C}
    (B : LocalEmbeddings L P)

theorem principal_value [IsAlgClosed C] (x : Lˣ) :
    correction B (diagonal L x) = rationalUnits C (normSign (signedNorm L x)) := by
  rw [Cyclotomy.value,principal_content,div_eq_iff_eq_mul,← map_mul]
  have he : normSign (signedNorm L x) * normAbs (signedNorm L x) = signedNorm L x := by
    simpa only [pow_one,inv_inv] using sign_formula (n:=1) odd_one (signedNorm L x)
  rw [he]
  apply Units.ext
  change (Units.coeHom C) (∏ τ, B.eval τ (diagonal L x)) = algebraMap ℚ C (Algebra.norm ℚ x.val)
  rw [map_prod,Algebra.norm_eq_prod_embeddings]
  exact Finset.prod_congr rfl fun τ _ ↦ B.extend τ x.val

theorem recover_sign (e : ℤ_[p]ˣ) (q : ℚˣ)
    (h : includeUnits p C e = rationalUnits C (normSign q)) :
    e.val = if q.val < 0 then -1 else 1 := by
  apply Coefficient.injective (algebraMap ℤ_[p] C)
  have eq := congrArg Units.val h
  change algebraMap ℤ_[p] C e.val = algebraMap ℚ C (normSign q).val at eq
  rw [eq,normSign]
  split <;> simp

theorem dyadic_principal (X : Symbol W L) (D : Chebotarev L) (x : Lˣ) (g : GK L)
    (h : X.ρ (diagonal L x) = NormSymbol.projection _ g) :
    (epsilon L 2 g).val = if (signedNorm L x).val < 0 then -1 else 1 := by
  obtain ⟨v⟩ := pointAt L 2
  let V := OrdinaryGrading.integral v
  let κ := OrdinaryGrading.scalar v
  haveI : CharZero V.D := PlaceRing.char_zero v.v
  obtain ⟨γ⟩ := comparison_exists V.D
  letI := Valued.mk' γ.A.valuation
  letI := ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ)).toAlgebra
  haveI : Algebra.IsAlgebraic ℤ_[2] (Closure V.D) := closed_point κ
  obtain ⟨P⟩ := AdicPlace.exists_place 2 (Closure V.D)
  obtain ⟨B,hB⟩ := choose_maps (K:=L) P
  obtain ⟨_,A,hA⟩ := RayAvatar.practical
    (AlgebraicComparison.localField V κ γ (RingEquiv.refl _))
  have e := full B A hA hB X D _ _ h
  rw [principal_value] at e
  exact recover_sign _ _ e

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SimultaneousRealSigns
section


/-! # One norm test realizes all the signs of any given principal idele -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open RationalModulus Dwork.Hecke
variable {q : ℕ} {b : 𝓞 L} {φ : Ideles L →* ℚˣ}

theorem signs_of_integer (hq : q ≠ 0) (hb : ∀ τ : L →+* ℝ, 0 < τ (b:L))
    {c : 𝓞 L} (hc : c ≠ 0) :
    ∃ u t : 𝓞 L, ∀ τ : L →+* ℝ,
      0 < τ (testElement (q : 𝓞 L) b u t : 𝓞 L) * τ (c:L) := by
  have hg : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : ∀ᶠ n : ℕ in atTop, ∀ τ : L →+* ℝ, 0 < (n:ℝ) + τ (c:L) := by
    apply eventually_all.mpr
    intro τ
    filter_upwards [hg.eventually (eventually_gt_atTop (-τ (c:L)))] with n hn
    exact neg_lt_iff_pos_add.mp hn
  obtain ⟨B,hB,hB'⟩ := ((hg.eventually (eventually_gt_atTop 1)).and hl).exists
  have he : ∀ᶠ n : ℕ in atTop, ∀ τ : L →+* ℝ,
      0 < testElement (q:ℝ) (τ (b:L)) (((B:ℝ) + τ (c:L))^n) ((B:ℝ)^n) * τ (c:L) := by
    apply eventually_all.mpr
    intro τ
    exact real_sign (by positivity) (hb τ) hB (hB' τ)
      ((map_ne_zero_iff _ τ.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hc))
  obtain ⟨n,hn⟩ := he.exists
  refine ⟨((B:𝓞 L)+c)^n,(B:𝓞 L)^n,fun τ ↦ ?_⟩
  simpa only [testElement,map_sub,map_pow,map_add,map_one,map_mul,map_natCast,map_ofNat] using hn τ

theorem signs_of_fraction (hq : q ≠ 0) (hb : ∀ τ : L →+* ℝ, 0 < τ (b:L))
    (x : Lˣ) :
    ∃ u t : 𝓞 L, ∀ τ : L →+* ℝ,
      0 < τ (testElement (q : 𝓞 L) b u t : 𝓞 L) / τ x.val := by
  obtain ⟨c,d,hc,hd,rfl⟩ := as_fraction x
  obtain ⟨u,t,h⟩ := signs_of_integer hq hb (mul_ne_zero hc hd)
  refine ⟨u,t,fun τ ↦ ?_⟩
  let y := testElement (q : 𝓞 L) b u t
  have hn := (map_ne_zero_iff _ τ.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hc)
  have hm := (map_ne_zero_iff _ τ.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hd)
  rw [Units.val_div_eq_div_val,map_div₀]
  change 0 < τ (y:L) / (τ (c:L) / τ (d:L))
  have he : τ (y:L) / (τ (c:L) / τ (d:L)) = (τ (y:L)*τ ((c*d:𝓞 L):L)) / (τ (c:L))^2 := by
    change _ = τ (y:L) * τ ((c:L)*(d:L)) / τ (c:L)^2
    rw [map_mul]
    field_simp
    ring
  rw [he]
  exact div_pos (h τ) (sq_pos_of_ne_zero hn)

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SupportOfRelativeNorm
section


/-! # The support of a relative norm of a single local factor -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}

theorem away_component (v w : Place L) (h : w ≠ v) (x : (panel v).Fˣ) :
    (component w (slot v x)).val = 1 := slot_off v w h x

theorem at_one (v : Place L) (t : Ideles L)
    (ht : ∀ w : Place L, w ≠ v → (component w t).val = 1) :
    ∃ y : (panel v).Fˣ, t = slot v y := by
  obtain ⟨y,hy⟩ := (identify v).surjective (component v t)
  refine ⟨y,components fun w ↦ ?_⟩
  by_cases h : w = v
  · subst w
    exact (congrArg Units.val hy.symm).trans (slot_here v y).symm
  rw [ht w h,away_component v w h]

theorem norm_at_one (h : RealPart F J) (v : Place L) (x : (panel v).Fˣ) :
    ∃ y : (panel (Reduction.below F v)).Fˣ,
      relNorm h (slot v x) = slot (Reduction.below F v) y := by
  apply at_one
  intro u hu
  obtain ⟨w,hw⟩ := places_onto F L u
  let e := source_over J w
  have hw' : w ≠ v := fun he ↦ hu (hw.symm.trans (congrArg (Reduction.below F) he))
  have hs : source J w ≠ v := fun he ↦ hu
    (hw.symm.trans ((same_place h e).symm.trans (congrArg (Reduction.below F) he)))
  apply (fields hw).injective
  rw [← at_above,CMNorm.relative,map_mul,Units.val_mul,move_on_components e,
    away_component _ _ hw',away_component _ _ hs,map_one,map_one,mul_one]

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end
