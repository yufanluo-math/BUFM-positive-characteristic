import CoreBatch10309
import CoreBatch10310
import CoreBatch10291
import Mathlib.Algebra.Polynomial.Taylor
import CoreBatch10300


-- Positive.IndividualPeriodCharacters
section


/-! # Recovering the individual characters from successive products -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
namespace PeriodMinors
variable {C ι : Type u} [CommRing C] [Fintype ι] [DecidableEq ι]
variable (a : ι ≃ Fin (Fintype.card ι))
variable {E G : Type u} [Field E] (j : E →+* C)
    (σ : G → C →+* C) (U : Set G)
    (hσ : ∀ x, (∀ g ∈ U, σ g x = x) → ∀ g, σ g x = x)
include hσ

theorem individual [Nontrivial C] (L : G → Matrix ι ι C)
    (Y : GL ι C) (b c : G → ι → E) (u : ι → Cˣ)
    (hl : ∀ g i k, a i < a k → L g i k = 0)
    (hb : ∀ g i, L g i i = j (b g i))
    (hy : ∀ g, L g * (σ g).mapMatrix Y.val = Y.val)
    (hu : ∀ g i, σ g (u i).val = j (c g i) * (u i).val)
    (hc : ∀ g i, c g i ≠ 0)
    (h : ∀ g ∈ U, ∀ i, b g i = c g i) (g : G) (i : ι) :
    b g i = c g i := by
  let s := univ.filter fun k ↦ a k < a i
  have his : i ∉ s := by simp [s]
  have hs : ∀ k ∈ s, ∀ t, a t ≤ a k → t ∈ s := by
    intro k hk t ht
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ht (mem_filter.mp hk).2⟩
  have ht : ∀ k ∈ insert i s, ∀ t, a t ≤ a k → t ∈ insert i s := by
    intro k hk t htk
    rcases mem_insert.mp hk with rfl|hk
    · rcases htk.eq_or_lt with he|he
      · exact mem_insert.mpr (Or.inl (a.injective he))
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,he⟩))
    exact mem_insert.mpr (Or.inr (hs k hk t htk))
  have hp := initial_product a j σ U hσ L Y b c u hl hb hy hu h
  have hd := hp _ ht g
  rw [prod_insert his,prod_insert his,hp _ hs g] at hd
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc g k) hd

end PeriodMinors
end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.InertiaAfterScalarExtension
section


/-! # Inertia invariants and the algebraic closure of the coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
open scoped TensorProduct Classical
namespace PeriodMinors
variable {k : Type v} [Field k] {G E F R : Type u} [Field E] [Field F]
    [CommRing R] [Algebra k R] [Algebra k E] [Algebra k F]

def stepUp (i : F →ₐ[k] E) : (F ⊗[k] R) →+* (E ⊗[k] R) :=
  (Algebra.TensorProduct.map i (AlgHom.id k R)).toRingHom

def over (E : Type u) [Field E] [Algebra k E] (σ : R →ₐ[k] R) :
    E ⊗[k] R →+* E ⊗[k] R :=
  (ScalarExtension.extend E σ).toRingHom

theorem stepUp_scalar (i : F →ₐ[k] E) (x : F) :
    stepUp i (algebraMap F (F ⊗[k] R) x) = algebraMap E (E ⊗[k] R) (i x) := by
  change (Algebra.TensorProduct.map i (AlgHom.id k R)) (x ⊗ₜ[k] (1:R)) = (i x) ⊗ₜ[k] (1:R)
  rw [Algebra.TensorProduct.map_tmul]
  rfl

theorem stepUp_commutes (i : F →ₐ[k] E) (σ : R →ₐ[k] R) (x : F ⊗[k] R) :
    stepUp i (over F σ x) = over E σ (stepUp i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x y =>
    simp only [stepUp,over,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      ScalarExtension.extend,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]

theorem over_fixed (σ : R →ₐ[k] R) (x : E) :
    over E σ (algebraMap E _ x) = algebraMap E _ x :=
  (ScalarExtension.extend E σ).commutes _

theorem open_fixed (σ : G → R →ₐ[k] R) (U : Set G)
    (h : ∀ x, (∀ g ∈ U, σ g x = x) → ∀ g, σ g x = x) (x : E ⊗[k] R)
    (hx : ∀ g ∈ U, over E (σ g) x = x) (g : G) :
    over E (σ g) x = x := by
  let b := Module.Free.chooseBasis k E
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  change (TensorProduct.equivFinsuppOfBasisLeft b (ScalarExtension.extend E (σ g) x)) i = _
  rw [ScalarExtension.coordinate]
  apply h
  intro t ht
  rw [← ScalarExtension.coordinate]
  exact congrArg (fun z ↦ TensorProduct.equivFinsuppOfBasisLeft b z i) (hx t ht)

end PeriodMinors
end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.IntegralTatePeriods
section


/-! # The cyclotomic period and all its integral powers over the coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
open scoped TensorProduct Classical
namespace PeriodMinors
variable {k : Type v} [Field k] {G E F R : Type u} [Field E] [Field F]
    [CommRing R] [Algebra k R] [Algebra k E] [Algebra k F]

def rightInc (k E : Type*) [Field k] [Field E] [Algebra k E] {R : Type u}
    [CommRing R] [Algebra k R] : R →+* E ⊗[k] R :=
  (Algebra.TensorProduct.includeRight : R →ₐ[k] E ⊗[k] R).toRingHom

theorem over_right (E : Type u) [Field E] [Algebra k E] (σ : R →ₐ[k] R) (x : R) :
    over E σ (rightInc k E x) = rightInc k E (σ x) := by
  change Algebra.TensorProduct.map (AlgHom.id E E) σ (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] (σ x)
  rw [Algebra.TensorProduct.map_tmul]
  rfl

theorem right_scalar (x : k) :
    rightInc k E (algebraMap k R x) = algebraMap E (E ⊗[k] R) (algebraMap k E x) := by
  change 1 ⊗ₜ[k] (algebraMap k R x) = _
  rw [← Algebra.TensorProduct.algebraMap_apply',IsScalarTower.algebraMap_apply k E]

theorem integral_twist {C : Type u} [CommRing C] (σ : C →+* C) (j : E →+* C)
    (x : Eˣ) (t : Cˣ) (h : σ t.val = j x.val * t.val) (n : ℤ) :
    σ (t^n).val = j (x^n).val * (t^n).val := by
  have ht : Units.map σ.toMonoidHom t = Units.map j.toMonoidHom x * t := Units.ext h
  have he := congrArg (fun u ↦ u ^ n) ht
  dsimp only at he
  rw [← map_zpow,mul_zpow,← map_zpow] at he
  exact congrArg Units.val he

theorem tate (E : Type u) [Field E] [Algebra k E]
    (σ : R →ₐ[k] R) (x : kˣ) (t : Rˣ) (h : σ t.val = algebraMap k R x.val * t.val) (n : ℤ) :
    let u := Units.map (rightInc k E).toMonoidHom t
    over E σ (u^n).val = algebraMap E _ ((Units.map (algebraMap k E).toMonoidHom x)^n).val *
      (u^n).val := by
  apply integral_twist
  change over E σ (rightInc k E t.val) =
    algebraMap E _ (algebraMap k E x.val) * rightInc k E t.val
  rw [over_right,h,map_mul,right_scalar]

end PeriodMinors
end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.TransportOfOrdinaryPeriods
section


/-! # Transport of an entire period basis and its triangular coordinates -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
open scoped TensorProduct Classical
namespace PeriodMinors
variable {k : Type v} [Field k] {G E F R : Type u} [Field E] [Field F]
    [CommRing R] [Algebra k R] [Algebra k E] [Algebra k F]
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem lift_comparison (j : F →ₐ[k] E) (σ : R →ₐ[k] R)
    (T : Matrix ι ι F) (Y : GL ι (F ⊗[k] R))
    (hy : (algebraMap F _).mapMatrix T * (over F σ).mapMatrix Y.val = Y.val) :
    let Z := GeneralLinearGroup.map (stepUp j) Y
    (algebraMap E _).mapMatrix (j.toRingHom.mapMatrix T) *
      (over E σ).mapMatrix Z.val = Z.val := by
  have ht : (stepUp j).mapMatrix ((algebraMap F (F ⊗[k] R)).mapMatrix T) =
      (algebraMap E (E ⊗[k] R)).mapMatrix (j.toRingHom.mapMatrix T) := by
    ext i l
    exact stepUp_scalar j (T i l)
  have hc : (stepUp j).mapMatrix ((over F σ).mapMatrix Y.val) =
      (over E σ).mapMatrix ((stepUp j).mapMatrix Y.val) := by
    ext i l
    exact stepUp_commutes j σ (Y.val i l)
  have he := congrArg (stepUp j).mapMatrix hy
  rw [map_mul,ht,hc] at he
  exact he

theorem conjugate_comparison (σ : R →ₐ[k] R) (T : Matrix ι ι E) (X : GL ι E)
    (Y : GL ι (E ⊗[k] R))
    (hy : (algebraMap E _).mapMatrix T * (over E σ).mapMatrix Y.val = Y.val) :
    let j := algebraMap E (E ⊗[k] R)
    let Z := GeneralLinearGroup.map j X⁻¹ * Y
    j.mapMatrix (X.inv * T * X.val) * (over E σ).mapMatrix Z.val = Z.val := by
  let j := algebraMap E (E ⊗[k] R)
  have ht : (over E σ).mapMatrix (j.mapMatrix X.inv) = j.mapMatrix X.inv := by
    ext i l
    exact over_fixed σ _
  change j.mapMatrix (X.inv * T * X.val) *
      (over E σ).mapMatrix (j.mapMatrix X.inv * Y.val) = j.mapMatrix X.inv * Y.val
  rw [map_mul,map_mul,map_mul,ht,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (j.mapMatrix X.val),← map_mul,X.val_inv,map_one,Matrix.one_mul,hy]

end PeriodMinors
end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.OrdinaryPeriodDescent
section


/-! # Ordinary diagonal characters over a ring of crystalline periods -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
open scoped TensorProduct Classical
namespace PeriodMinors
variable {k : Type v} [Field k] {G E F R : Type u} [Field E] [Field F]
    [CommRing R] [Algebra k R] [Algebra k E] [Algebra k F]
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- This argument works with zero divisors in the coefficient tensor product. -/
theorem diagonal [Nontrivial R] (j : F →ₐ[k] E) (σ : G → R →ₐ[k] R) (U : Set G)
    (hσ : ∀ x, (∀ g ∈ U, σ g x = x) → ∀ g, σ g x = x)
    (t : Rˣ) (c : G → kˣ) (ht : ∀ g, σ g t.val = algebraMap k R (c g).val * t.val)
    (T : G → Matrix ι ι F) (Y : GL ι (F ⊗[k] R))
    (hy : ∀ g, (algebraMap F _).mapMatrix (T g) * (over F (σ g)).mapMatrix Y.val = Y.val)
    (a : ι ≃ Fin (Fintype.card ι)) (X : GL ι E) (b : G → ι → E)
    (hb : ∀ g i l, a i ≤ a l →
      (X.inv * j.toRingHom.mapMatrix (T g) * X.val) i l = if i = l then b g l else 0)
    (n : ι → ℤ) (h : ∀ g ∈ U, ∀ i, b g i = ((Units.map (algebraMap k E).toMonoidHom (c g))^n i).val) :
    ∀ g i, b g i = ((Units.map (algebraMap k E).toMonoidHom (c g))^n i).val := by
  letI : Nontrivial (E ⊗[k] R) :=
    (Algebra.TensorProduct.includeLeft_injective (S:=E) (A:=E) (algebraMap k R).injective).nontrivial
  let J := algebraMap E (E ⊗[k] R)
  let L := fun g ↦ J.mapMatrix (X.inv * j.toRingHom.mapMatrix (T g) * X.val)
  let Z := GeneralLinearGroup.map J X⁻¹ * GeneralLinearGroup.map (stepUp j) Y
  let c₀ := fun g i ↦ ((Units.map (algebraMap k E).toMonoidHom (c g))^n i).val
  let u := Units.map (rightInc k E).toMonoidHom t
  refine individual a J (fun g ↦ over E (σ g)) U (open_fixed σ U hσ)
    L Z b c₀ (fun i ↦ u ^ n i) ?_ ?_ ?_ ?_ ?_ h
  · intro g i l hil
    change J ((X.inv * j.toRingHom.mapMatrix (T g) * X.val) i l) = 0
    rw [hb g i l hil.le,if_neg (fun he ↦ hil.ne (congrArg a he)),map_zero]
  · intro g i
    change J ((X.inv * j.toRingHom.mapMatrix (T g) * X.val) i i) = _
    rw [hb g i i le_rfl,if_pos rfl]
  · intro g
    exact conjugate_comparison (σ g) _ X _ (lift_comparison j (σ g) _ _ (hy g))
  · intro g i
    exact tate E (σ g) (c g) t (ht g) (n i)
  · intro g i
    exact Units.ne_zero _

end PeriodMinors
end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.RationalInertiaPeriods
section


/-! # Fixed fields of inertia and the cyclotomic period of the rational ring -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
open scoped TensorProduct Classical
open Coefficient OrderedFlag
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

def placeAt (v : PointAt K p) : atPrime K p :=
  ⟨v.v,(not_iff_not.mp below_ne).mp v.char⟩

abbrev atInertia (B : RationalTheory.{u}) (v : PointAt K p) :=
  B.atPlace (placeAt v) v.w v.above

def inertiaAction (B : RationalTheory.{u}) (v : PointAt K p) (g : inertia v.w) :
    (atInertia B v).R →ₐ[ℚ_[p]] (atInertia B v).R :=
  ((atInertia B v).σ (AtCoefficient.incl v.w g)).toAlgHom

def rationalEpsilon (v : PointAt K p) (g : inertia v.w) : ℚ_[p]ˣ :=
  Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom (epsilon K p g.val)

/-- Fontaine, Exposé III, Proposition 5.1.2(i) over the completion of
the maximal unramified extension and its finite extensions, as in 5.1.5.
They have the same residue field. The second input is the period t. -/
structure InertiaPeriods (B : RationalTheory.{u}) : Prop where
  fixed : ∀ {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (v : PointAt K p), ∃ W : Set (atInertia B v).R, ∀ U : OpenSubgroup (inertia v.w),
      ∀ x, (∀ g ∈ U, inertiaAction B v g x = x) ↔ x ∈ W
  period : ∀ {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (v : PointAt K p), ∃ t : (atInertia B v).Rˣ, ∀ g, inertiaAction B v g t.val =
      algebraMap ℚ_[p] _ (rationalEpsilon v g).val * t.val

theorem InertiaPeriods.same (H : InertiaPeriods B) (v : PointAt K p)
    (U : OpenSubgroup (inertia v.w)) (x : (atInertia B v).R)
    (h : ∀ g ∈ U, inertiaAction B v g x = x) (g : inertia v.w) :
    inertiaAction B v g x = x := by
  obtain ⟨W,hw⟩ := H.fixed v
  exact (hw ⊤ x).mpr ((hw U x).mp h) g (by simp)

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.TheUnramifiedSubfieldAndTheRationalPeriodRing
section



/-! # The rational period ring and the actual unramified subfields -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField

abbrev maximalUnramified (p : ℕ) [Fact p.Prime] :=
  fixedField (Inertial.subgroup p)

abbrev unramified (L : IntermediateField ℚ_[p] (A p)) := L ⊓ maximalUnramified p

def intoUnramified (L : IntermediateField ℚ_[p] (A p)) :
    unramified L →ₐ[ℚ_[p]] maximalUnramified p :=
  inclusion inf_le_right

theorem finite_unramified (L : IntermediateField ℚ_[p] (A p)) (h : FiniteDimensional ℚ_[p] L) :
    FiniteDimensional ℚ_[p] (unramified L) := by
  haveI := h
  let e : unramified L →ₐ[ℚ_[p]] L := inclusion inf_le_left
  exact Module.Finite.of_injective e.toLinearMap e.injective

/-- One rational period algebra with the action of the absolute
Galois group over the rational field. -/
structure Model (p : ℕ) [Fact p.Prime] where
  R : Type
  [ring : CommRing R]
  [nontriv : Nontrivial R]
  [base : Algebra ℚ_[p] R]
  σ : G p →* (R ≃ₐ[ℚ_[p]] R)
  j : maximalUnramified p →ₐ[ℚ_[p]] R

attribute [instance] Model.ring Model.nontriv Model.base

/-- Fontaine, Exposé III, Proposition 5.1.2(i), also over the complete
maximal unramified base of §5.1.5, and the invertible period t. -/
structure Laws (B : Model p) : Prop where
  fixed : ∀ L : IntermediateField ℚ_[p] (A p), FiniteDimensional ℚ_[p] L → ∀ x : B.R,
    (∀ s : G p, (∀ a : L, s a.val = a.val) → B.σ s x = x) ↔
      ∃ a : unramified L, B.j (intoUnramified L a) = x
  inertia : ∀ L : IntermediateField ℚ_[p] (A p), FiniteDimensional ℚ_[p] L → ∀ x : B.R,
    (∀ s : G p, (∀ a : L, s a.val = a.val) → Inertia s → B.σ s x = x) →
      ∀ s : G p, Inertia s → B.σ s x = x
  period : ∃ t : B.Rˣ, ∀ s : G p,
    B.σ s t.val = algebraMap ℚ_[p] B.R (algebraMap ℤ_[p] ℚ_[p] (χ s).val) * t.val

abbrev Models := ∀ (p : ℕ) [Fact p.Prime], Model p
def Valid (B : Models) : Prop := ∀ (p : ℕ) [Fact p.Prime], Laws (B p)

end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.WeilInertiaOnCharacters
section



/-! # Equality of Weil and Galois inertia on a line with finite inertia -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped Classical
variable [Group I] {u : I →* G} {ε : I → F}
    {k₀ : Type v} [Field k₀] [Algebra k₀ F] {d : ℕ}
namespace CharacterPeriods

variable [TopologicalSpace I] [TopologicalSpace F] [T1Space F]
    {B₀ : Type u} [CommRing B₀] [Algebra k₀ B₀]

omit [Fintype I] in
theorem open_kernel (δ : I →* F) (hc : Continuous δ) (hf : Set.Finite (Set.range δ)) :
    IsOpen (δ.ker : Set I) := by
  have e : (δ.ker : Set I) = δ ⁻¹' (Set.range δ \ {1})ᶜ := by
    ext i
    change δ i = 1 ↔ δ i ∉ Set.range δ \ {1}
    simp [Set.mem_range_self]
  rw [e]
  exact (hf.diff.isClosed.isOpen_compl).preimage hc

omit [Fintype I] in
theorem identify (δ χ : I →* F) (hc : Continuous δ) (hf : Set.Finite (Set.range δ))
    (hw : IsLocallyConstant χ) (σ : I → B₀ →ₐ[k₀] B₀)
    (hσ : ∀ U : OpenSubgroup I, ∀ x, (∀ g ∈ U, σ g x = x) → ∀ g, σ g x = x)
    (x : F ⊗[k₀] B₀) (hx : x ≠ 0) (h : ∀ g, δ g • over F (σ g) x = χ g • x) :
    ∀ g, χ g = δ g := by
  let U : OpenSubgroup I := ⟨δ.ker ⊓ χ.ker,
    (open_kernel δ hc hf).inter (hw.isOpen_fiber 1)⟩
  have hU : ∀ g ∈ U, over F (σ g) x = x := by
    intro g hg
    obtain ⟨hd,ht⟩ : δ g = 1 ∧ χ g = 1 := hg
    simpa only [hd,ht,one_smul] using h g
  intro g
  have e := h g
  rw [open_fixed σ U (hσ U) x hU g] at e
  exact smul_left_injective F hx e.symm

end CharacterPeriods
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.CharactersByFiltration
section


/-! # Tate twist, dimensions of the filtration and Sen's theorem -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped Classical
variable [Group I] {u : I →* G} {ε : I → F}
    {k₀ : Type v} [Field k₀] [Algebra k₀ F] {d : ℕ}
namespace CharacterPeriods

/-- Dimensions after forgetting the coefficient field of degree d.
The recorded characters are the semistable characters over the
chosen extension, with coefficients in the finite coefficient field. -/
structure Data (k₀ : Type v) [Field k₀] [Algebra k₀ F] (u : I →* G) (ε : I → F) (d : ℕ) where
  [onInertia : TopologicalSpace I]
  [top : TopologicalSpace F]
  [hausdorff : T1Space F]
  cyc : G →* F
  convention : ∀ t, ε t = (cyc (u t))⁻¹
  recorded : (G →* F) → Prop
  level : (G →* F) → ℤ → ℕ
  weil : (G →* F) → I →* F
  tate : ∀ δ, recorded δ → recorded (δ * cyc)
  shift : ∀ δ, recorded δ → ∀ j, level (δ * cyc) j = level δ (j+1)
  crystalline : ∀ δ, recorded δ → weil (δ * cyc) = weil δ
  continuous : ∀ δ, recorded δ → Continuous (δ.comp u)
  smooth : ∀ δ, recorded δ → IsLocallyConstant (weil δ)
  sen : ∀ δ, recorded δ → level δ 0 = d → level δ 1 = 0 →
    Set.Finite (Set.range (δ.comp u))
  ring : Type u
  [period : CommRing ring]
  [scalar : Algebra k₀ ring]
  σ : I → ring →ₐ[k₀] ring
  fixed : ∀ U : OpenSubgroup I, ∀ x, (∀ g ∈ U, σ g x = x) → ∀ g, σ g x = x
  vector : ∀ δ, recorded δ → ∃ x : F ⊗[k₀] ring, x ≠ 0 ∧
    ∀ g, δ (u g) • over F (σ g) x = weil δ g • x

namespace Data
variable (T : Data k₀ u ε d)

def pureWeight (δ : G →* F) (k : ℤ) :=
  T.recorded δ ∧ T.level δ k = d ∧ T.level δ (k+1) = 0

def lines : Lines G I F :=
  fun δ τ b ↦ T.pureWeight δ b ∧ ⇑(T.weil δ) = τ

def laws : CharacterLaws u ε T.lines where
  cyc := T.cyc
  convention := T.convention
  weight := T.pureWeight
  inertia δ := T.weil δ
  data _ _ _ h := h
  twist δ k h := by
    refine ⟨T.tate δ h.1,?_,?_⟩
    · rw [T.shift δ h.1,sub_add_cancel,h.2.1]
    · rw [T.shift δ h.1,sub_add_cancel,h.2.2]
  inertia_twist δ _ h := by rw [T.crystalline δ h.1]
  sen δ h := T.sen δ h.1 h.2.1 h.2.2
  finite δ h hf := by
    letI := T.onInertia
    letI := T.top
    letI := T.hausdorff
    letI := T.period
    letI := T.scalar
    obtain ⟨x,hx,he⟩ := T.vector δ h.1
    exact identify (δ.comp u) (T.weil δ) (T.continuous δ h.1) hf (T.smooth δ h.1)
      T.σ T.fixed x hx he

end Data
end CharacterPeriods
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.LeadingTermOfASemistablePeriod
section



/-! # A leading term in a polynomial period ring with translation action -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
variable {k : Type v} [Field k] {I G F R T : Type u} [Group I] [Group G]
    [Field F] [Algebra k F] [CommRing R] [Algebra k R] [Nontrivial R] [CommRing T]
    {S : I → R →ₐ[k] R} {c : I → R} {u₁ : I →* G} {ε : I → F} {d : ℕ}

theorem top_translation (x : T) (P : T[X]) {n : ℕ} (h : P.natDegree ≤ n) :
    (P.comp (X + C x)).coeff n = P.coeff n := by
  have he : hasseDeriv n P = C (P.coeff n) := by
    ext i
    rw [hasseDeriv_coeff,coeff_C]
    by_cases hi : i = 0
    · simp [hi]
    · rw [if_neg hi,coeff_eq_zero_of_natDegree_lt (show P.natDegree < i+n by omega),
        mul_zero]
  rw [← taylor_apply,taylor_coeff,he,eval_C]

def semistable (F : Type u) [Field F] [Algebra k F] (σ : R →ₐ[k] R) (a : R) :
    (F ⊗[k] R)[X] →+* (F ⊗[k] R)[X] :=
  (compRingHom (X + C (1 ⊗ₜ[k] a))).comp (mapRingHom (over F σ))

omit [Nontrivial R] in
theorem top_semistable (σ : R →ₐ[k] R) (a : R) (P : (F ⊗[k] R)[X]) :
    (semistable F σ a P).coeff P.natDegree = over F σ P.leadingCoeff := by
  change ((P.map (over F σ)).comp (X + C (1 ⊗ₜ[k] a))).coeff P.natDegree = _
  rw [top_translation _ _ natDegree_map_le,coeff_map]
  rfl

omit [Nontrivial R] in
theorem semistable_constant (σ : R →ₐ[k] R) (a : R) (x : F ⊗[k] R) :
    semistable F σ a (C x) = C (over F σ x) := by
  change ((C x).map (over F σ)).comp (X + C (1 ⊗ₜ[k] a)) = _
  rw [map_C,C_comp]

end BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods

end
end


-- Positive.ExtractingTheCrystallineInertiaVector
section


/-! # A crystalline eigenvector from the highest logarithmic coefficient -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
variable {k : Type v} [Field k] {I G F R T : Type u} [Group I] [Group G]
    [Field F] [Algebra k F] [CommRing R] [Algebra k R] [Nontrivial R] [CommRing T]
    {S : I → R →ₐ[k] R} {c : I → R} {u₁ : I →* G} {ε : I → F} {d : ℕ}

def Based (S : I → R →ₐ[k] R) (c : I → R) (δ ω : I →* F)
    (P : ((F ⊗[k] R)[X])ˣ) : Prop :=
  ∀ g, C (algebraMap F _ (δ g)) * semistable F (S g) (c g) P.val =
    C (algebraMap F _ (ω g)) * P.val

variable {δ ω τ ξ : I →* F} {P Q : ((F ⊗[k] R)[X])ˣ}

theorem Based.coefficient (h : Based S c δ ω P) :
    ∃ x : F ⊗[k] R, x ≠ 0 ∧ ∀ g, δ g • over F (S g) x = ω g • x := by
  refine ⟨P.val.leadingCoeff,leadingCoeff_ne_zero.mpr P.ne_zero,fun g ↦ ?_⟩
  have e := congrArg (fun y : (F ⊗[k] R)[X] ↦ y.coeff P.val.natDegree) (h g)
  dsimp only at e
  rw [coeff_C_mul,coeff_C_mul,top_semistable] at e
  rw [Algebra.smul_def,Algebra.smul_def]
  exact e

omit [Nontrivial R] in
theorem Based.product (h : Based S c δ ω P) (j : Based S c τ ξ Q) :
    Based S c (δ * τ) (ω * ξ) (P * Q) := by
  intro g
  rw [MonoidHom.mul_apply,MonoidHom.mul_apply,map_mul,map_mul,map_mul,map_mul,
    Units.val_mul,map_mul,mul_mul_mul_comm,h g,j g,mul_mul_mul_comm]

end BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods

end
end


-- Positive.CancellationOfSemistablePeriodBases
section


/-! # Quotients of period bases with the same Galois action -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
variable {k : Type v} [Field k] {I G F R T : Type u} [Group I] [Group G]
    [Field F] [Algebra k F] [CommRing R] [Algebra k R] [Nontrivial R] [CommRing T]
    {S : I → R →ₐ[k] R} {c : I → R} {u₁ : I →* G} {ε : I → F} {d : ℕ}

variable {δ ω τ ξ : I →* F} {P Q : ((F ⊗[k] R)[X])ˣ}
omit [Nontrivial R]

theorem Based.reciprocal (h : Based S c δ ω P) : Based S c ω δ P⁻¹ := by
  intro g
  let s := semistable F (S g) (c g)
  apply P.isUnit.mul_right_cancel
  rw [mul_right_comm,← h g,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one,
    mul_assoc,Units.inv_mul,mul_one]

theorem Based.cancel (h : Based S c (δ * τ) (ω * τ) P) : Based S c δ ω P := by
  intro g
  have hu : IsUnit (C (algebraMap F (F ⊗[k] R) (τ g))) :=
    ((Group.isUnit g).map τ).map ((C : F ⊗[k] R →+* (F ⊗[k] R)[X]).comp (algebraMap F _))
  apply hu.mul_left_cancel
  have he := h g
  rw [MonoidHom.mul_apply,MonoidHom.mul_apply,map_mul,map_mul,map_mul,map_mul,
    mul_comm (C (algebraMap F _ (δ g))),mul_comm (C (algebraMap F _ (ω g))),
    mul_assoc,mul_assoc] at he
  exact he

theorem Based.ratio (h : Based S c δ ω P) (j : Based S c δ ξ Q) :
    Based S c ξ ω (P * Q⁻¹) := by
  apply Based.cancel (τ:=δ)
  rw [mul_comm ξ]
  exact h.product j.reciprocal

end BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods

end
end


-- Positive.UnderlyingLineDimensions
section



/-! # Underlying filtration dimensions of a one-dimensional period quotient -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

variable {W : Submodule F (Fin n → F)} {z : F} {w : ℕ} {χ : I → F}
    [Group I] {u : I →* G} {ε : I → F}
omit [Fintype I]

omit [Normal ℚ_[p] F] in
theorem labelled_count : Fintype.card (Y.X.Label × Y.X.H) = finrank ℚ_[p] Y.X.E :=
  Coefficient.count Y.X.H

omit [Group I] in
theorem quotient_depth
    (h : Y.component.compatible.X.corresponds C U)
    (h' : Y.component.compatible.X.corresponds C' W)
    (e : LineLayer (Y.X.flags Y.regular) Φ M θ U W z χ w) (j : ℕ) :
    Y.dimension C' j =
      Y.dimension C j + if j ≤ w then finrank ℚ_[p] Y.X.E else 0 := by
  rw [Y.of_depth h',Y.of_depth h,← Y.labelled_count,Fintype.card_prod]
  simp only [e.filtration,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_add]
  by_cases hw : j ≤ w
  · rw [if_pos hw,if_pos hw,mul_one,mul_comm (Fintype.card Y.X.H) (Fintype.card Y.X.Label)]
  · rw [if_neg hw,if_neg hw,mul_zero,mul_zero]

theorem recognized (T : CharacterPeriods.Data ℚ_[p] u ε (finrank ℚ_[p] Y.X.E))
    (h : Y.component.compatible.X.corresponds C U)
    (h' : Y.component.compatible.X.corresponds C' W)
    (e : LineLayer (Y.X.flags Y.regular) Φ M θ U W z χ w)
    (δ : G →* F) (hd : T.recorded δ)
    (d : ∀ j : ℕ, Y.dimension C' j = Y.dimension C j + T.level δ j) :
    T.pureWeight δ w := by
  have level (j : ℕ) := Nat.add_left_cancel ((d j).symm.trans (Y.quotient_depth h h' e j))
  refine ⟨hd,?_,?_⟩
  · rw [level,if_pos le_rfl]
  · rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,level,if_neg (Nat.not_succ_le_self w)]

omit [Group I] in
theorem detected (a : Y.rational.Intrinsic C')
    (h' : Y.component.compatible.X.corresponds C' W)
    (e : LineLayer (Y.X.flags Y.regular) Φ M θ U W z χ w) :
    ∃ x ∈ C', Y.X.read x ∉ U := by
  by_contra! hn
  have he : Y.projected C' ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  rw [Y.projected_eq a h'] at he
  have hd := Submodule.finrank_mono he
  rw [e.one] at hd
  exact Nat.not_succ_le_self _ hd

end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ComparisonWithDescent
section


/-! # The exact comparison on rational subobjects with coefficients and descent -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

variable {W : Submodule F (Fin n → F)} {z : F} {w : ℕ} {χ : I → F}
    [Group I] {u : I →* G} {ε : I → F}
omit [Fintype I]

/-- The inverse comparison for subobjects with coefficients and descent.
The character comparison gives the unlabelled filtration of the quotient
and the action of inertia on its Weil module. No ordering of eigenvalues
or chosen subspaces in the eigenbasis enters these conditions. -/
structure ExactWithDescent (Y : Description κ ν Φ M) (r : G →* Matrix ι ι F)
    (u : I →* G) (ε : I → F) where
  characters : CharacterPeriods.Data ℚ_[p] u ε (finrank ℚ_[p] Y.X.E)
  restrict : I → Y.X.H
  image : ∀ C : Submodule Y.X.K Y.X.V, Y.X.invariant C → Y.period.forget.WeaklyAdmissible C →
    Submodule F (ι → F)
  rank : ∀ (C : Submodule Y.X.K Y.X.V) a b, finrank Y.X.K C = finrank ℚ_[p] Y.X.E * finrank F (image C a b)
  stable : ∀ C a b, Stable r (image C a b)
  mono : ∀ C a b D e f, C ≤ D → image C a b ≤ image D e f
  quotient : ∀ C a b D e f (δ : G →* F), C ≤ D →
    finrank F (image D e f) = finrank F (image C a b) + 1 →
    ByScalar r (image C a b) (image D e f) δ →
    characters.recorded δ ∧
    (∀ j : ℕ, Y.dimension D j = Y.dimension C j + characters.level δ j) ∧
    ∀ t, ∀ x ∈ D,
      Y.X.read (Y.X.op (restrict t) x) - characters.weil δ t • Y.X.read x ∈ Y.projected C

namespace ExactWithDescent
variable {Y} (E₀ : Y.ExactWithDescent r u ε)

def inBasis (θ : Fin n → I → F) :=
  ∀ t x, Y.X.read (Y.X.op (E₀.restrict t) x) = inertiaMatrix θ t *ᵥ Y.X.read x

def object (C : Submodule Y.X.K Y.X.V) (a : Y.rational.Intrinsic C)
    (b : Y.period.forget.WeaklyAdmissible C) :=
  E₀.image C (Y.admissible_actions a) b

theorem rank_of_object (a : Y.rational.Intrinsic C)
    (b : Y.period.forget.WeaklyAdmissible C) (h : Y.component.compatible.X.corresponds C U) :
    finrank F (E₀.object C a b) = finrank F U := by
  have he := Ambient.multiplicity Y.component.compatible C h
  have re : finrank Y.X.K C = finrank ℚ_[p] Y.X.E * finrank F U :=
    he.trans (congrArg (· * finrank F U) Y.labelled_count)
  exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R:=ℚ_[p]) (M:=Y.X.E))
    ((E₀.rank C (Y.admissible_actions a) b).symm.trans re)

end ExactWithDescent
end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.UniquenessOfTheInertialCharacterOfAPeriodBasis
section


/-! # A smooth inertial character is determined by a semistable period basis -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
variable {k : Type v} [Field k] {I G F R T : Type u} [Group I] [Group G]
    [Field F] [Algebra k F] [CommRing R] [Algebra k R] [Nontrivial R] [CommRing T]
    {S : I → R →ₐ[k] R} {c : I → R} {u₁ : I →* G} {ε : I → F} {d : ℕ}

variable [TopologicalSpace I] {δ ω ξ : I →* F} {P Q : ((F ⊗[k] R)[X])ˣ}

def SameFixed (S : I → R →ₐ[k] R) : Prop :=
  ∀ U : OpenSubgroup I, ∀ x : R, (∀ g ∈ U, S g x = x) → ∀ g, S g x = x

theorem Based.unique (h : Based S c δ ω P) (j : Based S c δ ξ Q)
    (hf : SameFixed S) (hw : IsLocallyConstant ω) (hx : IsLocallyConstant ξ) : ω = ξ := by
  obtain ⟨x,hn,he⟩ := (h.ratio j).coefficient
  let U : OpenSubgroup I := ⟨ξ.ker ⊓ ω.ker,(hx.isOpen_fiber 1).inter (hw.isOpen_fiber 1)⟩
  have hu : ∀ g ∈ U, over F (S g) x = x := by
    intro g hg
    obtain ⟨a,b⟩ : ξ g = 1 ∧ ω g = 1 := hg
    simpa only [a,b,one_smul] using he g
  apply MonoidHom.ext
  intro g
  have e := he g
  rw [open_fixed S U (hf U) x hu g] at e
  exact smul_left_injective F hn e.symm

end BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods

end
end
