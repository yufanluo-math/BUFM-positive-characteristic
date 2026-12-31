import CoreBatch10417
import CoreBatch10419
import CoreBatch10384
import CoreBatch10410
import CoreBatch10414
import CoreBatch10358
import CoreBatch10293
import CoreBatch10326
import BUFM.FixedPower
import CoreBatch10383
import CoreBatch00499
import CoreBatch10402
import Mathlib.Algebra.Polynomial.Derivative


-- Positive.TheFilteredPeriodComparisonDescendsToMatchingSubspaces
section


/-! # Restriction of the filtered comparison to two matching subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

namespace Restriction
variable {W : Type u} [AddCommGroup W] [Module k W]
    {C : Submodule K V} {U : Submodule k W} {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {σ : K ≃ₐ[k] K} {v : K → ℚ} {P : Arithmetic L t σ v}
    {ψ : V → V} {f : ℤ → Submodule L (L ⊗[K] V)}

theorem geometric [FiniteDimensional K V] (H : Matched e C U)
    (ψ' : C → C) (hp : ∀ x, (ψ' x).val = ψ x.val)
    (he : P.geometric ψ f e)
    (hf : Antitone f) (lo : ∃ j, f j = ⊤) (hi : ∃ j, f j = ⊥) :
    P.geometric ψ' (Induced.steps C f) (inside H) := by
  letI := scalarRing P.B.j k
  obtain ⟨hφ,d,hd,hf'⟩ := he
  have hD := base_extension H hd
  refine ⟨inside_frobenius H ψ' hp hφ,inside hD,inside_extension H hD hd,?_⟩
  intro a x
  rw [← Induced.strict C P.B.i P.Λ hf lo hi,hf',← inside_map hD,step_subspace]

end Restriction

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.OneChangeOfBasisForEveryOperatorOfTheSemistableModule
section



/-! # Specializing the intertwining matrix back to the coefficient field -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}


variable [Algebra K F] [Algebra F D] [Algebra K D] [Algebra R D]
    [IsScalarTower K R D] [IsScalarTower K F D]
    (Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))
    (Y : V →ₗ[K] (Fin n → F))

variable [Algebra E F]
    (p : C →+* D)
    (hc : ∀ x b, operate (AlgHom.id k R) (scalarOp k ι b) (value Z x) = value Z (a b x))
    (hy : ∀ b x, Y (a b x) = algebraMap E F b • Y x)

variable [DecidableEq ι] [Fintype ι]
    (hi : ∀ b, p (i b) = algebraMap F D (algebraMap E F b))
    (hj : ∀ r, p (j r) = algebraMap R D r)

open Filter Topology LocalComparison.PeriodEquation
variable [TopologicalSpace G]
    {T : G → C →+* C} {s : G →* Matrix (Fin n) (Fin n) F}
    {ι₀ : F →+* C} {X : GL (Fin n) C}

include hc hy hi hj in
theorem one_basis [Nontrivial D] [IsAlgClosed F]
    (hp : p.comp ι₀ = algebraMap F D)
    (hs : Submodule.span F (Set.range Y) = ⊤)
    (hx : ∀ᶠ g in 𝓝 (1 : G), comparison ι₀ (T g) (s g) 1 X)
    (hw : ∀ᶠ g in 𝓝 (1 : G), ∀ x,
      ι₀.mapMatrix (s g) *ᵥ (T g ∘ project d i j (value Z x)) = project d i j (value Z x)) :
    ∃ W : GL (Fin n) F, ∀ (B : C →+* C) (M N A : Matrix (Fin n) (Fin n) F) (l : V → V),
      (∀ z, (∀ᶠ g in 𝓝 (1 : G), T g z = z) → B z = z) →
      comparison ι₀ B M (ι₀.mapMatrix N) X →
      (∀ x, ι₀.mapMatrix M *ᵥ (B ∘ project d i j (value Z x)) =
        project d i j (value Z (l x))) →
      (∀ x, A *ᵥ Y x = Y (l x)) →
      A * W.val = W.val * N := by
  obtain ⟨U,hU⟩ := identified d i j Z Y p hc hy hi hj hs
  obtain ⟨W,hW⟩ := Specialization.descend (algebraMap F D) (change p U X)
  refine ⟨W,fun b M N A l hb hc' ht he ↦ hW _ _ ?_⟩
  exact simultaneous_operator (w:=fun x ↦ project d i j (value Z x))
    hp hs hU hx hw hb hc' ht he

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheCommonScalarRingForOneUnramifiedComponent
section



/-! # Imposing agreement on the unramified field -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.CoordinateComparison
open Matrix Module TensorProduct Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000

variable {k : Type v} [Field k]
    (K F R : Type u) [Field K] [Field F] [CommRing R]
    [Algebra k F] [Algebra k K] [Algebra k R] [Algebra K F] [IsScalarTower k K F]
    [Algebra K R[X]] [IsScalarTower k K R[X]]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

def merge : F ⊗[k] R →ₐ[k] F ⊗[K] R[X] :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k F (F ⊗[K] R[X]))
    (((Algebra.TensorProduct.includeRight : R[X] →ₐ[K] F ⊗[K] R[X]).restrictScalars k).comp
      Polynomial.CAlgHom)
    (fun _ _ ↦ Commute.all _ _)

def onComponent : (F ⊗[k] R)[X] →+* F ⊗[K] R[X] :=
  Polynomial.eval₂RingHom (merge (k:=k) K F R).toRingHom (1 ⊗ₜ[K] (X:R[X]))

theorem onComponent_pure (a : F) (x : R) :
    onComponent K F R (Polynomial.C (a ⊗ₜ[k] x)) =
      algebraMap F (F ⊗[K] R[X]) a * algebraMap R[X] (F ⊗[K] R[X]) (Polynomial.C x) := by
  unfold onComponent
  rw [coe_eval₂RingHom,eval₂_C]
  change merge K F R (a ⊗ₜ[k] x) = _
  rw [merge,Algebra.TensorProduct.lift_tmul]
  rfl

end BUFM.Periods.Weil.RationalDescent.CoordinateComparison

end
end


-- Positive.TheTwoMapsIntoTheChosenSemistableComponent
section


/-! # The common map respects both factors of the full period ring -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.CoordinateComparison
open Matrix Module TensorProduct Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000

variable {k : Type v} [Field k]
    (K F R : Type u) [Field K] [Field F] [CommRing R]
    [Algebra k F] [Algebra k K] [Algebra k R] [Algebra K F] [IsScalarTower k K F]
    [Algebra K R[X]] [IsScalarTower k K R[X]]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem onComponent_left (a : F) :
    onComponent (k:=k) K F R (extendCoefficient F k R a) =
      algebraMap F (F ⊗[K] R[X]) a := by
  change onComponent K F R (Polynomial.C (a ⊗ₜ[k] (1:R))) = _
  rw [onComponent_pure,map_one,map_one,mul_one]

theorem onComponent_right (b : R[X]) :
    onComponent (k:=k) K F R (extendRing F b) =
      algebraMap R[X] (F ⊗[K] R[X]) b := by
  have he : (onComponent (k:=k) K F R).comp (extendRing F).toRingHom =
      algebraMap R[X] (F ⊗[K] R[X]) := by
    apply Polynomial.ringHom_ext
    · intro a
      change onComponent (k:=k) K F R (extendRing F (Polynomial.C a)) = _
      rw [on_constant,onComponent_pure,map_one,one_mul]
    change onComponent (k:=k) K F R (extendRing F X) = _
    rw [on_X,onComponent,coe_eval₂RingHom,eval₂_X]
    rfl
  exact DFunLike.congr_fun he b

end BUFM.Periods.Weil.RationalDescent.CoordinateComparison

end
end


-- Positive.SeparatedActionsRespectBothInclusionsIntoThePeriodRing
section



/-! # Operators on the two factors of the polynomial period ring -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.CoordinateComparison
open Matrix Module TensorProduct Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000

variable {k : Type v} [Field k]
    (F R : Type u) [Field F] [CommRing R]
    [Algebra k F] [Algebra k R]
open Constants
variable {F R} {A : (F ⊗[k] R)[X] →+* (F ⊗[k] R)[X]} {σ : R[X] →ₐ[k] R[X]}

theorem separated_right (x : R[X]) :
    separate (k:=k) F (extendRing F x) = 1 ⊗ₜ[k] x := by
  let i := Algebra.TensorProduct.includeRight (R:=k) (A:=F) (B:=R[X])
  have h : (separate (k:=k) F).comp (extendRing F).toRingHom = i.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change separate F (extendRing F (C a)) = 1 ⊗ₜ[k] C a
      rw [on_constant,separate_constant]
    change separate F (extendRing F X) = 1 ⊗ₜ[k] X
    rw [on_X,separate_X]
  exact DFunLike.congr_fun h x

theorem compatible_left (h : Compatible F A σ) (x : F) :
    A (extendCoefficient F k R x) = extendCoefficient F k R x := by
  apply separate_injective F
  rw [h]
  change BUFM.PositiveBG.Crystalline.ScalarExtension.extend F σ (separate F (C (x ⊗ₜ[k] (1:R)))) =
    separate F (C (x ⊗ₜ[k] (1:R)))
  rw [separate_constant,BUFM.PositiveBG.Crystalline.ScalarExtension.extend,Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply,map_one,map_one]

theorem compatible_right (h : Compatible F A σ) (x : R[X]) :
    A (extendRing F x) = extendRing F (σ x) := by
  apply separate_injective F
  rw [h,separated_right,separated_right,BUFM.PositiveBG.Crystalline.ScalarExtension.extend,Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]

end BUFM.Periods.Weil.RationalDescent.CoordinateComparison

end
end


-- Positive.ThePeriodBasisForTwoNestedMatchedSubobjects
section


/-! # A single period basis for two nested matched subobjects -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
open TensorProduct
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W]
    {M N : Submodule k W}

variable {L V : Type u} [Field L] [Algebra L C] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [FiniteDimensional k W]
    [Module L (C ⊗[k] W)] [IsScalarTower L C (C ⊗[k] W)]
    {n : ℕ} {P Q : Submodule L V} {A : ℕ → Submodule L V}
    {f : ℕ → V →ₗ[L] C ⊗[k] W}

theorem matched_basis (ha : Antitone A) (h₀ : A 0 = ⊤) (hend : A n = ⊥)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (hs : space C A f ⊤ = ⊤) (hd : finrank k W = finrank L V)
    (h : M ≤ N) (hp : P ≤ Q) (hm : finrank k M = finrank L P)
    (hq : finrank k N = finrank L Q)
    (hc : ∀ j, ∀ x ∈ P ⊓ A j, f j x ∈ M.baseChange C)
    (ht : ∀ j, ∀ x ∈ Q ⊓ A j, f j x ∈ N.baseChange C) :
    ∃ (ρ : W →ₗ[k] slice M N) (b : Basis (Index P Q A n) C (C ⊗[k] slice M N)),
      (∀ x : N, ρ x.val = proj M N x) ∧ ∀ i, b i = ρ.baseChange C (values f i) := by
  have he : finrank C (C ⊗[k] W) = finrank L V := finrank_baseChange.trans hd
  have h₁ := space_eq ha hn h₀ hend he hs ((absolute_rank C M).trans hm) hc
  have h₂ := space_eq ha hn h₀ hend he hs ((absolute_rank C N).trans hq) ht
  obtain ⟨ρ,hρ,h₃,h₄⟩ := projection C h
  rw [← h₁] at h₃
  rw [← h₂] at h₄
  let Y := C ⊗[k] slice M N
  letI := Module.compHom Y (algebraMap L C)
  haveI : IsScalarTower L C Y := IsScalarTower.of_compHom L C Y
  have hu : finrank C (C ⊗[k] slice M N) + finrank L P = finrank L Q := by
    rw [finrank_baseChange,← hm,← hq]
    exact slice_rank h
  obtain ⟨b,hb⟩ := projected (Y:=Y) ha hn hp h₀ hend (ρ.baseChange C) h₃ h₄ hu
  exact ⟨ρ,b,hρ,hb⟩
end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.DerivingAllQuotientCoordinatesFromOneGradedComparison
section


/-! # All dual coordinates arise from the ambient graded comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
open TensorProduct
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W]
    {M N : Submodule k W}

variable {L V : Type u} [Field L] [Algebra L C] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [FiniteDimensional k W]
    [Module L (C ⊗[k] W)] [IsScalarTower L C (C ⊗[k] W)]
    {n : ℕ} {P Q : Submodule L V} {A : ℕ → Submodule L V}
    {f : ℕ → V →ₗ[L] C ⊗[k] W}

theorem coordinates (ha : Antitone A) (h₀ : A 0 = ⊤) (hend : A n = ⊥)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (hs : space C A f ⊤ = ⊤) (hd : finrank k W = finrank L V)
    (h : M ≤ N) (hp : P ≤ Q) (hm : finrank k M = finrank L P)
    (hq : finrank k N = finrank L Q)
    (hc : ∀ j, ∀ x ∈ P ⊓ A j, f j x ∈ M.baseChange C)
    (ht : ∀ j, ∀ x ∈ Q ⊓ A j, f j x ∈ N.baseChange C) :
    ∃ b : Basis (Index P Q A n) C (slice M N →ₗ[k] C),
      ∀ (σ : C →ₐ[k] C) (r : W →ₗ[k] W) (χ : ℤ → C),
        (∀ x ∈ M, r x ∈ M) → (∀ x ∈ N, r x ∈ N) →
        (∀ j, ∀ x ∈ A j, TensorProduct.map σ.toLinearMap r (f j x) = χ j • f j x) →
        ∀ i (x y : N), y.val = r x.val →
          b i (proj M N y) = χ (wt i) * σ (b i (proj M N x)) := by
  obtain ⟨ρ,b,hρ,hb⟩ := matched_basis ha h₀ hend hn hs hd h hp hm hq hc ht
  refine ⟨dual b,?_⟩
  intro σ r χ hM hN hw i x y he
  refine dual_projected b hρ σ r hM hN (fun t ↦ χ (wt t)) ?_ i x y he
  exact fun t ↦ ⟨values f t,ht _ _ (lifts_mem t),hb t,hw _ _ (lifts_mem t).2⟩
end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.ComputingAChosenArithmeticFrobeniusOnTheRationalResidueField
section




/-! # The global arithmetic Frobenius on rational prime-to-p roots of unity -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

open Filter Topology

open Chart
variable {v : PointAt K p} (d : Position v) {g : decomp v.w}

theorem transported_power {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (a b : R) (q : ℕ)
    (h : residue R a = residue R b ^ q) : residue S (e a) = residue S (e b) ^ q := by
  have hx : a - b^q ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_sub,map_pow,sub_eq_zero,h]
  have hy : e (a - b^q) ∈ maximalIdeal S := (not_congr (isUnit_map_iff e _)).mpr hx
  rw [map_sub,map_pow] at hy
  rw [← map_pow,← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  exact hy

theorem integral_power (i : Identification v) (s : Loc v.v) (q : ℕ) (hp : PowerAt v.v s q)
    (y : Inertial.O p) :
    residue _ (onIntegral (i.push s) y) = (residue _ y) ^ q := by
  obtain ⟨x,rfl⟩ := i.integers.surjective y
  have ha : i.integers (integralAction s x) = onIntegral (i.push s) (i.integers x) := by
    apply Subtype.ext
    exact (i.push_apply s x.val).symm
  rw [← ha]
  exact transported_power i.integers (integralAction s x) x q (hp x)

theorem residue_power (hg : IsFrobenius v.w v.v g.val) (y : Inertial.O p) :
    residue _ (onIntegral (d.lift g) y) = (residue _ y) ^ Primes.norm v.v :=
  integral_power d.i ((d.C.onto v.above).symm g) _ ((d.C.frobenius_back v.above g).mpr hg) y

theorem power_on_roots (hg : IsFrobenius v.w v.v g.val)
    {x : maximalUnramified p} (hx : torsionLift x) :
    d.lift g x.val = x.val ^ Primes.norm v.v := by
  obtain ⟨a,ha,n,hn,hc,he⟩ := hx
  have hi : (onIntegral (d.lift g) a)^n = 1 := by rw [← map_pow,he,map_one]
  have hj : (a^Primes.norm v.v)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,he,one_pow]
  have hm := uniqueRoot hn hc hi hj (by rw [map_pow,residue_power d hg])
  rw [← ha]
  exact congrArg Subtype.val hm

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.TheLogarithmOfTheCardinalityOfTheBaseResidueField
section



/-! # The integer in the power of crystalline Frobenius -/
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
namespace OverUnramified

open Filter Topology

theorem norm_from_log (v : Place K) (h : Primes.below v = p) :
    p ^ Nat.log p (Primes.norm v) = Primes.norm v := by
  haveI := res_max v
  letI := Ideal.Quotient.field v.val
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  haveI : CharP (residueAt v) p := h ▸ (ringChar.charP (residueAt v))
  obtain ⟨n,_,he⟩ := FiniteField.card (residueAt v) p
  change p ^ Nat.log p (Nat.card (residueAt v)) = Nat.card (residueAt v)
  rw [Nat.card_eq_fintype_card,he,Nat.log_pow (Fact.out : p.Prime).one_lt]

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.GaloisTransportOfTheProjectedRationalComparison
section


/-! # Computing a projected semilinear operator on elementary tensors -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}

variable [Fintype ι] [DecidableEq ι] (r : G →* Matrix ι ι E)

theorem project_operator (g : G) (σ : R →ₐ[k] R) (T : C →+* C)
    (hi : ∀ x, T (i x) = i x) (hj : ∀ x, T (j x) = j (σ x))
    (M : Matrix (Fin n) (Fin n) C) (hm : ∀ a b, i (r g (d a) (d b)) = M a b)
    (x : R ⊗[k] (ι → E)) :
    project d i j (operate σ (matrixOp k r g) x) =
      M *ᵥ (T ∘ project d i j x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero,Pi.comp_zero]
    exact (Matrix.mulVec_zero M).symm
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add]
    have e : T ∘ (project d i j x + project d i j y) =
        T ∘ project d i j x + T ∘ project d i j y :=
      funext fun _ ↦ map_add T _ _
    rw [e,Matrix.mulVec_add]
  | tmul a v =>
    rw [operate_tmul,project_pure,project_pure]
    have e : T ∘ (j a • fun t ↦ i (v (d t))) = j (σ a) • (fun t ↦ i (v (d t))) := by
      ext m
      simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,hi,hj]
    rw [e,Matrix.mulVec_smul]
    congr 1
    ext m
    change i (∑ l, r g (d m) l * v l) = ∑ l, M m l * i (v (d l))
    rw [← Equiv.sum_comp d (fun l ↦ r g (d m) l * v l),map_sum]
    simp only [map_mul,hm]

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheRationalOperatorEquationOnTheProjectedPeriodColumns
section



/-! # An operator equation on the rational comparison gives the vector equation -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}


variable [Algebra K F] [Algebra F D] [Algebra K D] [Algebra R D]
    [IsScalarTower K R D] [IsScalarTower K F D]
    (Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))
    (Y : V →ₗ[K] (Fin n → F))

variable [Algebra E F]
    (p : C →+* D)
    (hc : ∀ x b, operate (AlgHom.id k R) (scalarOp k ι b) (value Z x) = value Z (a b x))
    (hy : ∀ b x, Y (a b x) = algebraMap E F b • Y x)

variable [DecidableEq ι] [Fintype ι]
    (hi : ∀ b, p (i b) = algebraMap F D (algebraMap E F b))
    (hj : ∀ r, p (j r) = algebraMap R D r)

open Filter Topology LocalComparison.PeriodEquation
variable [TopologicalSpace G]
    {T : G → C →+* C} {s : G →* Matrix (Fin n) (Fin n) F}
    [Algebra k F] [IsScalarTower k E F] (ι₀ : F →ₐ[k] C) {X : GL (Fin n) C}

variable (r : G →* Matrix ι ι E)
    (hr : ∀ g a b, algebraMap E F (r g (d a) (d b)) = s g a b)

omit [Algebra K F] [TopologicalSpace G] in
include hr in
theorem projected_equation {g : G} {B : C →+* C} {σ : R →ₐ[k] R} {l : V → V}
    (hb : ∀ y, B (ι₀ y) = ι₀ y)
    (ht : ∀ x, B (j x) = j (σ x))
    (he : ∀ x, operate σ (matrixOp k r g) (value Z x) = value Z (l x))
    (x : V) :
    ι₀.toRingHom.mapMatrix (s g) *ᵥ (B ∘ project d (ι₀.comp (IsScalarTower.toAlgHom k E F))
      j (value Z x)) =
      project d (ι₀.comp (IsScalarTower.toAlgHom k E F)) j (value Z (l x)) := by
  rw [← he]
  exact (project_operator d _ j r g σ B (fun _ ↦ hb _) ht _ (fun a b ↦
    congrArg ι₀ (hr g a b)) _).symm

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.SimultaneousComparisonFromTheRationalPeriodEquations
section


/-! # Only rational comparison identities for the operators are needed -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}


variable [Algebra K F] [Algebra F D] [Algebra K D] [Algebra R D]
    [IsScalarTower K R D] [IsScalarTower K F D]
    (Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))
    (Y : V →ₗ[K] (Fin n → F))

variable [Algebra E F]
    (p : C →+* D)
    (hc : ∀ x b, operate (AlgHom.id k R) (scalarOp k ι b) (value Z x) = value Z (a b x))
    (hy : ∀ b x, Y (a b x) = algebraMap E F b • Y x)

variable [DecidableEq ι] [Fintype ι]
    (hi : ∀ b, p (i b) = algebraMap F D (algebraMap E F b))
    (hj : ∀ r, p (j r) = algebraMap R D r)

open Filter Topology LocalComparison.PeriodEquation
variable [TopologicalSpace G]
    {T : G → C →+* C} {s : G →* Matrix (Fin n) (Fin n) F}
    [Algebra k F] [IsScalarTower k E F] (ι₀ : F →ₐ[k] C) {X : GL (Fin n) C}

variable (r : G →* Matrix ι ι E)
    (hr : ∀ g a b, algebraMap E F (r g (d a) (d b)) = s g a b)

include hc hy hr hj in
theorem one_from_equations [Nontrivial D] [IsAlgClosed F]
    (hp : p.comp ι₀.toRingHom = algebraMap F D)
    (hs : Submodule.span F (Set.range Y) = ⊤)
    (hx : ∀ᶠ g in 𝓝 (1 : G), comparison ι₀.toRingHom (T g) (s g) 1 X)
    (hT : ∀ g y, T g (ι₀ y) = ι₀ y)
    (hσ : ∀ᶠ g in 𝓝 (1 : G), ∃ σ : R →ₐ[k] R, (∀ x, T g (j x) = j (σ x)) ∧
      ∀ x, operate σ (matrixOp k r g) (value Z x) = value Z x) :
    ∃ W : GL (Fin n) F, ∀ (B : C →+* C) (g : G) (N A : Matrix (Fin n) (Fin n) F)
      (l : V → V) (σ : R →ₐ[k] R),
      (∀ z, (∀ᶠ g in 𝓝 (1 : G), T g z = z) → B z = z) →
      comparison ι₀.toRingHom B (s g) (ι₀.toRingHom.mapMatrix N) X →
      (∀ y, B (ι₀ y) = ι₀ y) → (∀ x, B (j x) = j (σ x)) →
      (∀ x, operate σ (matrixOp k r g) (value Z x) = value Z (l x)) →
      (∀ x, A *ᵥ Y x = Y (l x)) →
      A * W.val = W.val * N := by
  let i' := ι₀.comp (IsScalarTower.toAlgHom k E F)
  have hi' (b : E) : p (i' b) = algebraMap F D (algebraMap E F b) :=
    DFunLike.congr_fun hp _
  have hw : ∀ᶠ g in 𝓝 (1 : G), ∀ x,
      ι₀.toRingHom.mapMatrix (s g) *ᵥ (T g ∘ project d i' j (value Z x)) =
        project d i' j (value Z x) := by
    filter_upwards [hσ] with g hg
    obtain ⟨σ,ht,he⟩ := hg
    exact projected_equation d j Z ι₀ r hr (l:=id) (hT g) ht he
  obtain ⟨W,hW⟩ := one_basis d i' j Z Y p hc hy hi' hj hp hs hx hw
  refine ⟨W,fun B g N A l σ hb hN hB ht he hA ↦ hW B (s g) N A l hb hN ?_ hA⟩
  exact projected_equation d j Z ι₀ r hr hB ht he

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.CompositionOfTheOperatorsOnRationalTensors
section


/-! # Composition and identity for semilinear comparison operators -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}

theorem compose_op (σ τ : R →ₐ[k] R) (f : W →ₗ[k] W) (x : R ⊗[k] W) :
    operate (σ.comp τ) f x = operate σ f (operate τ LinearMap.id x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,map_add]
  | tmul a v => rw [operate_tmul,operate_tmul,operate_tmul];rfl

theorem id_op (x : R ⊗[k] W) : operate (AlgHom.id k R) LinearMap.id x = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul a v => rw [operate_tmul];rfl

theorem reverse {P Q : Matrix (Fin n) (Fin n) F} {U : GL (Fin n) F}
    (h : P * U.val = U.val * Q) : Q * (U⁻¹).val = (U⁻¹).val * P := by
  apply (Units.mul_right_inj U).mp
  rw [← mul_assoc,← h,mul_assoc,Units.mul_inv,mul_one,Units.mul_inv_cancel_left]

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.AgreementOfTheWeilOperatorsOnTheSpecifiedUnramifiedComponent
section



/-! # Comparison of the unramified component with the chosen period matrix -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.CoordinateComparison
open Matrix Module TensorProduct Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000

variable {k : Type v} [Field k]
    {K F R : Type u} [Field K] [Field F] [CommRing R]
    [Algebra k F] [Algebra k K] [Algebra k R] [Algebra K F] [IsScalarTower k K F]
    [Algebra K R[X]] [IsScalarTower k K R[X]]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

open Filter Topology LocalComparison.PeriodEquation ComparisonMaps
variable [Nontrivial R] [IsAlgClosed F]
    {G E V ι : Type u} [Group G] [TopologicalSpace G] [Field E] [Algebra k E]
    [Algebra E F] [IsScalarTower k E F] [AddCommGroup V] [Module K V]
    [DecidableEq ι] [Fintype ι] {n : ℕ} (d : Fin n ≃ ι)
    (Z : (R[X] ⊗[K] V) ≃ₗ[R[X]] (R[X] ⊗[k] (ι → E)))
    (Y : V →ₗ[K] (Fin n → F)) {a : E → V → V}
    {T : G → (F ⊗[k] R)[X] →+* (F ⊗[k] R)[X]}
    {s : G →* Matrix (Fin n) (Fin n) F}
    (r : G →* Matrix ι ι E)
    {P : GL (Fin n) ((F ⊗[k] R)[X])}

theorem agreement
    (hc : ∀ b x, operate (AlgHom.id k R[X]) (scalarOp k ι b) (value Z x) = value Z (a b x))
    (hy : ∀ b x, Y (a b x) = algebraMap E F b • Y x)
    (hs : Submodule.span F (Set.range Y) = ⊤)
    (hr : ∀ g a b, algebraMap E F (r g (d a) (d b)) = s g a b)
    (hx : ∀ᶠ g in 𝓝 (1 : G), comparison (extendCoefficient F k R).toRingHom (T g) (s g) 1 P)
    (hT : ∀ g, ∃ σ, Constants.Compatible F (T g) σ)
    (hσ : ∀ᶠ g in 𝓝 (1 : G), ∃ σ, Constants.Compatible F (T g) σ ∧
      ∀ x, operate σ (matrixOp k r g) (value Z x) = value Z x) :
    let i := (extendCoefficient F k R).toRingHom
    ∃ W : GL (Fin n) F,
    ∀ (B : (F ⊗[k] R)[X] →+* (F ⊗[k] R)[X]) (g : G)
      (N A : Matrix (Fin n) (Fin n) F) (l : V → V) (σ : R[X] →ₐ[k] R[X]),
      (∀ z, (∀ᶠ g in 𝓝 (1 : G), T g z = z) → B z = z) →
      comparison i B (s g) (i.mapMatrix N) P →
      Constants.Compatible F B σ →
      (∀ x, operate σ (matrixOp k r g) (value Z x) = value Z (l x)) →
      (∀ x, A *ᵥ Y x = Y (l x)) →
      A * W.val = W.val * N := by
  have ht (g : G) : ∀ y, T g (extendCoefficient F k R y) = extendCoefficient F k R y :=
    compatible_left (hT g).choose_spec
  have hw : ∀ᶠ g in 𝓝 (1 : G), ∃ σ : R[X] →ₐ[k] R[X],
      (∀ x, T g (extendRing F x) = extendRing F (σ x)) ∧
      ∀ x, operate σ (matrixOp k r g) (value Z x) = value Z x := by
    filter_upwards [hσ] with g hg
    obtain ⟨σ,hσ',he⟩ := hg
    exact ⟨σ,compatible_right hσ',he⟩
  obtain ⟨W,hW⟩ := one_from_equations d (extendRing F) Z Y (onComponent K F R)
    (fun x b ↦ hc b x) hy (onComponent_right K F R) (extendCoefficient F k R)
    r hr (RingHom.ext (onComponent_left K F R)) hs hx ht hw
  exact ⟨W,fun B g N A l σ hb hN hσ' ↦
    hW B g N A l σ hb hN (compatible_left hσ') (compatible_right hσ')⟩

end BUFM.Periods.Weil.RationalDescent.CoordinateComparison

end
end


-- Positive.ChangingTheWeilBasisInASemisimplificationIdentity
section



/-! # Passing to ordinary semisimplification after a change of basis -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]

variable {A B C D : Object G F} {n : ℕ}
    {r s : G →* Matrix (Fin n) (Fin n) F}

theorem Graded.pull (h : Graded B C) (e : Iso A B) : Graded A C := by
  cases h with
  | iso f => exact .iso (e.chain f)
  | step T S hs l r => exact .step (T.pull e) S hs l r

theorem Same.pull (h : Same B C) (e : Iso A B) : Same A C := by
  obtain ⟨X,Y,⟨hx,hs⟩,hy,h⟩ := h
  exact ⟨X,Y,⟨hx.pull e,hs⟩,hy,h⟩

def Iso.fromMatrix (W : GL (Fin n) F) (h : ∀ g, r g * W.val = W.val * s g) :
    Iso (ofMatrix r) (ofMatrix s) where
  e := (Matrix.GeneralLinearGroup.toLin (W⁻¹)).toLinearEquiv
  comm g x := by
    change (W⁻¹).val *ᵥ r g *ᵥ x = s g *ᵥ (W⁻¹).val *ᵥ x
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      Periods.Weil.RationalDescent.CoordinateComparison.reverse (h g)]

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.TheSemistableScalarIdentityFromCrystallineConstants
section



/-! # The scalar identity in the polynomial period ring from crystalline constants -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
open Polynomial

def derivation (k : Type v) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    R[X] →ₗ[k] R[X] := derivative.restrictScalars k

theorem derivation_at (x : R[X]) : derivation k R x = derivative x := rfl

def crystalline (φ : R[X] →ₐ[k] R[X]) (j : R[X] →ₐ[k] D) (Λ : ℤ → Set D) : Prop :=
  ∀ z : R, φ (Polynomial.C z) = Polynomial.C z ∧ j (Polynomial.C z) ∈ Λ 0 ↔
    ∃ c : k, algebraMap k R c = z

theorem of_crystalline [NoZeroSMulDivisors ℕ R] {φ : R[X] →ₐ[k] R[X]} {j : R[X] →ₐ[k] D}
    (h : crystalline φ j Λ) : constants (derivation k R) φ j Λ := by
  intro x
  constructor
  · rintro ⟨hx,hd,hf⟩
    obtain ⟨z,rfl⟩ : ∃ z : R, Polynomial.C z = x :=
      ⟨_,(eq_C_of_derivative_eq_zero hd).symm⟩
    obtain ⟨c,hc⟩ := (h z).mp ⟨hx,hf⟩
    exact ⟨c,by rw [Polynomial.algebraMap_apply,hc]⟩
  · rintro ⟨c,rfl⟩
    have hf := (h _).mpr ⟨c,rfl⟩
    rw [Polynomial.algebraMap_apply]
    exact ⟨hf.1,derivative_C,hf.2⟩

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
