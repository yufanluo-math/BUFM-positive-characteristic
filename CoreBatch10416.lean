import CoreBatch10404
import CoreBatch10408
import CoreBatch10401
import CoreBatch10409
import CoreBatch10386
import CoreBatch10405
import CoreBatch10391


-- Positive.DirectSumOfWeilBlocks
section


/-! # Coordinates in the direct sum of special Weil representations -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 380000

namespace LocalWD
open LocalSegments LocalComparison.Common
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w l : RootIdeal K} {n : ℕ} {a b : GK K} {z f : Frobenius K}

namespace Blocks
variable {T : Segments n}

abbrev Model (T : Segments n) :=
  (i : Fin T.count) → Fin (T.length i) → Coordinates (T.degree i)

def insertAt (e : Model T ≃ₗ[ℂ] Coordinates n) (i : Fin T.count) (j : Fin (T.length i)) :
    Coordinates (T.degree i) →ₗ[ℂ] Coordinates n :=
  e.toLinearMap.comp ((LinearMap.single ℂ
    (fun k ↦ Fin (T.length k) → Coordinates (T.degree k)) i).comp
      (LinearMap.single ℂ (fun _ ↦ Coordinates (T.degree i)) j))

theorem insert_injective (e : Model T ≃ₗ[ℂ] Coordinates n)
    (i : Fin T.count) (j : Fin (T.length i)) : Function.Injective (insertAt e i j) := by
  intro x y h
  have H := congrArg (fun a : Model T ↦ a i j) (e.injective h)
  simpa only [LinearMap.comp_apply,LinearMap.single_apply,Pi.single_eq_same] using H

theorem sum_insert (e : Model T ≃ₗ[ℂ] Coordinates n) (a : Model T) :
    ∑ i, ∑ j, insertAt e i j (a i j) = e a := by
  simp only [insertAt,LinearMap.comp_apply,← map_sum]
  simp only [LinearMap.single_apply, Finset.univ_sum_single,LinearEquiv.coe_coe]

theorem span (e : Model T ≃ₗ[ℂ] Coordinates n) (U : Submodule ℂ (Coordinates n))
    (h : ∀ i j x, insertAt e i j x ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,rfl⟩ := e.surjective x
  rw [← sum_insert]
  exact U.sum_mem fun i _ ↦ U.sum_mem fun j _ ↦ h _ _ _

end Blocks

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.SpecialRepresentationsAndPowers
section


/-! # Powers of the nilpotent operator on a direct sum of special representations -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 380000

namespace LocalWD
open LocalSegments LocalComparison.Common
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w l : RootIdeal K} {n : ℕ} {a b : GK K} {z f : Frobenius K}

namespace Blocks
variable {T : Segments n} {M : Operator n}

/-- On each string the monodromy operator shifts to the next copy
by the identity, and sends the last copy to zero. -/
structure Shift (T : Segments n) (M : Operator n) where
  e : Model T ≃ₗ[ℂ] Coordinates n
  step : ∀ i j x, M *ᵥ insertAt e i j x =
    if h : j.val + 1 < T.length i then insertAt e i ⟨j.val+1,h⟩ x else 0

namespace Shift
variable (d : Shift T M)

def start (i : Fin T.count) := insertAt d.e i ⟨0,T.length_pos i⟩

theorem powers (i : Fin T.count) (j : ℕ) (hj : j < T.length i) (x : Coordinates (T.degree i)) :
    (M ^ j) *ᵥ d.start i x = insertAt d.e i ⟨j,hj⟩ x := by
  induction j with
  | zero => rw [pow_zero,one_mulVec]; rfl
  | succ j ih =>
    rw [pow_succ',← mulVec_mulVec,ih (by omega),d.step,dif_pos hj]

theorem last_step (i : Fin T.count) (x : Coordinates (T.degree i)) :
    (M ^ T.length i) *ᵥ d.start i x = 0 := by
  have hp := T.length_pos i
  have he : T.length i - 1 + 1 = T.length i := by omega
  conv_lhs => lhs; rhs; rw [← he]
  rw [pow_succ',← mulVec_mulVec,d.powers i _ (by omega),d.step,dif_neg]
  exact Nat.not_lt.mpr he.ge

def chains : Chains T M where
  top := d.start
  last i := by
    intro x y h
    have hj : T.length i - 1 < T.length i := Nat.sub_lt (T.length_pos i) Nat.one_pos
    dsimp only at h
    rw [d.powers i _ hj,d.powers i _ hj] at h
    exact insert_injective d.e i ⟨_,hj⟩ h
  stop := d.last_step
  span U h := span d.e U (by
    intro i j x
    rw [← d.powers i j.val j.isLt]
    exact h i j.val j.isLt x)

end Shift
end Blocks

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.TheBaseEmbeddingLabelSurvivesConjugation
section



/-! # The base-field embedding and the coefficient field of the filtration -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

open FixedDescent
variable (g : F ≃ₐ[M.L] F) (i : S × M.J)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)

def indexed : Prop :=
  ∃ s : S → M.L →+* M.E, Function.Injective s ∧
    ∀ (i : S × M.J) (t : M.L), M.σ i (s i.1 t) = algebraMap M.L F t

omit [IsAlgClosed F] in
theorem first (h : M.indexed) : (M.before g i).1 = i.1 := by
  obtain ⟨s,hs,he⟩ := h
  apply hs
  ext t
  apply (M.σ i).injective
  change M.σ i (s (M.before g i).1 t) = M.σ i (s i.1 t)
  rw [← M.move g i,he,he,g.commutes]

theorem invariant (hd : M.indexed) (B : S → Submodule F (space F A))
    (h : ∀ s, DefinedOver.spans M.E (B s)) (x : F ⊗[M.L] (M.L ⊗[M.K] M.V))
    (hx : ∀ j, back (M.τ j) (M.decompose ha x j) ∈ B j.1) :
    back (M.τ i) (M.decompose ha
      (FixedDescent.conjugate (V:=M.L ⊗[M.K] M.V) g x) i) ∈ B i.1 := by
  have h0 := hx (M.before g i)
  rw [M.first g i hd] at h0
  obtain ⟨y,hy,he⟩ := DefinedOver.conjugate (h _) (M.change g i) _ h0
  exact (show back (M.τ i) (M.decompose ha
    (FixedDescent.conjugate (V:=M.L ⊗[M.K] M.V) g x) i) = y from
      Subtype.ext ((M.pullback_evaluation g i ha x).trans he.symm)) ▸ hy

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.GaloisStabilityOfTheCombinedFiltrationCondition
section



/-! # Stability of the filtration defined by the simultaneous component conditions -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

open FixedDescent
variable (g : F ≃ₐ[M.L] F) (i : S × M.J)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)

variable (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)

def together (j : ℤ) :=
  (conditions M.τ D₀ (j-k)).comap (M.decompose ha).toLinearMap

def filtration (j : ℤ) : Submodule M.L (M.L ⊗[M.K] M.V) :=
  FixedDescent.rational (V:=M.L ⊗[M.K] M.V) (M.together ha D₀ k j)

theorem stable (hd : M.indexed)
    (h : ∀ s j, DefinedOver.spans M.E (D₀ s j)) (j : ℤ)
    (x : F ⊗[M.L] (M.L ⊗[M.K] M.V)) (hx : x ∈ M.together ha D₀ k j) :
    FixedDescent.conjugate (V:=M.L ⊗[M.K] M.V) g x ∈ M.together ha D₀ k j :=
  fun i ↦ M.invariant g i ha hd (fun s ↦ D₀ s (j-k)) (fun s ↦ h s _) x hx

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheProjectedFiltrationDescendedFromAllItsConjugates
section



/-! # The descended filtration after scalar extension to the coefficient closure -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

open FixedDescent
variable (g : F ≃ₐ[M.L] F) (i : S × M.J)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)

theorem over_base [Algebra.IsAlgebraic ℚ_[p] F] : IsGalois M.L F := by
  letI : Algebra.IsAlgebraic M.K F := Algebra.IsAlgebraic.tower_top (K:=ℚ_[p]) M.K
  letI : Algebra.IsAlgebraic M.L F := Algebra.IsAlgebraic.tower_top (K:=M.K) M.L
  haveI : CharZero M.K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] M.K).injective
  haveI : CharZero M.L := charZero_of_injective_algebraMap (algebraMap M.K M.L).injective
  letI : IsAlgClosure M.L F := ⟨inferInstance,inferInstance⟩
  exact IsAlgClosure.isGalois M.L F

variable [Algebra.IsAlgebraic ℚ_[p] F]

theorem recovers (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)
    (hd : M.indexed) (h : ∀ s j, DefinedOver.spans M.E (D₀ s j)) :
    M.agrees ha D₀ k (M.filtration ha D₀ k) := by
  letI : FiniteDimensional M.K M.V := TensorImage.finite M.P
  letI : IsGalois M.L F := M.over_base
  let b := (Module.finBasis M.L (M.L ⊗[M.K] M.V)).reindex (Equiv.ulift.{u}).symm
  intro j x
  have eq := FixedDescent.descend_subspace (L:=M.L) (F:=F)
    (I:=ULift.{u} (Fin (finrank M.L (M.L ⊗[M.K] M.V)))) (V:=M.L ⊗[M.K] M.V)
    (M.together ha D₀ k j) b (fun g ↦ M.stable g ha D₀ k hd h j)
  rw [filtration,eq]
  rfl

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.RationalPeriodsForTheAutomaticallyDescendedFiltration
section



/-! # The rational comparison with the intrinsically defined steps -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)
def preserved (C : Submodule M.K M.V) := ∀ x ∈ C, M.operator hc k x ∈ C

def hodge (C : Submodule M.K M.V) : ℚ :=
  ∑ᶠ j : ℤ, (j:ℚ) *
    Coefficient.Source.AllSteps.size (L:=M.L) (V:=M.L ⊗[M.K] M.V) (C.baseChange M.L) (M.filtration ha D₀ k j) (M.filtration ha D₀ k (j+1))

def newton (C : Submodule M.K M.V) (h : M.preserved hc k C) : ℚ :=
  letI : FiniteDimensional M.K M.V := TensorImage.finite M.P
  letI : Module.Free M.K C := Module.Free.of_divisionRing M.K C
  let b := Module.finBasis M.K C
  (M.f:ℚ) * ν.val (algebraMap M.K F (Basis.det (M:=↥C) b (fun i ↦ ⟨M.operator hc k (b i).val,h _ (b i).property⟩)))

def admissible (C : Submodule M.K M.V) : Prop :=
  ∃ h : M.preserved hc k C, M.hodge ha D₀ k C = M.newton hc k C h ∧
    ∀ B ≤ C, ∀ hb : M.preserved hc k B, M.hodge ha D₀ k B ≤ M.newton hc k B hb

variable [Group G] {W' : Type u} [Fintype W']

structure Natural
    (Z : RationalPeriods ℚ_[p] G) [Algebra M.K Z.R]
    {V₀ : Type u} [AddCommGroup V₀] [Module M.E V₀] [Module ℚ_[p] V₀]
    [IsScalarTower ℚ_[p] M.E V₀] (s : G → V₀ →ₗ[M.E] V₀) where
  e : (Z.R ⊗[M.K] M.V) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] V₀)
  coefficients : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R)
    ((LinearMap.lsmul M.E V₀ a).restrictScalars ℚ_[p]) (value e x) =
      value e (((1 : M.K) ⊗ₜ[ℚ_[p]] (a : M.E)) • x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom ((s g).restrictScalars ℚ_[p]) (value e x) = value e x
  admissible : ∀ C, (M.admissible ha hc D₀ k) C → realized e C
  subrepresentation : ∀ U : Submodule ℚ_[p] V₀,
    (∀ g, ∀ y ∈ U, s g y ∈ U) → strictImage e (M.admissible ha hc D₀ k) U

def comparison (Z : RationalPeriods ℚ_[p] G) (U : IntermediateField ℚ_[p] F)
    (N : Matrix W' W' F) (R : G → Matrix W' W' F) (c : G → F) : Prop :=
  ∃ (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F) (j : U →ₐ[ℚ_[p]] M.E),
    (∀ x : U, algebraMap M.E F (j x) = (x : F)) ∧
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    ∃ T : G → space M.E N →ₗ[M.E] space M.E N,
      (∀ g x, view (T g x) = c g • (R g *ᵥ view x)) ∧
      Nonempty (M.Natural ha hc D₀ k Z T)


end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheComparisonOverTheActualFiniteCoefficientField
section


/-! # The rational period isomorphism over the coefficient field of the projector -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)

variable [Group G] {W' : Type u} [Fintype W']

def overCoefficients (Z : RationalPeriods ℚ_[p] G)
    (N : Matrix W' W' F) (r : G → Matrix W' W' F) (c : G → F) : Prop :=
  ∃ (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F),
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    ∃ T : G → space M.E N →ₗ[M.E] space M.E N,
      (∀ g x, view (T g x) = c g • (r g *ᵥ view x)) ∧
      Nonempty (M.Natural ha hc D₀ k Z T)

theorem restrictTo {Z : RationalPeriods ℚ_[p] G}
    {N : Matrix W' W' F} {r : G → Matrix W' W' F} {c : G → F}
    {B : IntermediateField ℚ_[p] F} (j : B →ₐ[ℚ_[p]] M.E)
    (hj : ∀ x : B, algebraMap M.E F (j x) = (x : F))
    (h : M.overCoefficients ha hc D₀ k Z N r c) :
    M.comparison ha hc D₀ k Z B N r c := by
  obtain ⟨ι₀,h⟩ := h
  exact ⟨ι₀,j,hj,h⟩

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.PeriodIsomorphismOnTheCanonicalTateTwistedAction
section



/-! # Using the actual restricted rational action in the period comparison -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)

variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

def onAction : Prop :=
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  Nonempty (M.Natural ha hc D₀ k Z (fun g ↦ RationalStalk.action V χ k hV M.E g))

theorem onAction.overCoefficients (c : G → F)
    (hχ : ∀ g, algebraMap ℚ_[p] F (χ g).val = c g)
    (h : M.onAction ha hc D₀ k Z ι₀ N V χ hV) :
    M.overCoefficients ha hc D₀ k Z N
      (fun g ↦ (algebraMap ℚ_[p] F).mapMatrix (V g)) (fun g ↦ (c g) ^ (-k)) := by
  refine ⟨ι₀,fun g ↦ RationalStalk.action V χ k hV M.E g,?_,h⟩
  intro g x
  rw [RationalStalk.formula,hχ]

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheSubobjectCriterionOnTheComparedCrystal
section



/-! # The subobject criterion in terms of rationality of the period image -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)

variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
structure Compared
    (Z : RationalPeriods ℚ_[p] G) [Algebra M.K Z.R]
    {V₀ : Type u} [AddCommGroup V₀] [Module M.E V₀] [Module ℚ_[p] V₀]
    [IsScalarTower ℚ_[p] M.E V₀] (s : G → V₀ →ₗ[M.E] V₀) where
  e : (Z.R ⊗[M.K] M.V) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] V₀)
  coefficients : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R)
    ((LinearMap.lsmul M.E V₀ a).restrictScalars ℚ_[p]) (value e x) =
      value e (((1 : M.K) ⊗ₜ[ℚ_[p]] (a : M.E)) • x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom ((s g).restrictScalars ℚ_[p]) (value e x) = value e x
  criterion : ∀ C, M.admissible ha hc D₀ k C ↔ ∃ U, BUFM.Periods.Weil.RationalDescent.Matched e C U

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheNaturalInclusionsForTheCanonicalStalkByDescent
section


/-! # Descent supplies naturality for the actual twisted summand -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)

variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

def onCompared : Prop :=
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  Nonempty (M.Compared ha hc D₀ k Z (fun g ↦ RationalStalk.action V χ k hV M.E g))


theorem onCompared.onAction (B : RationalDescent.Integral.embedding Z ι₀ M.L)
    (h : M.onCompared ha hc D₀ k Z ι₀ N V χ hV) :
    M.onAction ha hc D₀ k Z ι₀ N V χ hV := by
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  letI : FiniteDimensional M.K M.V := TensorImage.finite M.P
  obtain ⟨P⟩ := h
  have hw := RationalDescent.Integral.inclusions Z ι₀ B
    (fun g ↦ (RationalStalk.action V χ k hV M.E g).restrictScalars ℚ_[p])
    (M.admissible ha hc D₀ k) P.e P.galois P.criterion
  exact ⟨⟨P.e,P.coefficients,P.galois,hw.1,hw.2⟩⟩

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.CoordinatesOverWhichAProjectedSubspaceIsSpanned
section


/-! # A finite list of entries suffices to define a projected subspace -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace DefinedOver
variable (E : Type u) [Field E] [Algebra E F] (D : Submodule F (space F A))

variable {E}

def generators (D : Submodule F (space F A)) : Set (space F A) :=
  (Submodule.fg_def.mp (IsNoetherian.noetherian D)).choose

def entries (D : Submodule F (space F A)) :=
  ⋃ x ∈ generators D, Set.range x.val

omit [DecidableEq W] in
theorem finite : (entries D).Finite :=
  (Submodule.fg_def.mp (IsNoetherian.noetherian D)).choose_spec.1.biUnion
    (fun x _ ↦ Set.finite_range x.val)

omit [DecidableEq W] in
theorem enough (h : entries D ⊆ Set.range (algebraMap E F)) :
    spans E D := by
  have he : Submodule.span F (generators D) = D :=
    (Submodule.fg_def.mp (IsNoetherian.noetherian D)).choose_spec.2
  refine he.ge.trans (Submodule.span_mono ?_)
  intro x hx
  refine ⟨he.le (Submodule.subset_span hx),?_⟩
  intro i
  exact h (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,i,rfl⟩⟩)

end DefinedOver
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.OnlyFinitelyManyStepsInAnyDecreasingFiltration
section


/-! # The distinct steps of a decreasing filtration are separated by dimension -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace DefinedOver

variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]

theorem finite_range (f : ℤ → Submodule L V) (h : Antitone f) :
    (Set.range f).Finite := by
  let d : Set.range f → Fin (finrank L V + 1) :=
    fun v ↦ ⟨finrank L v.val,Nat.lt_succ_of_le v.val.finrank_le⟩
  refine Finite.of_injective d ?_
  rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ e
  have t : finrank L (f i) = finrank L (f j) := congrArg Fin.val e
  apply Subtype.ext
  rcases le_total i j with hij | hji
  · exact (Submodule.eq_of_le_of_finrank_eq (h hij) t.symm).symm
  · exact Submodule.eq_of_le_of_finrank_eq (h hji) t

variable [Fintype S] (D₀ : S → ℤ → Submodule F (space F A))
def data := ⋃ s : S, ⋃ Y ∈ Set.range (D₀ s), entries Y

omit [DecidableEq W] in
theorem finite_data (h : ∀ s, Antitone (D₀ s)) : (data D₀).Finite :=
  Set.finite_iUnion fun s ↦ (finite_range (D₀ s) (h s)).biUnion fun _ _ ↦ finite _

omit [DecidableEq W] [Fintype S] in
theorem part (s : S) (j : ℤ) : entries (D₀ s j) ⊆ data D₀ :=
  fun _ hx ↦ Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨D₀ s j,
    Set.mem_iUnion.mpr ⟨Set.mem_range_self j,hx⟩⟩⟩

end DefinedOver
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ACommonExtensionForAllTheProjectedFiltrationSteps
section



/-! # One finite Galois extension before prescribing the comparison on the lift -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace DefinedOver

variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]

variable [Fintype S] {D₀ : S → ℤ → Submodule F (space F A)}

omit [DecidableEq W] in
theorem larger [IsAlgClosure ℚ_[p] F] (B : IntermediateField ℚ_[p] F)
    [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B] (h : ∀ s, Antitone (D₀ s)) :
    ∃ C : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] C ∧
      IsGalois ℚ_[p] C ∧ B ≤ C ∧ data D₀ ⊆ C := by
  obtain ⟨Y,hy,hg,he⟩ := CommonFibre.Coefficients.finite_normal (K:=ℚ_[p]) (finite_data D₀ h)
  letI : FiniteDimensional ℚ_[p] Y := hy
  letI : IsGalois ℚ_[p] Y := hg
  exact ⟨B ⊔ Y,IntermediateField.finiteDimensional_sup _ _,IsGalois.mk,le_sup_left,
    fun _ hx ↦ (show Y ≤ B ⊔ Y from le_sup_right) (he hx)⟩

omit [DecidableEq W] [Fintype S] in
theorem spans_at [Algebra ℚ_[p] E] [Algebra E F]
    {C : IntermediateField ℚ_[p] F} (h : data D₀ ⊆ C)
    (j : C →ₐ[ℚ_[p]] E) (hj : ∀ x, algebraMap E F (j x) = (x:F))
    (s : S) (i : ℤ) : spans E (D₀ s i) := by
  apply enough
  intro x hx
  have he : x ∈ C := h (part D₀ s i hx)
  exact ⟨j ⟨x,he⟩,hj ⟨x,he⟩⟩

end DefinedOver
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheRationalComparisonDescendsTheEntireFiltration
section



/-! # Recovering the comparison after enlargement of the finite coefficient field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)

variable {D₀ k} [Group G] {W' : Type u} [Fintype W'] [Algebra.IsAlgebraic ℚ_[p] F]

theorem realize (hu : IsUnit ((algebraMap ℚ_[p] F).mapMatrix R))
    (Z : RationalPeriods ℚ_[p] G)
    (B C : IntermediateField ℚ_[p] F) (hBC : B ≤ C) (hs : DefinedOver.data D₀ ⊆ C)
    (hin : M.indexed) (N : Matrix W' W' F) (r : G → Matrix W' W' F) (c : G → F)
    (h : M.comparison ha hc D₀ k Z C N r c) :
    ∃ (fil : ℤ → Submodule M.L (M.L ⊗[M.K] M.V)) (hf : M.agrees ha D₀ k fil),
      (M.crystal ha hu hc fil hf).comparison Z B N r c := by
  obtain ⟨ι₀,j,hj,h⟩ := h
  let hf := M.recovers ha D₀ k hin (DefinedOver.spans_at hs j hj)
  refine ⟨_,hf,ι₀,j.comp (IntermediateField.inclusion hBC),fun x ↦ hj _,?_⟩
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  obtain ⟨T,hT,⟨P⟩⟩ := h
  letI : Algebra (M.crystal ha hu hc _ hf).K Z.R := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  exact ⟨T,hT,⟨⟨P.e,P.coefficients,P.galois,P.admissible,P.subrepresentation⟩⟩⟩

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.BothEndpointsSurviveScalarDescentOfTheProjectedFiltration
section


/-! # Boundedness and monotonicity of the descended filtration -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)

theorem bounded (hd : ∀ s, Antitone (D₀ s))
    (hb : ∃ a b : ℤ, ∀ s, D₀ s a = ⊤ ∧ D₀ s b = ⊥) :
    Antitone (M.filtration ha D₀ k) ∧
    (∃ a, M.filtration ha D₀ k a = ⊤) ∧ (∃ b, M.filtration ha D₀ k b = ⊥) := by
  obtain ⟨a,b,hb⟩ := hb
  refine ⟨?_,⟨a+k,?_⟩,⟨b+k,?_⟩⟩
  · intro i j hij x hx z
    exact hd _ (sub_le_sub_right hij k) (hx z)
  · apply eq_top_iff.mpr
    intro x _ z
    rw [add_sub_cancel_right,(hb z.1).1]
    exact Submodule.mem_top
  · apply eq_bot_iff.mpr
    intro x hx
    have he : M.decompose ha ((1:F) ⊗ₜ[M.L] x) = 0 := by
      funext z
      have hy := hx z
      rw [add_sub_cancel_right,(hb z.1).2,Submodule.mem_bot] at hy
      apply Subtype.ext
      funext i
      apply (M.τ z).symm.injective
      exact (congrFun (congrArg Subtype.val hy) i).trans (map_zero (M.τ z).symm).symm
    rw [← map_zero (M.decompose ha),(M.decompose ha).injective.eq_iff] at he
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff M.L _ (A:=F) x).mp he

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end
