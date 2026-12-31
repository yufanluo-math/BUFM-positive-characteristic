import CoreBatch10426
import CoreBatch10424
import CoreBatch10321


-- Positive.TheFullFilteredCoordinatesBeforeAnyIdempotentCut
section



/-! # The full crystal and the full rational stalk before applying a projector -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

abbrev ambient := W → M.K ⊗[ℚ_[p]] M.E

abbrev crystallinePart : Submodule M.K M.ambient :=
  M.V.restrictScalars M.K

abbrev etalePart : Submodule ℚ_[p] (W' → M.E) :=
  (space M.E N).restrictScalars ℚ_[p]

def coor (x : M.L ⊗[M.K] M.ambient) (i : S × M.J) : W → F :=
  let y := TensorProduct.AlgebraTensorModule.cancelBaseChange M.K M.L F F M.ambient (1 ⊗ₜ[M.L] x)
  (M.τ i).symm ∘ (entire M.σ y i)

def inducedFlag (A : Matrix W W F) (D : S → ℤ → Submodule F (W → F))
    (s : S) (j : ℤ) : Submodule F (space F A) :=
  (D s j).comap (space F A).subtype

def givesFlags (f : ℤ → Submodule M.L (M.L ⊗[M.K] M.ambient)) : Prop :=
  ∀ j x, x ∈ f j ↔ ∀ i : S × M.J, M.coor x i ∈ D i.1 j

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheEmbeddingCoordinatesAreUnchangedByPassingToTheImage
section


/-! # Scalar extension of the inclusion at each embedding -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

omit [IsAlgClosed F] in
theorem regroup (x : M.L ⊗[M.K] M.V) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange M.K M.L F F M.ambient
        (1 ⊗ₜ[M.L] ((forget p M.K (P:=M.P)).baseChange M.L x)) =
      (forget p M.K (P:=M.P)).baseChange F
        (TensorProduct.AlgebraTensorModule.cancelBaseChange M.K M.L F F M.V (1 ⊗ₜ[M.L] x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,TensorProduct.tmul_zero]
  | add x y hx hy =>
    rw [map_add,TensorProduct.tmul_add,map_add,hx,hy,TensorProduct.tmul_add,map_add,map_add]
  | tmul a y =>
    rw [LinearMap.baseChange_tmul,TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,LinearMap.baseChange_tmul]

theorem coordinate (x : M.L ⊗[M.K] M.V) (i : S × M.J) :
    M.coor ((forget p M.K (P:=M.P)).baseChange M.L x) i =
      (back (M.τ i) (M.decompose ha (1 ⊗ₜ[M.L] x) i)).val := by
  unfold coor
  rw [M.regroup]
  rfl

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheMatrixProjectorCutsOutTheRequiredRationalCrystal
section


/-! # The range of the crystalline projector -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

def crystalProjector : M.ambient →ₗ[M.K] M.ambient :=
  (((TensorImage.right (E:=M.E) p M.K).toRingHom.mapMatrix M.P).mulVecLin.restrictScalars M.K)

include ha in
omit [IsAlgClosed F] in
theorem crystalRange : LinearMap.range M.crystalProjector = M.crystallinePart := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_range]
  change (∃ y, (TensorImage.right (E:=M.E) p M.K).toRingHom.mapMatrix M.P *ᵥ y = x) ↔ x ∈ cut p M.K M.P
  rw [TensorImage.mem]
  constructor
  · rintro ⟨y,rfl⟩
    rw [mulVec_mulVec,← map_mul,(M.idempotent ha).eq]
  · intro h
    exact ⟨x,h⟩

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheFlagOnTheProjectedCrystalIsTheInducedFlag
section


/-! # The descended filtration is precisely the filtration induced from the full crystal -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

theorem flag_eq {f : ℤ → Submodule M.L (M.L ⊗[M.K] M.ambient)}
    (h : M.givesFlags D f) :
    M.filtration ha (inducedFlag A D) 0 = Induced.steps M.crystallinePart f := by
  funext j
  apply Submodule.ext
  intro x
  change _ ↔ (forget p M.K (P:=M.P)).baseChange M.L x ∈ f j
  rw [h]
  unfold filtration together
  rw [sub_zero]
  change (∀ i : S × M.J,
      (back (M.τ i) (M.decompose ha (1 ⊗ₜ[M.L] x) i)).val ∈ D i.1 j) ↔ _
  exact forall_congr' (fun i ↦ by rw [M.coordinate ha x i])

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheImageOfTheEtaleProjectorAfterRestrictingScalars
section


/-! # The rational image on the étale side -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable (N₀ : Matrix W' W' M.E)

def etaleProjector := N₀.mulVecLin.restrictScalars ℚ_[p]

omit [IsAlgClosed F] in
theorem etaleRange (hN : IsIdempotentElem N)
    (h₀ : (algebraMap M.E F).mapMatrix N₀ = N) :
    LinearMap.range (M.etaleProjector N₀) = M.etalePart N := by
  have eq (x : W' → M.E) :
      algebraMap M.E F ∘ (N₀ *ᵥ x) = N *ᵥ (algebraMap M.E F ∘ x) := by
    rw [← h₀]
    exact view_mul _ _
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_range]
  change (∃ y, N₀ *ᵥ y = x) ↔ N *ᵥ (algebraMap M.E F ∘ x) = algebraMap M.E F ∘ x
  constructor
  · rintro ⟨y,rfl⟩
    rw [eq,mulVec_mulVec,hN.eq]
  · intro h
    exact ⟨x,funext fun i ↦ (algebraMap M.E F).injective (congrFun ((eq x).trans h) i)⟩

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheTwoPeriodComparisonsOnUnprojectedMiddleCohomology
section



/-! # The crystalline and de Rham comparisons on all of middle cohomology -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    (P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation)

structure FullComparison (R : Matrix W W ℚ_[p]) where
  f : ℤ → Submodule M.L (M.L ⊗[M.K] M.ambient)
  flags : M.givesFlags D f
  anti : Antitone f
  lo : ∃ j, f j = ⊤
  hi : ∃ j, f j = ⊥
  e : (Z.R ⊗[M.K] M.ambient) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] (W' → M.E))
  coeff : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R)
    ((LinearMap.lsmul M.E (W' → M.E) a).restrictScalars ℚ_[p]) (value e x) =
      value e (((1 : M.K) ⊗ₜ[ℚ_[p]] (a : M.E)) • x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom
    (((algebraMap ℚ_[p] M.E).mapMatrix (V g)).mulVecLin.restrictScalars ℚ_[p])
      (value e x) = value e x
  filtered : P.geometric (advance M.φ₀ R 0) f e

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.IdentifyingBothImagesByOneProjectorEquation
section


/-! # An equation on columns identifies the two tensor images -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}
    (B : M.FullComparison Z V D P R)

def matrixAction (T : Matrix W W M.E) : M.ambient →ₗ[M.K] M.ambient :=
  (((TensorImage.right (E:=M.E) p M.K).toRingHom.mapMatrix T).mulVecLin.restrictScalars M.K)

variable {M Z V D}

def FullComparison.respects (T : Matrix W W M.E) (N₀ : Matrix W' W' M.E) : Prop :=
  ∀ x, value B.e (M.matrixAction T x) =
    (M.etaleProjector N₀).baseChange Z.R (value B.e x)

theorem FullComparison.matches (N₀ : Matrix W' W' M.E) (hN : IsIdempotentElem N)
    (h₀ : (algebraMap M.E F).mapMatrix N₀ = N)
    (h : B.respects M.P N₀) (ha : IsIdempotentElem A) :
    BUFM.Periods.Weil.RationalDescent.Matched B.e M.crystallinePart (M.etalePart N) :=
  of_square M.crystalProjector (M.etaleProjector N₀) (M.crystalRange ha)
    (M.etaleRange N N₀ hN h₀) h

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheComparisonOnTheActualSummandByRestriction
section


/-! # All four comparison identities on a matched summand -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}
    (B : M.FullComparison Z V D P R)

variable {M Z V D N}

def FullComparison.project (H : BUFM.Periods.Weil.RationalDescent.Matched B.e M.crystallinePart (M.etalePart N)) :
    M.Geometric ha hc (inducedFlag A D) 0 Z P
      (fun g ↦ RationalStalk.action V χ 0 hV M.E g) where
  e := inside H
  coefficients a x := by
    apply inside_action H (AlgHom.id ℚ_[p] Z.R)
      ((LinearMap.lsmul M.E (W' → M.E) a).restrictScalars ℚ_[p])
    · exact fun _ ↦ rfl
    · exact B.coeff a x.val
  galois g x := by
    apply inside_action H (Z.σ g).toAlgHom
      (((algebraMap ℚ_[p] M.E).mapMatrix (V g)).mulVecLin.restrictScalars ℚ_[p])
    · intro y
      change RationalStalk.twist V χ 0 M.E g *ᵥ y.val = _
      have eq : RationalStalk.twist V χ 0 M.E g = (algebraMap ℚ_[p] M.E).mapMatrix (V g) := by
        change algebraMap ℚ_[p] M.E (χ g).val ^ (-(0:ℤ)) • (algebraMap ℚ_[p] M.E).mapMatrix (V g) = _
        rw [neg_zero,zpow_zero,one_smul]
      rw [eq]
      rfl
    · exact B.galois g x.val
  filtered := by
    rw [M.flag_eq ha D B.flags]
    exact Restriction.geometric H (M.operator hc 0) (fun x ↦ rfl)
      B.filtered B.anti B.lo B.hi

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheComparisonIdentityIsAdditiveInTheSymmetryOperators
section


/-! # Additivity in the two symmetry actions -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}
    (B : M.FullComparison Z V D P R)

variable {M Z V D N}

variable {T T' : Matrix W W M.E} {N₀ N' : Matrix W' W' M.E}

theorem FullComparison.add (h : B.respects T N₀) (h' : B.respects T' N') :
    B.respects (T+T') (N₀+N') := by
  have he : M.etaleProjector (N₀+N') = M.etaleProjector N₀ + M.etaleProjector N' :=
    LinearMap.ext fun x ↦ Matrix.add_mulVec _ _ x
  intro x
  have hc : M.matrixAction (T+T') x = M.matrixAction T x + M.matrixAction T' x := by
    let j := (TensorImage.right (E:=M.E) p M.K).toRingHom
    change j.mapMatrix (T+T') *ᵥ x = j.mapMatrix T *ᵥ x + j.mapMatrix T' *ᵥ x
    rw [map_add,Matrix.add_mulVec]
  rw [hc,he,LinearMap.baseChange_add,LinearMap.add_apply,← h,← h']
  unfold value
  rw [TensorProduct.tmul_add,map_add]

theorem FullComparison.zero : B.respects 0 0 := by
  have he : M.etaleProjector (0 : Matrix W' W' M.E) = 0 :=
    LinearMap.ext fun x ↦ Matrix.zero_mulVec x
  intro x
  have hc : M.matrixAction 0 x = 0 := by
    change ((TensorImage.right (E:=M.E) p M.K).toRingHom.mapMatrix (0 : Matrix W W M.E)) *ᵥ x = 0
    rw [map_zero,Matrix.zero_mulVec]
  rw [hc,he,LinearMap.baseChange_zero,LinearMap.zero_apply,value,TensorProduct.tmul_zero,map_zero]

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.FunctorialityWithRespectToACommonCoefficientScalar
section


/-! # Linearity of the comparison identity in the common coefficient field -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}
    (B : M.FullComparison Z V D P R)

variable {M Z V D N}

theorem FullComparison.scalar {T : Matrix W W M.E} {N₀ : Matrix W' W' M.E}
    (c : M.E) (h : B.respects T N₀) : B.respects (c • T) (c • N₀) := by
  let j := (TensorImage.right (E:=M.E) p M.K).toRingHom
  let L := (LinearMap.lsmul M.E (W' → M.E) c).restrictScalars ℚ_[p]
  have he : M.etaleProjector (c • N₀) = L.comp (M.etaleProjector N₀) :=
    LinearMap.ext fun x ↦ Matrix.smul_mulVec_assoc c N₀ x
  have hs : j.mapMatrix (c • T) = (j c) • j.mapMatrix T := by
    ext x y
    exact map_mul j c (T x y)
  intro x
  have hc : M.matrixAction (c • T) x = ((1:M.K) ⊗ₜ[ℚ_[p]] c) • M.matrixAction T x := by
    change j.mapMatrix (c • T) *ᵥ x = j c • (j.mapMatrix T *ᵥ x)
    rw [hs,Matrix.smul_mulVec_assoc]
  rw [hc,he,LinearMap.baseChange_comp,LinearMap.comp_apply,← h,← B.coeff]
  rfl

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.LiftingPairsOfSymmetriesOverTheChosenCoefficientField
section


/-! # Pairs of matrices defined over the coefficient field -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}
    (B : M.FullComparison Z V D P R)

variable {M Z V D N}

def FullComparison.correspond (A' : Matrix W W F) (N' : Matrix W' W' F) : Prop :=
  ∃ (X : Matrix W W M.E) (Y : Matrix W' W' M.E),
    (algebraMap M.E F).mapMatrix X = A' ∧ (algebraMap M.E F).mapMatrix Y = N' ∧ B.respects X Y

theorem FullComparison.add_pair {A₁ A₂ : Matrix W W F} {N₁ N₂ : Matrix W' W' F}
    (h : B.correspond A₁ N₁) (h' : B.correspond A₂ N₂) :
    B.correspond (A₁ + A₂) (N₁ + N₂) := by
  obtain ⟨X,Y,rfl,rfl,h⟩ := h
  obtain ⟨X',Y',rfl,rfl,h'⟩ := h'
  exact ⟨_,_,map_add _ X X',map_add _ Y Y',B.add h h'⟩

theorem FullComparison.scalar_pair {A₁ : Matrix W W F} {N₁ : Matrix W' W' F}
    (c : M.E) (h : B.correspond A₁ N₁) :
    B.correspond (algebraMap M.E F c • A₁) (algebraMap M.E F c • N₁) := by
  obtain ⟨X,Y,rfl,rfl,h⟩ := h
  refine ⟨_,_,?_,?_,B.scalar c h⟩
  · ext i j
    exact map_mul (algebraMap M.E F) c (X i j)
  · ext i j
    exact map_mul (algebraMap M.E F) c (Y i j)

theorem FullComparison.zero_pair : B.correspond 0 0 :=
  ⟨0,0,map_zero _,map_zero _,B.zero⟩

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheFullComparisonRespectsEveryCommonGroupAlgebraOperator
section



/-! # Extending functoriality from individual symmetries to the group algebra -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}
    (B : M.FullComparison Z V D P R)

variable {M Z V D N}

open BUFM.PositiveBG.AtCoefficient.CommonFibre

theorem FullComparison.group_algebra {H : Type u} [CommGroup H] [Fintype H]
    {s : H →* Matrix W W F} {u : H →* Matrix W' W' F}
    {c : F} {l : H → F} (hc : ∃ c₀ : M.E, algebraMap M.E F c₀ = c)
    (hl : ∀ z, ∃ d : M.E, algebraMap M.E F d = l z)
    (h : ∀ z, B.correspond (s z) (u z)) :
    B.correspond (combination s c l) (combination u c l) := by
  classical
  obtain ⟨c₀,rfl⟩ := hc
  apply B.scalar_pair c₀
  have he (Z : Finset H) : B.correspond (∑ z ∈ Z, l z • s z) (∑ z ∈ Z, l z • u z) := by
    induction Z using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact B.zero_pair
    | @insert z Z hz hi =>
      rw [Finset.sum_insert hz,Finset.sum_insert hz]
      refine B.add_pair ?_ hi
      obtain ⟨d,hd⟩ := hl z
      rw [← hd]
      exact B.scalar_pair d (h z)
  exact he _

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ObtainingTheFullSetOfIdentitiesOnEveryCommonIdempotent
section


/-! # The two period comparisons on a common idempotent -/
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

open Trivialization Twisting
variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
    (Z : RationalPeriods ℚ_[p] G) (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F)
    (N : Matrix W' W' F) (V : G →* Matrix W' W' ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hV : ∀ g, Commute ((algebraMap ℚ_[p] F).mapMatrix (V g)) N)

open Trivialization.Restriction
variable (D : S → ℤ → Submodule F (W → F))

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}
    (B : M.FullComparison Z V D P R)

variable {M Z V D N}

def FullComparison.atProjector (hN : IsIdempotentElem N) (h : B.correspond A N) :
    M.Geometric ha hc (inducedFlag A D) 0 Z P
      (fun g ↦ RationalStalk.action V χ 0 hV M.E g) := by
  let X := h.choose
  let Y := h.choose_spec.choose
  have hh : (algebraMap M.E F).mapMatrix X = A ∧
      (algebraMap M.E F).mapMatrix Y = N ∧ B.respects X Y := h.choose_spec.choose_spec
  have hx : X = M.P := by
    ext i j
    exact (algebraMap M.E F).injective (congrFun (congrFun (hh.1.trans M.lift.symm) i) j)
  have hm : B.respects M.P Y := hx ▸ hh.2.2
  exact B.project ha hc χ hV (B.matches N Y hN hh.2.1 hm ha)

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end
