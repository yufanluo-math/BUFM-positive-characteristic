import CoreBatch10399
import CoreBatch10416
import CoreBatch10406
import CoreBatch10358
import CoreBatch10367
import CoreBatch10419


-- Positive.TheGeometricComparisonOnTheProjectedSpaceBeforeAnySubobjectTest
section




/-! # The crystalline and de Rham comparison before any subobject test -/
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

open BUFM.Periods.Weil.RationalDescent.Trivialization

def valuation (x : M.K) : ℚ := (M.f:ℚ) * ν.val (algebraMap M.K F x)

theorem numerical_iff (C : Submodule M.K M.V) :
    letI : FiniteDimensional M.K M.V := TensorImage.finite M.P
    M.admissible ha hc D₀ k C ↔
      numerical M.valuation (M.operator hc k) (M.filtration ha D₀ k) C := by
  letI : FiniteDimensional M.K M.V := TensorImage.finite M.P
  rfl


variable [Group G] {W' : Type u} [Fintype W'] [DecidableEq W']
structure Geometric
    (Z : RationalPeriods ℚ_[p] G) [Algebra M.K Z.R]
    {t : G → Z.R ≃ₐ[M.K] Z.R}
    (P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation)
    {V₀ : Type u} [AddCommGroup V₀] [Module M.E V₀] [Module ℚ_[p] V₀]
    [IsScalarTower ℚ_[p] M.E V₀] (s : G → V₀ →ₗ[M.E] V₀) where
  e : (Z.R ⊗[M.K] M.V) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] V₀)
  coefficients : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R)
    ((LinearMap.lsmul M.E V₀ a).restrictScalars ℚ_[p]) (value e x) =
      value e (((1 : M.K) ⊗ₜ[ℚ_[p]] (a : M.E)) • x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom ((s g).restrictScalars ℚ_[p]) (value e x) = value e x
  filtered : P.geometric (M.operator hc k) (M.filtration ha D₀ k) e

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheCrystallineSubobjectTestOnTheActualSemilinearTensorImage
section


/-! # Applying the filtered trivialization criterion on the projected tensor space -/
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

variable [Group G] {Z : RationalPeriods ℚ_[p] G} [Algebra M.K Z.R]
    {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}
    {V₀ : Type u} [AddCommGroup V₀] [Module M.E V₀] [Module ℚ_[p] V₀]
    [IsScalarTower ℚ_[p] M.E V₀] [FiniteDimensional ℚ_[p] V₀] {s : G → V₀ →ₗ[M.E] V₀}

def Geometric.compared (hu : IsUnit ((algebraMap ℚ_[p] F).mapMatrix R))
    (hd : ∀ y, Antitone (D₀ y)) (hb : ∃ a b : ℤ, ∀ y, D₀ y a = ⊤ ∧ D₀ y b = ⊥)
    (B : M.Geometric ha hc D₀ k Z P s) : M.Compared ha hc D₀ k Z s := by
  letI : FiniteDimensional M.K M.V := TensorImage.finite M.P
  obtain ⟨hm,hl,hh⟩ := M.bounded ha D₀ k hd hb
  have hn (z : M.K) (x : M.V) : (z ⊗ₜ[ℚ_[p]] (1 : M.E)) • x = z • x :=
    IsScalarTower.algebraMap_smul (M.K ⊗[ℚ_[p]] M.E) z x
  refine ⟨B.e,B.coefficients,B.galois,fun C ↦ (M.numerical_iff ha hc D₀ k C).trans ?_⟩
  exact P.matched (M.operator hc k) (M.filtration ha D₀ k)
    (faithful M.φ₀ (descend R M.P M.lift hc) k (unit R hu))
    (additive M.φ₀ (descend R M.P M.lift hc) k)
    (fun a x ↦ by
      rw [← hn a x,← hn (M.φ₀ a) (M.operator hc k x)]
      exact TensorImage.semi M.φ₀ (descend R M.P M.lift hc) k a 1 x)
    hm hl hh B.filtered C

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.OnlyTheTwoPeriodComparisonsOnTheTwistedSummand
section



/-! # Comparisons on the full projected summand suffice for its rational subobjects -/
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


def constants :=
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  Trivialization.Arithmetic M.L (RationalDescent.Integral.overFixed Z ι₀) M.φ₀ M.valuation

def measured (P : M.constants Z ι₀) : Prop :=
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  Nonempty (M.Geometric ha hc D₀ k Z P (fun g ↦ RationalStalk.action V χ k hV M.E g))

theorem measured.onCompared (hu : IsUnit ((algebraMap ℚ_[p] F).mapMatrix R))
    (hd : ∀ y, Antitone (D₀ y)) (hb : ∃ a b : ℤ, ∀ y, D₀ y a = ⊤ ∧ D₀ y b = ⊥)
    (P : M.constants Z ι₀) (ht : M.measured ha hc D₀ k Z ι₀ N V χ hV P) :
    M.onCompared ha hc D₀ k Z ι₀ N V χ hV := by
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  letI : FiniteDimensional ℚ_[p] (space M.E N) := Module.Finite.trans M.E _
  obtain ⟨B⟩ := ht
  exact ⟨Geometric.compared M ha hc D₀ k hu hd hb B⟩

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheTwistedProjectedFrobeniusAndItsDescendedFiltration
section



/-! # Twisting the projected crystal and its descended filtration -/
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

theorem translated (j : ℤ) :
    M.filtration ha D₀ k j = M.filtration ha D₀ 0 (j-k) := by
  unfold filtration together
  rw [sub_zero]

omit [IsAlgClosed F] in
theorem scaledOperator (x : M.V) :
    M.operator hc k x = algebraMap ℚ_[p] M.K ((p:ℚ_[p]) ^ k) • M.operator hc 0 x := by
  apply Subtype.ext
  change advance M.φ₀ R k x.val =
    algebraMap ℚ_[p] M.K ((p:ℚ_[p]) ^ k) • advance M.φ₀ R 0 x.val
  unfold advance
  rw [zpow_zero,map_one,one_smul,IsScalarTower.algebraMap_apply ℚ_[p] M.K
    (M.K ⊗[ℚ_[p]] M.E),algebraMap_smul]

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheTwistFactorInTheUnderlyingRationalStalk
section


/-! # The inverse cyclotomic power on the rational stalk -/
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

omit [IsAlgClosed F] in
theorem scaledStalk (g : G) (x : space M.E N) :
    RationalStalk.action V χ k hV M.E g x =
      ((χ g ^ k)⁻¹).val • RationalStalk.action V χ 0 hV M.E g x := by
  apply Subtype.ext
  change RationalStalk.twist V χ k M.E g *ᵥ x.val =
    ((χ g ^ k)⁻¹).val • (RationalStalk.twist V χ 0 M.E g *ᵥ x.val)
  change (algebraMap ℚ_[p] M.E (χ g).val ^ (-k) • (algebraMap ℚ_[p] M.E).mapMatrix (V g)) *ᵥ x.val =
    ((χ g ^ k)⁻¹).val • ((algebraMap ℚ_[p] M.E (χ g).val ^ (-(0:ℤ)) •
      (algebraMap ℚ_[p] M.E).mapMatrix (V g)) *ᵥ x.val)
  rw [neg_zero,zpow_zero,one_smul,Matrix.smul_mulVec_assoc,← _root_.zpow_neg (χ g),
    Units.val_zpow_eq_zpow_val,← map_zpow₀,algebraMap_smul]

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheRescaledColumnIsFixedForTheTwistedGaloisAction
section



/-! # Fixed columns for the twisted representation -/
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

omit [IsAlgClosed F] in
theorem action_on_column {D : Type u} [Field D] {φ : Z.R →ₐ[ℚ_[p]] Z.R}
    {b : Z.R →+* D} {Λ : ℤ → Set D}
    (H : Tate Z χ φ b Λ) (g : G)
    (x : Z.R ⊗[ℚ_[p]] (space M.E N))
    (hx : operate (Z.σ g).toAlgHom ((RationalStalk.action V χ 0 hV M.E g).restrictScalars ℚ_[p]) x = x) :
    operate (Z.σ g).toAlgHom ((RationalStalk.action V χ k hV M.E g).restrictScalars ℚ_[p])
      ((H.z ^ k).val • x) = (H.z ^ k).val • x := by
  refine Twisting.invariant _ _ _ (χ g ^ k) _ ?_ ?_ _ hx
  · exact M.scaledStalk k N V χ hV g
  · rw [Units.val_zpow_eq_zpow_val]
    exact mapped_powers (Z.σ g) H.z (χ g) (H.galois g) k

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheTwoComparisonMapsForEveryTateTwistFromTwistZero
section


/-! # Comparison on every integral twist using only the untwisted summand -/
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

def onePeriod (P : M.constants Z ι₀) :=
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  Tate Z χ P.φ P.B.j.toRingHom P.Λ

theorem all_twists (P : M.constants Z ι₀) (H : M.onePeriod Z ι₀ χ P)
    (h : M.measured ha hc D₀ 0 Z ι₀ N V χ hV P) :
    M.measured ha hc D₀ k Z ι₀ N V χ hV P := by
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  change Tate Z χ P.φ P.B.j.toRingHom P.Λ at H
  obtain ⟨B⟩ := h
  let z := H.z ^ k
  refine ⟨⟨adjust B.e z,?_,?_,?_⟩⟩
  · intro a x
    rw [column,column,operate_semi,B.coefficients]
    rfl
  · intro g x
    rw [column]
    exact M.action_on_column k Z N V χ hV H g _ (B.galois g x)
  · have hs : M.filtration ha D₀ k = fun j ↦ M.filtration ha D₀ 0 (j-k) :=
      funext (M.translated ha D₀ k)
    rw [hs]
    refine rescale B.filtered k z _ (M.scaledOperator hc k) ?_ (H.shifted k)
    exact (H.power k).trans (congrArg (fun x ↦ x * z.val)
      ((Z.j.comp ι₀.toAlgHom).commutes ((p:ℚ_[p]) ^ k)).symm)

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.AWeightEquationNearTheIdentityOfADecompositionGroup
section



/-! # A nonzero period equation near the identity determines the Tate weight -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

namespace Position
variable {v : PointAt K p} (d : Position v)


open Filter Topology
variable {B : Cp.{0} p}

omit [NumberField K] [Fact p.Prime] in
theorem test_near_one {P : decomp v.w → Prop} (h : ∀ᶠ t in 𝓝 (1 : decomp v.w), P t) :
    ∃ U : OpenSubgroup (inertia v.w), ∀ t ∈ U, P (AtCoefficient.incl v.w t) := by
  obtain ⟨S,hS,ho,h₁⟩ := mem_nhds_iff.mp h
  obtain ⟨T,hT,he⟩ := isOpen_induced_iff.mp ho
  have ht : (1 : GK K) ∈ T := by
    change (1 : decomp v.w) ∈ Subtype.val ⁻¹' T
    rw [he]
    exact h₁
  obtain ⟨E,hE,hf⟩ :=
    (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) T).mp (hT.mem_nhds ht)
  let U : OpenSubgroup (GK K) := ⟨E.fixingSubgroup,E.fixingSubgroup_isOpen⟩
  refine ⟨OpenSubgroup.comap (inertia v.w).subtype continuous_subtype_val U,?_⟩
  intro t ht'
  apply hS
  rw [← he]
  exact hf ht'

theorem near_one (hv : Inertial.Vanishing B) (k : ℤ) {x : B.C} (hx : x ≠ 0)
    (h : ∀ᶠ t in 𝓝 (1 : decomp v.w),
      operation B (d.lift t) x = factor B (d.lift t) k * x) : k = 0 := by
  by_contra hn
  obtain ⟨U,hU⟩ := test_near_one h
  obtain ⟨T,hT,ht⟩ := d.finite_test U
  apply hx
  apply hv T hT k hn x
  intro s hs hi
  obtain ⟨g,hg,rfl⟩ := ht s hs hi
  exact hU g hg

end Position
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.GenerationFromTheResiduesInComplementaryDegrees
section


/-! # The filtration product in degree zero generates all tensor symbols -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D} (Q : Leading k l Λ B)
    [FiniteDimensional k W] {n : ℤ} {x : D ⊗[k] W}

variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (hd : ∀ a y, y ∈ periodStep l Λ f a ↔ step Λ a (d y))

include hd in
theorem Leading.of_filtered {T : Submodule B (B ⊗[k] W)}
    (hs : ∀ n y, y ∈ f n → symbol (Q.τ n) (d (push l y)) ∈ T)
    {z : D ⊗[K] V} (hz : z ∈ periodStep l Λ f 0) :
    symbol (Q.τ 0) (d z) ∈ T := by
  suffices ∀ a : K, symbol (Q.τ 0) (d (a • z)) ∈ T by
    simpa only [one_smul] using this 1
  unfold periodStep at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n,b,hb,u,hu,rfl⟩ := hy
    rw [zero_sub] at hb
    intro a
    have hm := Q.mul_mem _ (algebraMap K L a) b hb
    rw [l.commutes] at hm
    rw [← IsScalarTower.algebraMap_smul D a,smul_smul,map_smul,
      Q.product (symbol_step Q hd hu) hm]
    exact T.smul_mem _ (hs _ _ hu)
  | zero => intro a; simp
  | add x y _ _ hx hy =>
    intro a
    rw [smul_add,map_add,map_add]
    exact T.add_mem (hx a) (hy a)
  | smul b y _ hy =>
    intro a
    rw [smul_smul]
    exact hy _

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.DegreeZeroAndTheSpanningPropertyForAllPeriodSymbols
section


/-! # Degree zero in the de Rham comparison proves the spanning property -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D} (Q : Leading k l Λ B)
    [FiniteDimensional k W] {n : ℤ} {x : D ⊗[k] W}

variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (hd : ∀ a y, y ∈ periodStep l Λ f a ↔ step Λ a (d y))

include hd in
theorem Leading.full {T : Submodule B (B ⊗[k] W)}
    (hs : ∀ n y, y ∈ f n → symbol (Q.τ n) (d (push l y)) ∈ T) :
    T = ⊤ := by
  have hw (w : W) : (1:B) ⊗ₜ[k] w ∈ T := by
    let z := (1:D) ⊗ₜ[k] w
    have ht : step Λ 0 z := by
      intro b
      dsimp only [z]
      rw [component_tmul,mul_one]
      exact Q.base _
    have hz : d.symm z ∈ periodStep l Λ f 0 :=
      (hd 0 _).mpr (by rw [LinearEquiv.apply_symm_apply]; exact ht)
    have ha := Q.of_filtered hd hs hz
    rw [LinearEquiv.apply_symm_apply,symbol_tmul,Q.unit] at ha
    exact ha
  apply top_unique
  intro x h
  clear h
  induction x using TensorProduct.induction_on with
  | zero => exact T.zero_mem
  | tmul a w =>
    have hh := T.smul_mem a (hw w)
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at hh
    exact hh
  | add x y hx hy => exact T.add_mem hx hy

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.PositiveFiltrationTermsHaveZeroResidue
section


/-! # The filtration defined by the period parameter is decreasing -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D}

namespace Parameter
variable (Q : Parameter k l Λ B)

include Q in
theorem smaller {a b : ℤ} (h : a ≤ b) {x : D} (hx : x ∈ Λ b) : x ∈ Λ a := by
  rw [Q.filtration] at hx ⊢
  have hp : Q.t ^ (b-a) ∈ Q.O := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr h),zpow_natCast]
    exact Q.O.pow_mem Q.positive _
  have ht := Q.O.mul_mem hp hx
  rw [← mul_assoc,← zpow_add₀ Q.nz,show b - a + -b = -a by omega] at ht
  exact ht

theorem high {n : ℤ} (hn : 0 < n) {x : D} (hx : x ∈ Λ n) :
    Q.residue x = 0 := by
  rw [← Q.coefficient_zero]
  exact Q.vanish 0 x (Q.smaller (by omega) hx)

theorem reduce (a : L) : Q.residue (l a) = algebraMap L B a := by
  obtain ⟨v,hv,h⟩ := Q.field a
  rw [← hv,Q.inside,h]

end Parameter
end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheResidueOfALinearFormAnnihilatingAFilteredSubspace
section



/-! # A linear form vanishing on the given subspace has zero residue on the period step -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D}

namespace Parameter
variable (Q : Parameter k l Λ B)

variable {f : ℤ → Submodule L (L ⊗[K] V)} {n : ℤ} (hf : Antitone f)
    {p : (L ⊗[K] V) →ₗ[L] L} (hp : ∀ z ∈ f n, p z = 0)

include hf hp in
theorem generator {m : ℤ} {b : D} (hb : b ∈ Λ (n-m)) {y : L ⊗[K] V} (hy : y ∈ f m)
    (a : K) : Q.residue (extend l p (a • (b • push l y))) = 0 := by
  rw [← IsScalarTower.algebraMap_smul D a,smul_smul,map_smul,extend_apply,smul_eq_mul]
  by_cases h : n ≤ m
  · rw [hp y (hf h hy),map_zero,mul_zero,map_zero]
  · have ht := Q.leading.mul_mem _ (algebraMap K L a) b hb
    rw [l.commutes] at ht
    rw [mul_comm]
    exact Q.high (n:=n-m) (by omega) (Q.leading.mul_mem _ _ _ ht)

include hf hp in
theorem on_step {x : D ⊗[K] V} (hx : x ∈ periodStep l Λ f n) :
    Q.residue (extend l p x) = 0 := by
  suffices ∀ a : K, Q.residue (extend l p (a • x)) = 0 by
    simpa only [one_smul] using this 1
  unfold periodStep at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m,b,hb,y,hy,rfl⟩ := hz
    exact Q.generator hf hp hb hy
  | zero => intro a; simp
  | add x y _ _ hx hy =>
    intro a
    rw [smul_add,map_add,map_add,hx,hy,add_zero]
  | smul b x _ hx =>
    intro a
    rw [smul_smul]
    exact hx _

end Parameter
end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.DescentOfMembershipInEachFilteredSubspaceByResidue
section


/-! # Reflection of filtration membership at every integer index -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D}

namespace Parameter
variable (Q : Parameter k l Λ B)

variable {f : ℤ → Submodule L (L ⊗[K] V)} {n : ℤ} (hf : Antitone f)
    {p : (L ⊗[K] V) →ₗ[L] L} (hp : ∀ z ∈ f n, p z = 0)

include Q hf in
theorem reflect {x : L ⊗[K] V} (hx : push l x ∈ periodStep l Λ f n) : x ∈ f n := by
  apply detected
  intro b hb
  have h := Q.on_step hf hb hx
  rw [extend_apply,Q.reduce] at h
  exact (map_eq_zero_iff _ (algebraMap L B).injective).mp h

theorem step_map {x : D ⊗[k] W} (hx : step Λ n x) (b : W →ₗ[k] W) :
    step Λ n (b.baseChange D x) := by
  intro a
  rw [component_map]
  exact hx _

end Parameter
end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.PreservationOfRationalSubspacesByEveryPeriodSymbol
section


/-! # Every period specialization preserves the corresponding rational subspace -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

theorem symbol_of_match (τ : D →ₗ[k] B)
    (he : ∀ z, d (push i z) = push j (e z)) (h : Matched e C U)
    {x : L ⊗[K] V} (hx : x ∈ C.baseChange L) :
    symbol τ (d (push l x)) ∈ U.baseChange B := by
  apply symbol_mem
  have hm := base_extension h he
  rw [← show (C.baseChange D).map d.toLinearMap = U.baseChange D from hm]
  exact ⟨_,push_mem l hx,rfl⟩

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.LinearityOfThePeriodSymbolsInTheCoefficientAction
section


/-! # The coefficient action on symbols is induced by its action on periods -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

theorem linear_on_periods (A : V →ₗ[K] V) (b : W →ₗ[k] W)
    (he : ∀ z, d (push i z) = push j (e z))
    (hb : ∀ x, operate (AlgHom.id k R) b (value e x) = value e (A x))
    (x : D ⊗[K] V) :
    d (A.baseChange D x) = b.baseChange D (d x) := by
  have hb' (v : V) : b.baseChange R (value e v) = value e (A v) := hb v
  have ht (v : V) : d ((1:D) ⊗ₜ[K] A v) = b.baseChange D (d ((1:D) ⊗ₜ[K] v)) := by
    rw [← push_one i,← push_one i,he,he,← push_base]
    exact congrArg (push j) (hb' v).symm
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    have h := congrArg (fun z : D ⊗[k] W ↦ a • z) (ht v)
    simp only [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one] at h
    rw [LinearMap.baseChange_tmul]
    exact h
  | add x y h₁ h₂ => simp only [map_add,h₁,h₂]

theorem symbol_linear (τ : D →ₗ[k] B) (A : V →ₗ[K] V) (b : W →ₗ[k] W)
    (he : ∀ z, d (push i z) = push j (e z))
    (hb : ∀ x, operate (AlgHom.id k R) b (value e x) = value e (A x))
    (x : L ⊗[K] V) :
    symbol τ (d (push l (A.baseChange L x))) = b.baseChange B (symbol τ (d (push l x))) := by
  rw [push_base,linear_on_periods A b he hb,symbol_map]

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheCoefficientActionPreservesEveryRationalFiltrationStep
section



/-! # Stability of the original filtration under every comparison endomorphism -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D}

namespace Parameter
variable (Q : Parameter k l Λ B)

variable {f : ℤ → Submodule L (L ⊗[K] V)} {n : ℤ} (hf : Antitone f)
    {p : (L ⊗[K] V) →ₗ[L] L} (hp : ∀ z ∈ f n, p z = 0)

include Q hf in
theorem preserved (A : V →ₗ[K] V) (b : W →ₗ[k] W)
    (hd : ∀ a y, y ∈ periodStep l Λ f a ↔ step Λ a (d y))
    (he : ∀ z, d (push i z) = push j (e z))
    (hb : ∀ x, operate (AlgHom.id k R) b (value e x) = value e (A x))
    {y : L ⊗[K] V} (hy : y ∈ f n) : A.baseChange L y ∈ f n := by
  apply Q.reflect hf
  apply (hd n _).mpr
  rw [push_base,linear_on_periods A b he hb]
  exact step_map (symbol_step Q.leading hd hy) _

end Parameter
end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
