import CoreBatch10445
import CoreBatch10431
import CoreBatch10435
import CoreBatch10443


-- Positive.RecoveringTheRationalFlagFromItsImageAtTheChosenPlace
section


/-! # The rational filtration and the flag at the chosen place -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {K L F W : Type u} [Field K] [Field L] [Algebra K L] [Field F] [Fintype W]

def vectors (K L W : Type u) [Field K] [Field L] [Algebra K L] [Fintype W] :
    (L ⊗[K] (W → K)) ≃ₗ[L] (W → L) :=
  (TensorProduct.piRight K L L (fun _ : W ↦ K)).trans
    (LinearEquiv.piCongrRight fun _ : W ↦ AlgebraTensorModule.rid K L L)

theorem vectors_tmul (t : L) (x : W → K) (w : W) :
    vectors K L W (t ⊗ₜ[K] x) w = algebraMap K L (x w) * t := by
  change AlgebraTensorModule.rid K L L (t ⊗ₜ[K] x w) = _
  rw [AlgebraTensorModule.rid_tmul,Algebra.smul_def]

def flag (d : L →+* F) (P : Submodule L (L ⊗[K] (W → K))) : Submodule F (W → F) :=
  Submodule.span F ((fun x ↦ d ∘ vectors K L W x) '' (P : Set (L ⊗[K] (W → K))))

theorem same_flag [Algebra L F] (P : Submodule L (L ⊗[K] (W → K))) :
    flag (algebraMap L F) P =
      ((P.map (vectors K L W).toLinearMap).baseChange F).map
        (vectors L F W).toLinearMap := by
  rw [flag,generators,Submodule.map_span]
  apply congrArg (Submodule.span F)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,?_⟩
    ext w
    rw [LinearEquiv.coe_coe,TensorProduct.mk_apply,vectors_tmul,mul_one]
    rfl
  · rintro ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    refine ⟨y,hy,?_⟩
    ext w
    rw [LinearEquiv.coe_coe,TensorProduct.mk_apply,vectors_tmul,mul_one]
    rfl

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TransportAndReflectionOfTheLabelledRationalFlag
section


/-! # Transport and reflection of flags under a change of embedding -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies
variable {K L F W : Type u} [Field K] [Field L] [Algebra K L] [Field F] [Fintype W]

theorem member [Algebra L F] (P : Submodule L (L ⊗[K] (W → K))) (x : L ⊗[K] (W → K)) :
    algebraMap L F ∘ vectors K L W x ∈ flag (algebraMap L F) P ↔ x ∈ P := by
  have eq : algebraMap L F ∘ vectors K L W x =
      vectors L F W ((1:F) ⊗ₜ[L] (vectors K L W x)) := by
    funext w
    rw [vectors_tmul,mul_one]
    rfl
  rw [same_flag,eq,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,base_change_mem,
    Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]

theorem map_flag (d d' : L →+* F) (τ : F ≃+* F) (h : ∀ x, τ (d x) = d' x)
    (P : Submodule L (L ⊗[K] (W → K))) {x : W → F} (hx : x ∈ flag d P) :
    τ ∘ x ∈ flag d' P := by
  unfold flag at *
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    exact Submodule.subset_span ⟨y,hy,funext fun i ↦ (h _).symm⟩
  | zero =>
    rw [show τ ∘ (0 : W → F) = 0 from funext fun _ ↦ map_zero _]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [show τ ∘ (a+b) = τ ∘ a + τ ∘ b from funext fun _ ↦ map_add _ _ _]
    exact Submodule.add_mem _ ha hb
  | smul t a _ ha =>
    rw [show τ ∘ (t • a) = τ t • (τ ∘ a) from funext fun _ ↦ map_mul _ _ _]
    exact Submodule.smul_mem _ _ ha

theorem flag_conjugate (d d' : L →+* F) (τ : F ≃+* F) (h : ∀ x, τ (d x) = d' x)
    (P : Submodule L (L ⊗[K] (W → K))) (x : W → F) :
    τ.symm ∘ x ∈ flag d P ↔ x ∈ flag d' P := by
  constructor
  · intro hx
    have he : τ ∘ (τ.symm ∘ x) = x := funext fun _ ↦ τ.apply_symm_apply _
    exact he ▸ map_flag d d' τ h P hx
  · exact map_flag d' d τ.symm (fun y ↦ τ.symm_apply_eq.mpr (h y).symm) P

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.FrobeniusOnTheGroundFieldFixesTheCoefficientCoordinates
section


/-! # The semilinear action in a coefficient basis -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Copies

variable {k : Type} [Field k] {E W : Type u} [Field E] [Algebra k E]
    {I : Type w} [Fintype I] {K : Type u} [Field K] [Algebra k K]
    (b : Basis I k E)

omit [Fintype I] in
theorem next_entry (σ : K ≃ₐ[k] K) (i : I) (x : K ⊗[k] E) :
    (b.baseChange K).repr (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k E) x) i =
      σ ((b.baseChange K).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul c y =>
    rw [Algebra.TensorProduct.map_tmul,Basis.baseChange_repr_tmul,Basis.baseChange_repr_tmul,
      AlgHom.id_apply,map_smul]
    rfl

end Copies

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RecoveringEachRationalFrobeniusColumnOnTheWholeCrystal
section



/-! # Frobenius in the coefficient-expanded full crystal -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

def rationalF (R : Matrix W W ℚ_[p]) (x : W → M.K) : W → M.K :=
  (algebraMap ℚ_[p] M.K).mapMatrix R *ᵥ (M.φ₀ ∘ x)

omit [IsAlgClosed F] in
theorem Frobenius_coords (R : Matrix W W ℚ_[p]) (i : ι) (x : M.ambient) :
    get (arrange (b.baseChange M.K) W) i (advance M.φ₀ R 0 x) =
      M.rationalF R (get (arrange (b.baseChange M.K) W) i x) := by
  unfold advance rationalF
  rw [zpow_zero,map_one,one_smul,tensor_action]
  apply congrArg (fun y ↦ (algebraMap ℚ_[p] M.K).mapMatrix R *ᵥ y)
  funext j
  exact next_entry b M.φ₀ i (x j)

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.EvaluationOnTheFullCrystalBeforeConjugatingTheCoordinates
section



/-! # Evaluation of a column in each coefficient factor -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

def evaluated (i : S × M.J) :
    (M.L ⊗[M.K] M.ambient) →+ (W → F) :=
  let q := TensorProduct.AlgebraTensorModule.cancelBaseChange M.K M.L F F M.ambient
  { toFun := fun x ↦ entire M.σ (q (1 ⊗ₜ[M.L] x)) i
    map_zero' := by rw [TensorProduct.tmul_zero,map_zero,map_zero,Pi.zero_apply]
    map_add' x y := by rw [TensorProduct.tmul_add,map_add,map_add,Pi.add_apply] }

theorem at_tensor (i : S × M.J) (l : M.L) (x : M.ambient) (w : W) :
    M.evaluated i (l ⊗ₜ[M.K] x) w =
    algebraMap M.L F l * atPair (IsScalarTower.toAlgHom ℚ_[p] M.K F) (M.σ i) (x w) := by
  change entire M.σ (TensorProduct.AlgebraTensorModule.cancelBaseChange M.K M.L F F M.ambient
    (1 ⊗ₜ[M.L] (l ⊗ₜ[M.K] x))) i w = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,Algebra.smul_def,mul_one]
  have h : algebraMap M.L F l ⊗ₜ[M.K] x = algebraMap M.L F l • ((1:F) ⊗ₜ[M.K] x) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [h,map_smul,Pi.smul_apply,Pi.smul_apply,values]
  rfl

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.EvaluatingOneRationalCoefficientColumnAtAGeometricEmbedding
section


/-! # Contribution of one coefficient vector to a geometric label -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

theorem inserted (i : S × M.J) (j : ι) (x : M.L ⊗[M.K] (W → M.K)) :
    M.evaluated i ((put (arrange (b.baseChange M.K) W) j).baseChange M.L x) =
      M.σ i (b j) • (algebraMap M.L F ∘ vectors M.K M.L W x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero,map_zero,map_zero,show algebraMap M.L F ∘ (0 : W → M.L) = 0 from
      funext fun _ ↦ map_zero _,smul_zero]
  | add a c ha hc =>
    rw [map_add,map_add,ha,hc,map_add,← smul_add]
    congr 1
    exact funext fun _ ↦ (map_add _ _ _).symm
  | tmul l y =>
    rw [LinearMap.baseChange_tmul]
    funext w
    rw [M.at_tensor,place,Basis.baseChange_apply,TensorProduct.smul_tmul',
      smul_eq_mul,mul_one,tensor,Pi.smul_apply,Function.comp_apply,
      vectors_tmul,map_mul,← IsScalarTower.algebraMap_apply]
    change algebraMap M.L F l * (algebraMap M.K F (y w) * M.σ i (b j)) =
      M.σ i (b j) * (algebraMap M.K F (y w) * algebraMap M.L F l)
    ring

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ExtractingTheRationalFlagTestFromAllEmbeddingCoordinates
section


/-! # The rational flag test is equivalent to membership in every factor -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

theorem evaluated_eq (i : S × M.J) (x : M.L ⊗[M.K] M.ambient) :
    M.evaluated i x =
      ∑ j, M.σ i (b j) • (algebraMap M.L F ∘ vectors M.K M.L W
        ((get (arrange (b.baseChange M.K) W) j).baseChange M.L x)) := by
  conv_lhs => rw [← rebuild (arrange (b.baseChange M.K) W) x,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [distribute_at,M.inserted]

theorem test_at_base [Fintype S] (f : ℤ → Submodule M.L (M.L ⊗[M.K] (W → M.K))) (j : ℤ)
    (x : M.L ⊗[M.K] M.ambient) :
    x ∈ Copies.together (arrange (b.baseChange M.K) W) f j ↔
      ∀ i, M.evaluated i x ∈ Copies.flag (algebraMap M.L F) (f j) := by
  rw [Copies.entries]
  simp_rw [M.evaluated_eq b]
  rw [Copies.recover b M.σ]
  exact forall_congr' fun i ↦ (Copies.member _ _).symm

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheFullHodgeFlagsAfterExtensionOfTheRationalComparison
section


/-! # Translation of all labelled flags under the rational coordinate comparison -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

theorem compare_flags [Fintype S] (f : ℤ → Submodule M.L (M.L ⊗[M.K] (W → M.K)))
    (d : S → M.L →+* F) (hd : ∀ i x, M.τ i (d i.1 x) = algebraMap M.L F x)
    (hf : ∀ s j, D s j = Copies.flag (d s) (f j)) :
    M.givesFlags D (Copies.together (arrange (b.baseChange M.K) W) f) := by
  intro j x
  rw [M.test_at_base b]
  refine forall_congr' fun i ↦ ?_
  rw [hf]
  exact (Copies.flag_conjugate _ _ (M.τ i) (hd i) (f j) (M.evaluated i x)).symm

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheWholeComparisonOverTheRationalCoefficientField
section


/-! # The two comparisons over the rational ground field -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}

structure PrimeComparison {K L : Type u} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra K L]
    (Z : RationalPeriods ℚ_[p] G) [Algebra K Z.R] {t : G → Z.R ≃ₐ[K] Z.R}
    {σ : K ≃ₐ[ℚ_[p]] K} {v : K → ℚ} (P : Trivialization.Arithmetic L t σ v)
    (R : Matrix W W ℚ_[p]) (V : G →* Matrix W' W' ℚ_[p])
    (d : S → L →+* F) (D : S → ℤ → Submodule F (W → F)) where
  f : ℤ → Submodule L (L ⊗[K] (W → K))
  flags : ∀ s j, D s j = Copies.flag (d s) (f j)
  anti : Antitone f
  lo : ∃ j, f j = ⊤
  hi : ∃ j, f j = ⊥
  e : (Z.R ⊗[K] (W → K)) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] (W' → ℚ_[p]))
  galois : ∀ g x, operate (Z.σ g).toAlgHom (V g).mulVecLin (value e x) = value e x
  filtered : P.geometric (fun x ↦ (algebraMap ℚ_[p] K).mapMatrix R *ᵥ (σ ∘ x)) f e

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheWholeRationalComparisonExtendsToEachCoefficientField
section


/-! # Extension of the full rational comparison to the coefficient field -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}

variable (d : S → M.L →+* F)
    (B : PrimeComparison Z P R V d D)
    (hd : ∀ i x, M.τ i (d i.1 x) = algebraMap M.L F x)
    (hz : ∀ j, 0 ∈ P.Λ j) (hp : ∀ j a b, a ∈ P.Λ j → b ∈ P.Λ j → a+b ∈ P.Λ j)

include hd hz hp in
def expanded [Fintype S] [IsScalarTower ℚ_[p] M.K Z.R] : M.FullComparison Z V D P R where
  f := Copies.together (arrange (b.baseChange M.K) W) B.f
  flags := M.compare_flags D b B.f d hd B.flags
  anti := (Copies.bounds _ _ B.anti B.lo B.hi).1
  lo := (Copies.bounds _ _ B.anti B.lo B.hi).2.1
  hi := (Copies.bounds _ _ B.anti B.lo B.hi).2.2
  e := parallelMap (arrange (b.baseChange M.K) W) (arrange b W') B.e
  coeff c x := Copies.matrices _ _ B.e (Copies.coefficients b c) _ _
    (matrixK b c) (Copies.matrix b c) x
  galois g x := Copies.fixed _ _ B.e _ (V g).mulVecLin _
    (rational_action b (V g)) (B.galois g) x
  filtered := Copies.geometric _ _ B.e _ B.filtered hz hp (M.Frobenius_coords b R)

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.SymmetriesOverTheGroundFieldStayCompatibleAfterExpansion
section


/-! # Compatibility of the extended comparison with the original symmetry matrices -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

variable [Algebra M.K Z.R] {t : G → Z.R ≃ₐ[M.K] Z.R}
    {P : Trivialization.Arithmetic M.L t M.φ₀ M.valuation}

variable (d : S → M.L →+* F)
    (B : PrimeComparison Z P R V d D)
    (hd : ∀ i x, M.τ i (d i.1 x) = algebraMap M.L F x)
    (hz : ∀ j, 0 ∈ P.Λ j) (hp : ∀ j a b, a ∈ P.Λ j → b ∈ P.Λ j → a+b ∈ P.Λ j)

omit [IsAlgClosed F] in
theorem matrix_on_ambient (X : Matrix W W ℚ_[p]) (x : M.ambient) :
    M.matrixAction ((algebraMap ℚ_[p] M.E).mapMatrix X) x =
      (algebraMap ℚ_[p] (M.K ⊗[ℚ_[p]] M.E)).mapMatrix X *ᵥ x := by
  let w := TensorImage.right (E:=M.E) p M.K
  have he : w.toRingHom.mapMatrix ((algebraMap ℚ_[p] M.E).mapMatrix X) =
      (algebraMap ℚ_[p] (M.K ⊗[ℚ_[p]] M.E)).mapMatrix X :=
    Matrix.ext fun i j ↦ w.commutes (X i j)
  exact congrArg (fun a ↦ a *ᵥ x) he

theorem respects_rational [Fintype S] [IsScalarTower ℚ_[p] M.K Z.R]
    (X : Matrix W W ℚ_[p]) (Y : Matrix W' W' ℚ_[p])
    (h : ∀ x, value B.e ((algebraMap ℚ_[p] M.K).mapMatrix X *ᵥ x) =
      Y.mulVecLin.baseChange Z.R (value B.e x)) :
    (M.expanded Z V D b d B hd hz hp).respects
      ((algebraMap ℚ_[p] M.E).mapMatrix X) ((algebraMap ℚ_[p] M.E).mapMatrix Y) := by
  intro x
  rw [M.matrix_on_ambient]
  exact Trivialization.Copies.intertwine (arrange (b.baseChange M.K) W) (arrange b W')
    B.e _ _ Y.mulVecLin _ (tensor_action b X) (rational_action b Y) h x

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.AComparisonOverThePrimeFieldWithItsRationalSymmetries
section


/-! # The full comparison and its symmetries before extending coefficients -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

def primeData {K L : Type u} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra K L]
    {H : Type u} [CommGroup H] [Fintype H]
    (Z : RationalPeriods ℚ_[p] G) [Algebra K Z.R] {t : G → Z.R ≃ₐ[K] Z.R}
    {σ : K ≃ₐ[ℚ_[p]] K} {v : K → ℚ} (P : Trivialization.Arithmetic L t σ v)
    (R : Matrix W W ℚ_[p]) (V : G →* Matrix W' W' ℚ_[p])
    (d : S → L →+* F) (D : S → ℤ → Submodule F (W → F))
    (s : H →* Matrix W W F) (u : H →* Matrix W' W' F) : Prop :=
  (∀ j, 0 ∈ P.Λ j) ∧ (∀ j a b, a ∈ P.Λ j → b ∈ P.Λ j → a+b ∈ P.Λ j) ∧
  ∃ B : PrimeComparison Z P R V d D,
    ∀ z, ∃ (X : Matrix W W ℚ_[p]) (Y : Matrix W' W' ℚ_[p]),
      (algebraMap ℚ_[p] F).mapMatrix X = s z ∧
      (algebraMap ℚ_[p] F).mapMatrix Y = u z ∧
      ∀ x, value B.e ((algebraMap ℚ_[p] K).mapMatrix X *ᵥ x) =
        Y.mulVecLin.baseChange Z.R (value B.e x)

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.OneGroundFieldComparisonWorksOverEveryLargeCoefficientField
section


/-! # All finite coefficient extensions from one rational comparison -/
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

open Trivialization.Copies
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] M.E)

theorem primeData.onAll [Fintype S] {H : Type u} [CommGroup H] [Fintype H]
    {s : H →* Matrix W W F} {u : H →* Matrix W' W' F}
    {P : M.constants Z ι₀} (d : S → M.L →+* F)
    (hd : ∀ i x, M.τ i (d i.1 x) = algebraMap M.L F x)
    (h : letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
         primeData Z P R V d D s u) :
    M.onAll Z ι₀ V D R P s u := by
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  letI : IsScalarTower ℚ_[p] M.K Z.R :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((Z.j.comp ι₀.toAlgHom).commutes x).symm
  obtain ⟨hz,hp,B,hB⟩ := h
  let b := finBasis ℚ_[p] M.E
  refine ⟨M.expanded Z V D b d B hd hz hp,?_⟩
  intro z
  obtain ⟨X,Y,hX,hY,he⟩ := hB z
  refine ⟨_,_,?_,?_,M.respects_rational Z V D b d B hd hz hp X Y he⟩
  · apply Eq.trans _ hX
    exact Matrix.ext fun i j ↦ (IsScalarTower.algebraMap_apply ℚ_[p] M.E F (X i j)).symm
  · apply Eq.trans _ hY
    exact Matrix.ext fun i j ↦ (IsScalarTower.algebraMap_apply ℚ_[p] M.E F (Y i j)).symm

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheOrderOfTheProductOneGroupAtASplitPrime
section



/-! # Invertibility of the product-one group order at a split prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

omit [NumberField L] [NumberField N] [NumberField H] [NumberField K] [CharZero V.D] in
include κ in
theorem split_unit (hd : D.m ∣ p-1) : IsUnit (D.m : V.D) := by
  have hu : IsUnit (D.m : ℤ_[p]) := by
    by_contra h
    have hm : (D.m : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := h
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff (ZMod p) p] at hm
    have hp := (Fact.out : p.Prime).one_lt
    have := Nat.le_of_dvd (show 0 < p-1 by omega) (dvd_trans hm hd)
    omega
  simpa only [map_natCast] using hu.map κ.toRingHom

omit [NumberField L] [NumberField N] [NumberField H] [NumberField K] [CharZero V.D] in
include κ hx in
theorem group_unit (hd : D.m ∣ p-1) :
    IsUnit (Fintype.card (symmetry (labels D e) V.D) : V.D) :=
  Diagonal.unit_order (labels D e) hx (split_unit κ hd)

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end
