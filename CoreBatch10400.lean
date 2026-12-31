import CoreBatch10396


-- Positive.AllConjugatesOfTheFrameRecoverTheIntrinsicComponents
section


/-! # Taking coordinates commutes with conjugating the coefficient embedding -/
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
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)

variable (D : Lift M.E X) (d : J ≃ Fin (Fintype.card J))

omit [DecidableEq W] in
theorem sample_conjugate (x : M.V) (i : S × M.J) (j : Fin (Fintype.card J)) :
    (X.L.map (M.τ i) *ᵥ (M.σ i ∘ M.z x)) (d.symm j) = M.σ i (M.sample D d x j) := by
  have hv : X.L.map (M.τ i) = D.coordinates.map (M.σ i).toRingHom := by
    rw [← D.down]
    ext a b
    exact (M.extend i _).symm
  rw [hv]
  exact ((M.σ i).toRingHom.map_mulVec _ _ _).symm
end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheCrystallineCoordinateFormulaInEveryUnramifiedComponent
section


/-! # Interpolation recovers the conjugate of each projected period -/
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
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)

variable [IsAlgClosed F] (D : Lift M.E X) (d : J ≃ Fin (Fintype.card J))

omit [DecidableEq W] in
theorem sample_tuple (x : M.V) (i : S × M.J) (j : Fin (Fintype.card J)) :
    inBases X d M.τ (M.split (1 ⊗ₜ[M.L] (1 ⊗ₜ[M.K] x))) i j =
    Interpolation.eval (k := ℚ_[p]) (K := M.K) (E := M.E) (F := F)
      (AlgEquiv.refl : (M.K ⊗[ℚ_[p]] M.E) ≃ₐ[M.K] (M.K ⊗[ℚ_[p]] M.E)) M.σ i
      (tuple (factors M.degree (orbit M.degree M.φ₀ M.order M.ι)) M.φ (M.sample D d) x j) := by
  let ρ := orbit M.degree M.φ₀ M.order M.ι
  obtain ⟨a,ha,_⟩ := Interpolation.labelled M.σ M.degree ρ i
  rw [Interpolation.at_tuple M.σ M.degree ρ i a ha]
  change (X.L.map (M.τ i) *ᵥ (M.split (1 ⊗ₜ[M.L] (1 ⊗ₜ[M.K] x)) i).val) (d.symm j) = _
  rw [M.components x i a ha]
  exact M.sample_conjugate D d _ i j
end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.DerivingTheFullResiduePresentationFromTheIntrinsicCrystal
section


/-! # All residue coordinates derived from the projected comparison -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 985000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [targetF : Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)

variable [IsAlgClosed F] {T : S → Filtration F (Fintype.card J)}

def residueData (D : Lift M.E X) (d : J ≃ Fin (Fintype.card J))
    (h : Compatible X d D₀ k T) {a : ℕ → F}
    (hφ : Ψ * X.U = X.U * diagonal (fun i ↦ a (d i).val))
    (b : Fin (Fintype.card J) → M.E)
    (hb : ∀ j, algebraMap M.E F (b j) = a j.val) :
    ResidueData p (M.asPeriod X d h) a where
  tower := M.tower
  base := M.base
  finiteK := M.finiteK
  target := targetF
  extendsBase := M.via
  degree := M.degree
  φ := M.φ₀
  order := M.order
  E := M.E
  ι := M.ι
  σ := M.σ
  extend := M.extend
  action := M.action
  z := M.sample D d
  coordinates := M.sample_tuple D d
  one := rfl
  monodromy := rfl
  isometric := M.isometric
  eig := b
  eigenvalues := hb
  residue := M.sample_frobenius D d b hφ hb
  scalar := M.sample_smul D d
  add := M.plus
  semilinear := M.semilinear
end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.SplittingAllColumnsOfThePrimeFieldTensorProduct
section



/-! # The entire crystal split by evaluation on the two fields -/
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
    {A : Matrix W W F} {I H S : Type u}
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


open Evaluation
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

variable [Algebra K F] [IsScalarTower ℚ_[p] K F]
   [FiniteDimensional ℚ_[p] E] [IsAlgClosed F] (σ : I ≃ (E →ₐ[ℚ_[p]] F))
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 520000

def swap (F W I : Type u) [Field F] : (W → I → F) ≃ₗ[F] I → W → F where
  toFun x i w := x w i
  invFun y w i := y i w
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entire : (F ⊗[K] (W → K ⊗[ℚ_[p]] E)) ≃ₗ[F] I → W → F :=
  (TensorProduct.piRight K F F (fun _ : W ↦ K ⊗[ℚ_[p]] E)).trans
    ((LinearEquiv.piCongrRight fun _ : W ↦ Interpolation.split
      (AlgEquiv.refl : (K ⊗[ℚ_[p]] E) ≃ₐ[K] _) σ).trans (swap F W I))

theorem values (x : W → K ⊗[ℚ_[p]] E) (i : I) :
    entire σ (1 ⊗ₜ[K] x) i =
      atPair (IsScalarTower.toAlgHom ℚ_[p] K F) (σ i) ∘ x := by
  ext w
  change Interpolation.eval (AlgEquiv.refl : (K ⊗[ℚ_[p]] E) ≃ₐ[K] _) σ i (x w) =
    atPair _ _ (x w)
  induction x w using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a b => rw [Interpolation.eval_pure,tensor]; rfl

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.EvaluationOfAProjectorOnAnyUnramifiedTensor
section


/-! # Evaluation intertwines the coefficient projector at all embeddings -/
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
    {A : Matrix W W F} {I H S : Type u}
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


open Evaluation
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

variable [Algebra K F] [IsScalarTower ℚ_[p] K F]
   [FiniteDimensional ℚ_[p] E] [IsAlgClosed F] (σ : I ≃ (E →ₐ[ℚ_[p]] F))
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 520000

omit [IsAlgClosed F] [FiniteDimensional ℚ_[p] E] in
theorem matrix_at (x : W → K ⊗[ℚ_[p]] E) (i : I) :
    let b := atPair (IsScalarTower.toAlgHom ℚ_[p] K F) (σ i)
    b ∘ ((right p K).toRingHom.mapMatrix P *ᵥ x) =
      (σ i).toRingHom.mapMatrix P *ᵥ (b ∘ x) := by
  intro b
  have eq : b.comp (right p K) = σ i := by
    ext t
    change atPair _ _ ((1:K) ⊗ₜ[ℚ_[p]] t) = σ i t
    rw [tensor,map_one,one_mul]
  rw [show (σ i).toRingHom.mapMatrix P = (b.comp (right p K)).toRingHom.mapMatrix P by rw [eq]]
  exact funext (b.toRingHom.map_mulVec _ _)

theorem tensor_at (x : W → K ⊗[ℚ_[p]] E) (b : F) (i : I) :
    entire σ (b ⊗ₜ[K] ((right p K).toRingHom.mapMatrix P *ᵥ x)) i =
      (σ i).toRingHom.mapMatrix P *ᵥ entire σ (b ⊗ₜ[K] x) i := by
  have m (y : W → K ⊗[ℚ_[p]] E) : entire σ (b ⊗ₜ[K] y) =
      b • entire σ (1 ⊗ₜ[K] y) := by
    rw [← LinearEquiv.map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [m,m x,Pi.smul_apply,Pi.smul_apply,values,values,mulVec_smul]
  exact congrArg (b • ·) (matrix_at P σ x i)

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ARetractionOntoTheIdempotentTensorImage
section


/-! # A retraction over the unramified field and after scalar extension -/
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
    {A : Matrix W W F} {I H S : Type u}
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


open Evaluation
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

variable [Algebra K F] [IsScalarTower ℚ_[p] K F]
   [FiniteDimensional ℚ_[p] E] [IsAlgClosed F] (σ : I ≃ (E →ₐ[ℚ_[p]] F))
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 520000

variable (p K) {P} (hP : IsIdempotentElem P)
abbrev forget := ((cut p K P).subtype.restrictScalars K)

def take : (W → K ⊗[ℚ_[p]] E) →ₗ[K] cut p K P :=
  (((right p K).toRingHom.mapMatrix P).mulVecLin.restrictScalars K).codRestrict
    ((cut p K P).restrictScalars K) fun x ↦ by
    have h : P * P = P := hP
    change ((right p K).toRingHom.mapMatrix P *ᵥ x) ∈ cut p K P
    rw [mem,mulVec_mulVec,← map_mul,h]

variable {p K} (F)
omit [FiniteDimensional ℚ_[p] E] in
theorem take_apply (x : W → K ⊗[ℚ_[p]] E) :
    (take p K hP x).val = (right p K).toRingHom.mapMatrix P *ᵥ x := rfl

omit [IsAlgClosed F] [IsScalarTower ℚ_[p] K F] [FiniteDimensional ℚ_[p] E] [Algebra ℚ_[p] F] in
theorem retract (x : F ⊗[K] cut p K P) :
    (take p K hP).baseChange F ((forget p K (P:=P)).baseChange F x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y h j => rw [map_add,map_add,h,j]
  | tmul b x =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    exact congrArg (fun y ↦ b ⊗ₜ[K] y) (show take p K hP x.val = x from Subtype.ext (fixed p K P x))

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.IdentifyingTheImageUnderTheEmbeddingDecomposition
section



/-! # The inclusion followed by evaluation at all coefficient embeddings -/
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
    {A : Matrix W W F} {I H S : Type u}
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


open Evaluation
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

variable [Algebra K F] [IsScalarTower ℚ_[p] K F]
   [FiniteDimensional ℚ_[p] E] [IsAlgClosed F] (σ : I ≃ (E →ₐ[ℚ_[p]] F))
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 520000

variable {P} (hP : IsIdempotentElem P)
    (τ : I → F ≃+* F) (he : ∀ i, (σ i).toRingHom.mapMatrix P = A.map (τ i))

def insert : (F ⊗[K] cut p K P) →ₗ[F] (I → W → F) :=
  (entire σ).toLinearMap.comp ((forget p K).baseChange F)

include he in
theorem reproject (x : F ⊗[K] (W → K ⊗[ℚ_[p]] E)) (i : I) :
    insert σ ((take p K hP).baseChange F x) i = A.map (τ i) *ᵥ entire σ x i := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,Pi.zero_apply,mulVec_zero]
  | add x y h g =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,mulVec_add,h,g]
  | tmul b x =>
    rw [← he,insert,LinearMap.comp_apply,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    exact tensor_at P σ x b i

include hP he in
theorem inside (x : F ⊗[K] cut p K P) (i : I) : insert σ x i ∈ space F (A.map (τ i)) := by
  have h := reproject σ hP τ he ((forget p K).baseChange F x) i
  rw [retract F hP] at h
  exact h.symm

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.SplittingTheActualIdempotentImageByAllEmbeddings
section


/-! # The inverse to componentwise evaluation on the idempotent image -/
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
    {A : Matrix W W F} {I H S : Type u}
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


open Evaluation
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

variable [Algebra K F] [IsScalarTower ℚ_[p] K F]
   [FiniteDimensional ℚ_[p] E] [IsAlgClosed F] (σ : I ≃ (E →ₐ[ℚ_[p]] F))
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 520000

variable {P} (hP : IsIdempotentElem P)
    (τ : I → F ≃+* F) (he : ∀ i, (σ i).toRingHom.mapMatrix P = A.map (τ i))

def projected : (F ⊗[K] cut p K P) ≃ₗ[F] ((i : I) → space F (A.map (τ i))) where
  toFun x i := ⟨insert σ x i,inside σ hP τ he x i⟩
  invFun y := (take p K hP).baseChange F ((entire σ).symm fun i ↦ (y i).val)
  left_inv x := by
    change (take p K hP).baseChange F ((entire σ).symm
      (entire σ ((forget p K).baseChange F x))) = x
    rw [LinearEquiv.symm_apply_apply]
    exact retract F hP x
  right_inv y := by
    funext i
    apply Subtype.ext
    change insert σ ((take p K hP).baseChange F ((entire σ).symm _)) i = _
    rw [reproject σ hP τ he,LinearEquiv.apply_symm_apply]
    exact (y i).property
  map_add' x y := funext fun i ↦ Subtype.ext (congrFun (map_add (insert σ) x y) i)
  map_smul' r x := funext fun i ↦ Subtype.ext (congrFun (map_smul (insert σ) r x) i)

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheActualCoefficientSplittingAfterTwoScalarExtensions
section


/-! # Concrete coefficient splitting after both scalar extensions -/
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
    {A : Matrix W W F} {I H S : Type u}
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


open Evaluation
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

variable [Algebra K F] [IsScalarTower ℚ_[p] K F]
   [FiniteDimensional ℚ_[p] E] [IsAlgClosed F] (σ : I ≃ (E →ₐ[ℚ_[p]] F))
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 520000

variable {P} (hP : IsIdempotentElem P)
    (τ : I → F ≃+* F) (he : ∀ i, (σ i).toRingHom.mapMatrix P = A.map (τ i))

variable (L : Type u) [Field L] [Algebra K L] [Algebra L F] [IsScalarTower K L F]

def decomposition : (F ⊗[L] (L ⊗[K] cut p K P)) ≃ₗ[F] ((i : I) → space F (A.map (τ i))) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange K L F F _).trans
    (projected σ hP τ he)

theorem pure (x : cut p K P) (i : I) :
    (decomposition σ hP τ he L (1 ⊗ₜ[L] (1 ⊗ₜ[K] x)) i).val =
      atPair (IsScalarTower.toAlgHom ℚ_[p] K F) (σ i) ∘ x.val := by
  rw [decomposition,LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,one_smul]
  change entire σ ((forget p K).baseChange F (1 ⊗ₜ[K] x)) i = _
  rw [LinearMap.baseChange_tmul,values]
  rfl

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheEmbeddingOfTheActualProjectedTensorSubmodule
section


/-! # The rational projection commutes with evaluation on the unramified field -/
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
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

theorem finite [FiniteDimensional ℚ_[p] E] :
    FiniteDimensional K (cut p K P) :=
  FiniteDimensional.of_injective ((cut p K P).subtype.restrictScalars K)
    (cut p K P).subtype_injective

theorem mapped {T : Type u} [CommRing T] [Algebra ℚ_[p] T]
    (b : K ⊗[ℚ_[p]] E →ₐ[ℚ_[p]] T) (x : cut p K P) :
    (b.comp (right p K)).toRingHom.mapMatrix P *ᵥ (b ∘ x.val) = b ∘ x.val := by
  have h := funext (b.toRingHom.map_mulVec ((right p K).toRingHom.mapMatrix P) x.val)
  rw [fixed] at h
  exact h.symm

omit [Algebra ℚ_[p] F] in
theorem projection [Algebra E F] (ι : K →ₐ[ℚ_[p]] E)
    (hP : (algebraMap E F).mapMatrix P = A) (x : cut p K P) :
    atPair ι (AlgHom.id ℚ_[p] E) ∘ x.val ∈ space E A := by
  have e : (atPair ι (AlgHom.id _ _)).comp (right p K) = AlgHom.id ℚ_[p] E := by
    ext y
    change atPair ι (AlgHom.id _ _) (1 ⊗ₜ[ℚ_[p]] y) = y
    rw [tensor,map_one,one_mul]; rfl
  have f := mapped P (atPair ι (AlgHom.id _ _)) x
  rw [e,show (AlgHom.id ℚ_[p] E).toRingHom.mapMatrix P = P from rfl] at f
  change A *ᵥ _ = _
  rw [← hP,RingHom.mapMatrix_apply,← funext ((algebraMap E F).map_mulVec P _), f]
  rfl

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheUnramifiedTensorAutomorphismPreservesTheProjector
section


/-! # Frobenius on the first factor fixes the coefficient projector -/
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
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

abbrev next (E : Type u) [Field E] [Algebra ℚ_[p] E] := Algebra.TensorProduct.map φ₀.toAlgHom (AlgHom.id ℚ_[p] E)

theorem inverse (x : K ⊗[ℚ_[p]] E) : next φ₀.symm E (next φ₀ E x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y h g => rw [map_add,map_add,h,g]
  | tmul x y =>
    rw [next,next,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul]
    exact congrArg (fun t : K ↦ t ⊗ₜ[ℚ_[p]] y) (φ₀.symm_apply_apply x)

theorem unchanged : (next φ₀ E).comp (right p K (E:=E)) = right p K := by
  ext y
  change next φ₀ E ((1:K) ⊗ₜ[ℚ_[p]] y) = _
  rw [next,Algebra.TensorProduct.map_tmul,map_one]
  rfl

theorem image (x : cut p K P) :
    (right p K).toRingHom.mapMatrix P *ᵥ (next φ₀ E ∘ x.val) = next φ₀ E ∘ x.val := by
  have h := mapped P (next φ₀ E) x
  rw [unchanged] at h
  exact h

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.SemilinearityAndInjectivityOfTheTwistedTensorOperator
section


/-! # Semilinearity and injectivity of the actual twisted tensor operator -/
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
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

variable (k : ℤ)

theorem add (x y : W → K ⊗[ℚ_[p]] E) :
    advance φ₀ R k (x+y) = advance φ₀ R k x + advance φ₀ R k y := by
  have h : next φ₀ E ∘ (x+y) = (next φ₀ E ∘ x) + (next φ₀ E ∘ y) :=
    funext fun i ↦ map_add _ _ _
  unfold next at h
  rw [advance,h,mulVec_add,smul_add]
  rfl

theorem scale (t : K) (u : E) (x : W → K ⊗[ℚ_[p]] E) :
    advance φ₀ R k ((t ⊗ₜ[ℚ_[p]] u) • x) = (φ₀ t ⊗ₜ[ℚ_[p]] u) • advance φ₀ R k x := by
  have h : next φ₀ E ∘ ((t ⊗ₜ[ℚ_[p]] u) • x) =
      (φ₀ t ⊗ₜ[ℚ_[p]] u) • (next φ₀ E ∘ x) := by
    ext i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,next,Algebra.TensorProduct.map_tmul]
    rfl
  unfold next at h
  rw [advance,h,mulVec_smul,smul_comm]
  rfl

theorem injective (h : IsUnit R) : Function.Injective (advance (E:=E) φ₀ R k) := by
  intro x y he
  unfold advance at he
  rw [algebraMap_smul,algebraMap_smul] at he
  have hu : ((p:ℚ_[p]) ^ k) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have he' := Matrix.mulVec_injective_of_isUnit
    (h.map (algebraMap ℚ_[p] (K ⊗[ℚ_[p]] E)).mapMatrix) (smul_right_injective _ hu he)
  exact funext fun i ↦ Function.LeftInverse.injective (inverse φ₀) (congrFun he' i)

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheRationalComparisonWithoutAnyFrobeniusCoordinates
section


/-! # Rational comparison on the two intrinsic spaces -/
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
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)
variable [Group G]

structure RationalComparison (n : ℕ)
    (Z : RationalPeriods ℚ_[p] G) [Algebra M.K Z.R]
    {V₀ : Type u} [AddCommGroup V₀] [Module M.E V₀] [Module ℚ_[p] V₀]
    [IsScalarTower ℚ_[p] M.E V₀] (s : G → V₀ →ₗ[M.E] V₀) where
  e : (Z.R ⊗[M.K] M.V) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] V₀)
  coefficients : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R)
    ((LinearMap.lsmul M.E V₀ a).restrictScalars ℚ_[p]) (value e x) =
      value e (((1 : M.K) ⊗ₜ[ℚ_[p]] (a : M.E)) • x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom ((s g).restrictScalars ℚ_[p]) (value e x) = value e x
  admissible : ∀ C, M.weak n C → realized e C
  subrepresentation : ∀ U : Submodule ℚ_[p] V₀,
    (∀ g, ∀ y ∈ U, s g y ∈ U) → strictImage e (M.weak n) U
end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheComparisonOfTheTwoSummandsOverAFiniteExtension
section


/-! # A comparison on projector images before both choices of basis -/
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
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)

variable {W' : Type u} [Fintype W'] [Group G]

def projected (n : ℕ) (Z : RationalPeriods ℚ_[p] G) (U : IntermediateField ℚ_[p] F)
    (N : Matrix W' W' F) (R : G → Matrix W' W' F) (c : G → F) : Prop :=
  ∃ (ι₀ : M.K ≃ₐ[ℚ_[p]] Z.F) (j : U →ₐ[ℚ_[p]] M.E),
    (∀ x : U, algebraMap M.E F (j x) = (x : F)) ∧
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    ∃ T : G → space M.E N →ₗ[M.E] space M.E N,
      (∀ g x, view (T g x) = c g • (R g *ᵥ view x)) ∧
      Nonempty (M.RationalComparison n Z T)
end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheIntrinsicComparisonSuppliesEveryCrystalPresentation
section



/-! # Passing from the intrinsic comparison to any rational Frobenius frame -/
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
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}

namespace Fibre
variable (M : Fibre p ν A Ψ D₀ k)

open BUFM.PositiveBG.AtCoefficient.CommonFibre.Coefficients
variable {W' : Type u} [Fintype W'] [Group G] [IsAlgClosed F] {T : S → Filtration F (Fintype.card J)}
    {a : ℕ → F} {Z : RationalPeriods ℚ_[p] G} {B : IntermediateField ℚ_[p] F}
    {N : Matrix W' W' F} {R : G → Matrix W' W' F} {c : G → F}

omit [DecidableEq W] in
theorem presentation (w : M.projected (Fintype.card J) Z B N R c)
    (X : Frame A J) (d : J ≃ Fin (Fintype.card J))
    (h : Compatible X d D₀ k T)
    (hφ : Ψ * X.U = X.U * diagonal (fun i ↦ a (d i).val))
    (hu : entries X.U ⊆ B) (hl : entries X.L ⊆ B)
    (ha : ∀ i : Fin (Fintype.card J), a i.val ∈ B) :
    ∃ Y : ResidueData p (M.asPeriod X d h) a, Y.projected Z B N R c := by
  obtain ⟨ι₀,j,hj,s,hs,⟨comp⟩⟩ := w
  let D := Projected.over j hj X hu hl
  let b := fun i : Fin (Fintype.card J) ↦ j ⟨a i.val,ha i⟩
  have hb : ∀ i, algebraMap M.E F (b i) = a i.val := fun i ↦ hj ⟨_,ha i⟩
  let Y := M.residueData D d h hφ b hb
  refine ⟨Y,ι₀,j,hj,s,hs,?_⟩
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  letI : Algebra ℚ_[p] (M.asPeriod X d h).K := M.base
  letI : Algebra (M.asPeriod X d h).K Z.R :=
    inferInstanceAs (Algebra M.K Z.R)
  letI : Algebra ℚ_[p] Y.asSingle.assembled.E := M.coeff
  letI : IsScalarTower ℚ_[p] Y.asSingle.assembled.E (space Y.E N) :=
    inferInstanceAs (IsScalarTower ℚ_[p] M.E (space M.E N))
  refine ⟨⟨comp.e,comp.coefficients,comp.galois,?_,?_⟩⟩
  · exact fun C hc ↦ comp.admissible C ((M.weak_iff X d h C).mp hc)
  · intro U hU
    obtain ⟨V,va,vm,t,r,hr,e⟩ := comp.subrepresentation U hU
    exact ⟨V,va,vm,t,r,(M.weak_iff X d h _).mpr hr,e⟩
end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheFermatComparisonOnTheTwoProjectedSpaces
section


/-! # The crystalline comparison before choosing either frame -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput



open Projected

def intrinsic [Algebra ℚ_[p] E] (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    IsIdempotentElem (combination X.onCrystal c l) →
    let A := combination X.onCrystal c l
    let D₀ := fun s ↦ step A (X.lift s).L (X.hodge s).w
    ∀ (k : ℤ) (n : ℕ), ranks A D₀ k n →
    ∀ (B : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B],
      c ∈ B → (∀ z, l z ∈ B) →
      (∀ z, Coefficients.entries (u z) ⊆ B) →
      (∀ z, Coefficients.entries (X.onCrystal z) ⊆ B) →
      Coefficients.entries X.full.Φ.val ⊆ B →
      ∃ M : Fibre p X.ν A (((X.q : E) ^ k) • X.full.Φ.val) D₀ k,
        X.q = p ^ M.f ∧ M.projected n Z B (combination u c l) r (fun g ↦ (ε g).val ^ (-k))
end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end
