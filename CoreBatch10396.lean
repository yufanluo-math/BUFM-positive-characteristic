import CoreBatch10391


-- Positive.TheSplitFiltrationOnTheImageInAllCoefficientComponents
section


/-! # The conjugate filtrations at every coefficient embedding -/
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

variable {D : Type u} {τ : S × D → F ≃+* F}

abbrev slots (A : Matrix W W F) (τ : S × D → F ≃+* F) :=
  (i : S × D) → space F (A.map (τ i))

def inBases (X : Frame A J) (d : J ≃ Fin (Fintype.card J)) (τ : S × D → F ≃+* F) :
    slots A τ ≃ₗ[F] (S × D → Fin (Fintype.card J) → F) :=
  LinearEquiv.piCongrRight fun i ↦ basis (conjugate X (τ i)) d

def levels (A : Matrix W W F) (τ : S × D → F ≃+* F)
    (D₀ : S → ℤ → Submodule F (space F A)) (j : ℤ) (x : slots A τ) : Prop :=
  ∀ i, back (τ i) (x i) ∈ D₀ i.1 j

omit [DecidableEq W] in
theorem levels_iff (X : Frame A J) (d : J ≃ Fin (Fintype.card J))
    (τ : S × D → F ≃+* F) (B : S → Submodule F (Fin (Fintype.card J) → F))
    (x : slots A τ) :
    inBases X d τ x ∈ transported τ (fun i ↦ B i.1) ↔
      ∀ i : S × D, basis X d (back (τ i) (x i)) ∈ B i.1 := by
  rw [transported,Submodule.mem_pi]
  have h (i : S × D) :
      inBases X d τ x i = onEntries (τ i) (basis X d (back (τ i) (x i))) :=
    conjugate_apply _ _ _ _
  simp only [Set.mem_univ,forall_const,h,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.AnUnframedTestForTheSuccessiveHodgeNumbers
section


/-! # Consecutive weights before choosing an eigenbasis -/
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

def ranks (A : Matrix W W F) (D₀ : S → ℤ → Submodule F (space F A))
    (k : ℤ) (n : ℕ) : Prop :=
  ∀ s (j : ℤ), finrank F (D₀ s (j-k)) = n - j.toNat

variable {I₀ : S → Type u} [∀ s, Fintype (I₀ s)] [∀ s, DecidableEq (I₀ s)]
    {b₀ : ∀ s, I₀ s → (H →* Fˣ)} {k : ℤ}
    (Y : ∀ s : S, Eigenframe r (RingHom.id F) (b₀ s)) (w : ∀ s, I₀ s → ℤ)

omit [Fintype H] in
theorem ranks_of_consecutive (X : Frame A J) (d : J ≃ Fin (Fintype.card J))
    (h : consecutive (fun s ↦ Graded.filtration (Y s) (w s) X.U d) k) :
    ranks A (fun s ↦ step A (Y s).L (w s)) k (Fintype.card J) :=
  fun s j ↦ (step_rank X d (Y s) (w s) (j-k)).trans (h s j)

omit [Fintype H] in
theorem levels_normalized {D : Type u}
    (X : Frame A J) (d : J ≃ Fin (Fintype.card J)) (τ : S × D → F ≃+* F)
    (h : consecutive (fun s ↦ Graded.filtration (Y s) (w s) X.U d) k)
    (j : ℕ) (x : slots A τ) :
    inBases X d τ x ∈ transported τ (fun i ↦
      (normalized (fun s ↦ Graded.filtration (Y s) (w s) X.U d) k h i.1).D j) ↔
      levels A τ (fun s ↦ step A (Y s).L (w s)) ((j:ℤ)-k) x := by
  rw [levels_iff X d τ (fun s ↦
    (normalized (fun s ↦ Graded.filtration (Y s) (w s) X.U d) k h s).D j)]
  exact forall_congr' fun i ↦ basis_mem X d (Y i.1) (w i.1) ((j:ℤ)-k) _
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.EvaluationOfTheCoefficientAlgebraAtAFrobeniusLabel
section


/-! # Evaluation on a coefficient component selected by the restricted embedding -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

namespace Interpolation
variable {k : Type v} {E K R I : Type u} [Field k] [Field E] [Field K] [CommRing R]
  [Algebra k K] [Algebra k F] [Algebra k E] [Algebra K F] [Algebra K R]
  [IsScalarTower k K F] [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed F]
  (σ : I ≃ (E →ₐ[k] F))

open Unramified

theorem eval_pure (x : K) (y : E) (i : I) :
    eval (AlgEquiv.refl : (K ⊗[k] E) ≃ₐ[K] (K ⊗[k] E)) σ i (x ⊗ₜ[k] y) =
      algebraMap K F x * σ i y := by
  let r := (AlgEquiv.refl : (K ⊗[k] E) ≃ₐ[K] (K ⊗[k] E))
  change lift F r (1 ⊗ₜ[K] r (x ⊗ₜ[k] y)) (σ i) = _
  rw [lift,AlgEquiv.trans_apply,AlgEquiv.trans_apply]
  change LubinTate.evaluate k E F ((Algebra.TensorProduct.cancelBaseChange k K F F E)
    (1 ⊗ₜ[K] r.symm (r (x ⊗ₜ[k] y)))) (σ i) = _
  rw [AlgEquiv.symm_apply_apply,Algebra.TensorProduct.cancelBaseChange_tmul,
    LubinTate.eval_tmul,Algebra.smul_def,mul_one]
end Interpolation
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheRestrictedEmbeddingPicksOneUnramifiedComponent
section


/-! # The unramified component is unique even with repeated Frobenius eigenvalues -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

namespace Interpolation
variable {k : Type v} {E K R I : Type u} [Field k] [Field E] [Field K] [CommRing R]
  [Algebra k K] [Algebra k F] [Algebra k E] [Algebra K F] [Algebra K R]
  [IsScalarTower k K F] [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed F]
  (σ : I ≃ (E →ₐ[k] F))

open Unramified

variable [FiniteDimensional k K] {f : ℕ}
    (hf : finrank k K = f) (ρ : Fin f ≃ (K →ₐ[k] E))

omit [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed F] in
include hf in
theorem labelled (i : I) :
    ∃! j : Fin f, ∀ x : K, σ i (ρ j x) = algebraMap K F x := by
  let a : Fin f → K →ₐ[k] F := fun j ↦ (σ i).comp (ρ j)
  have hi : Function.Injective a := fun j l h ↦
    ρ.injective (AlgHom.ext fun x ↦ (σ i).injective (DFunLike.congr_fun h x))
  have h₁ := Fintype.card_le_of_injective _ hi
  have h₂ := LinearMap.finrank_range_le (LubinTate.evaluate k K F).toLinearMap
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective
      (LubinTate.evaluate k K F).toLinearMap from LubinTate.onto),finrank_top,
      Module.finrank_pi,Module.finrank_baseChange,hf,← Fintype.card_fin f] at h₂
  · have hs := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,le_antisymm h₁ h₂⟩
    obtain ⟨j,hj⟩ := hs.2 (IsScalarTower.toAlgHom k K F)
    exact ⟨j,(fun x ↦ DFunLike.congr_fun hj x),
      fun l hl ↦ hi ((AlgHom.ext hl).trans hj.symm)⟩
end Interpolation
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.InterpolationIsEvaluationAtTheSelectedFrobeniusPower
section


/-! # The tensor calculation on the component of each embedding -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

namespace Interpolation
variable {k : Type v} {E K R I : Type u} [Field k] [Field E] [Field K] [CommRing R]
  [Algebra k K] [Algebra k F] [Algebra k E] [Algebra K F] [Algebra K R]
  [IsScalarTower k K F] [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed F]
  (σ : I ≃ (E →ₐ[k] F))

open Unramified

variable [FiniteDimensional k K] {f : ℕ}
    (hf : finrank k K = f) (ρ : Fin f ≃ (K →ₐ[k] E)) (i : I) (j : Fin f)
    (h : ∀ x : K, σ i (ρ j x) = algebraMap K F x)

include h in
theorem at_slot (y : K ⊗[k] E) :
    eval (AlgEquiv.refl : (K ⊗[k] E) ≃ₐ[K] (K ⊗[k] E)) σ i y =
      σ i (factors hf ρ y j) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,Pi.add_apply,map_add]
  | tmul x y =>
    rw [eval_pure,factors_apply,map_mul,h,mul_comm]

include h in
theorem at_tuple {V : Type u} (φ : V → V) (z : V → Fin n → E) (x : V) (l : Fin n) :
    eval (AlgEquiv.refl : (K ⊗[k] E) ≃ₐ[K] (K ⊗[k] E)) σ i
      (tuple (factors hf ρ) φ z x l) = σ i (z (φ^[j.val] x) l) := by
  rw [at_slot σ hf ρ i j h,tuple_apply]
end Interpolation
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheProjectedFilteredCrystalBeforeFrobeniusCoordinates
section



/-! # The filtered crystal of a summand in the ambient Fermat space -/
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

structure Fibre (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] F] (ν : Slope F q)
    (A Ψ : Matrix W W F) (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ) where
  labels : Nonempty S
  K : Type u
  [fieldK : Field K]
  [embed : Algebra K F]
  [base : Algebra ℚ_[p] K]
  [finiteK : FiniteDimensional ℚ_[p] K]
  [via : IsScalarTower ℚ_[p] K F]
  L : Type u
  [fieldL : Field L]
  [extendsK : Algebra K L]
  [over : Algebra L F]
  [tower : IsScalarTower K L F]
  E : Type u
  [field : Field E]
  [coeff : Algebra ℚ_[p] E]
  [finite : FiniteDimensional ℚ_[p] E]
  [inc : Algebra E F]
  ι : K →ₐ[ℚ_[p]] E
  f : ℕ
  residue : 0 < f
  degree : finrank ℚ_[p] K = f
  φ₀ : K ≃ₐ[ℚ_[p]] K
  order : orderOf φ₀ = f
  V : Type u
  [add : AddCommGroup V]
  [moduleV : Module K V]
  [dim : FiniteDimensional K V]
  [action : Module (K ⊗[ℚ_[p]] E) V]
  φ : V → V
  inj : Function.Injective φ
  plus : ∀ x y, φ (x+y) = φ x + φ y
  semilinear : ∀ (t : K) (u : E) x, φ ((t ⊗ₜ[ℚ_[p]] u) • x) =
    (φ₀ t ⊗ₜ[ℚ_[p]] u) • φ x
  t : V →ₗ[K] V
  power : ∀ x, t x = φ^[f] x
  z : V →+ (W → E)
  image : ∀ x, z x ∈ space E A
  scalar : ∀ (t : K) (u : E) x, z ((t ⊗ₜ[ℚ_[p]] u) • x) = (u * ι t) • z x
  frobenius : ∀ x, algebraMap E F ∘ z (φ^[f] x) = Ψ *ᵥ (algebraMap E F ∘ z x)
  J : Type u
  [fin : Fintype J]
  [mult : Nonempty J]
  τ : S × J → F ≃+* F
  isometric : ∀ i x, ν.val (τ i x) = ν.val x
  σ : S × J ≃ (E →ₐ[ℚ_[p]] F)
  extend : ∀ i x, σ i x = τ i (algebraMap E F x)
  fil : ℕ → Submodule L (L ⊗[K] V)
  split : (F ⊗[L] (L ⊗[K] V)) ≃ₗ[F] slots A τ
  filtration : ∀ j x, x ∈ (fil j).baseChange F ↔ levels A τ D₀ ((j:ℤ)-k) (split x)
  components : ∀ x i (a : Fin f),
    (∀ t : K, σ i (ι ((φ₀ ^ a.val) t)) = algebraMap K F t) →
    (split (1 ⊗ₜ[L] (1 ⊗ₜ[K] x)) i).val = σ i ∘ z (φ^[a.val] x)

attribute [instance] Fibre.fieldK Fibre.embed Fibre.base Fibre.finiteK Fibre.via
  Fibre.fieldL Fibre.extendsK Fibre.over Fibre.tower Fibre.field Fibre.coeff Fibre.finite
  Fibre.inc Fibre.add Fibre.moduleV Fibre.dim Fibre.action Fibre.fin Fibre.mult
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.EvaluatingTheTwoFieldsOfASplitCrystal
section


/-! # Evaluation at an arbitrary embedding of each of the two fields -/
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


namespace Evaluation
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (δ : K →ₐ[ℚ_[p]] F) (γ : E →ₐ[ℚ_[p]] F) (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])

def atPair : (K ⊗[ℚ_[p]] E) →ₐ[ℚ_[p]] F :=
  Algebra.TensorProduct.productMap δ γ

theorem tensor (t : K) (s : E) :
    atPair δ γ (t ⊗ₜ[ℚ_[p]] s) = δ t * γ s := by
  unfold atPair Algebra.TensorProduct.productMap
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem composed (ι : K →ₐ[ℚ_[p]] E) (x : K ⊗[ℚ_[p]] E) :
    γ (atPair ι (AlgHom.id _ _) x) = atPair (γ.comp ι) γ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y h j => rw [map_add,map_add,h,j,map_add]
  | tmul x y => rw [tensor,tensor,map_mul]; rfl

theorem after_frobenius (x : K ⊗[ℚ_[p]] E) :
    atPair δ γ (Algebra.TensorProduct.map φ₀.toAlgHom (AlgHom.id _ _) x) =
      atPair (δ.comp φ₀.toAlgHom) γ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y h j => rw [map_add,map_add,h,j,map_add]
  | tmul x y => rw [Algebra.TensorProduct.map_tmul,tensor,tensor]; rfl

end Evaluation

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheWeakAdmissibilityTestOnTheProjectedCrystal
section


/-! # Testing a crystalline subspace before diagonalization -/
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

def fixed (C : Submodule M.K M.V) := ∀ x ∈ C, M.φ x ∈ C

omit [DecidableEq W] in
theorem repeated {C : Submodule M.K M.V} (h : M.fixed C) (m : ℕ) (x : M.V) (hx : x ∈ C) :
    M.φ^[m] x ∈ C := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact h _ ih

def onPart (C : Submodule M.K M.V) (h : M.fixed C) : Module.End M.K C :=
  M.t.restrict (fun x hx ↦ by rw [M.power]; exact M.repeated h _ x hx)

def gradedPiece {T V : Type u} [Field T] [AddCommGroup V] [Module T V]
    (U U' : Submodule T V) := finrank T (U ⧸ U'.submoduleOf U)

def grade (C : Submodule M.L (M.L ⊗[M.K] M.V)) (i : ℕ) : ℕ :=
  gradedPiece (C ⊓ M.fil i) (C ⊓ M.fil (i+1))

def hodge (n : ℕ) (C : Submodule M.K M.V) : ℚ :=
  ∑ i ∈ Finset.range n, (i : ℚ) * (M.grade (C.baseChange M.L) i : ℚ)

def newton (C : Submodule M.K M.V) (h : M.fixed C) : ℚ :=
  (ν.val (algebraMap M.K F (LinearMap.det (M.onPart C h))) / ν.val (p : F)) /
    (↑(M.f * 1) : ℚ)

def weak (n : ℕ) (C : Submodule M.K M.V) : Prop :=
  ∃ h : M.fixed C, M.hodge n C = M.newton C h ∧
    ∀ B ≤ C, ∀ hb : M.fixed B, M.hodge n B ≤ M.newton B hb

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.OneStepOnTheUnramifiedSideOfTheTensorProduct
section


/-! # Evaluation of one semilinear step after an arbitrary Tate twist -/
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


namespace Evaluation
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (δ : K →ₐ[ℚ_[p]] F) (γ : E →ₐ[ℚ_[p]] F) (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])

def advance (k : ℤ) (x : W → K ⊗[ℚ_[p]] E) :=
  algebraMap ℚ_[p] (K ⊗[ℚ_[p]] E) ((p : ℚ_[p]) ^ k) •
    ((algebraMap ℚ_[p] (K ⊗[ℚ_[p]] E)).mapMatrix R *ᵥ
      (Algebra.TensorProduct.map φ₀.toAlgHom (AlgHom.id _ _) ∘ x))

theorem evaluate (k : ℤ) (x : W → K ⊗[ℚ_[p]] E) :
    atPair δ γ ∘ advance φ₀ R k x = ((p : F) ^ k) •
      ((algebraMap ℚ_[p] F).mapMatrix R *ᵥ (atPair (δ.comp φ₀.toAlgHom) γ ∘ x)) := by
  ext j
  simp only [Function.comp_apply,advance,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
    RingHom.mapMatrix_apply,Matrix.map_apply,map_mul,map_sum,AlgHom.commutes,
    map_zpow₀,map_natCast,after_frobenius]

end Evaluation

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.PresentingTheCrystalInAnyCompatibleFrame
section


/-! # A period presentation for a frame with the prescribed filtration -/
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

variable [Fintype S] {T : S → Filtration F (Fintype.card J)}

def Compatible (X : Frame A J) (d : J ≃ Fin (Fintype.card J))
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ)
    (T : S → Filtration F (Fintype.card J)) : Prop :=
  ∀ {D : Type u} (τ : S × D → F ≃+* F) (j : ℕ) (x : slots A τ),
    inBases X d τ x ∈ transported τ (fun i ↦ (T i.1).D j) ↔ levels A τ D₀ ((j:ℤ)-k) x

def asPeriod (X : Frame A J) (d : J ≃ Fin (Fintype.card J))
    (h : Compatible X d D₀ k T) : Period T ν where
  labels := M.labels
  K := M.K
  L := M.L
  V := M.V
  φ := M.φ
  inj := M.inj
  monodromy := 0
  f := M.f
  residue := M.residue
  k := 1
  positive := one_ne_zero
  t := M.t
  power := fun x ↦ by rw [Nat.mul_one,M.power]
  J := M.J
  H := {
    fil := M.fil
    split := M.split.trans (inBases X d M.τ)
    τ := M.τ
    levels := by
      intro j
      ext v
      obtain ⟨x,rfl⟩ := (M.split.trans (inBases X d M.τ)).surjective v
      rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
      exact (M.filtration j x).trans (h M.τ j (M.split x)).symm
  }
end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheFrameDoesNotAffectWeakAdmissibility
section


/-! # The crystalline test agrees in any compatible frame -/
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

variable {T : S → Filtration F (Fintype.card J)}

omit [DecidableEq W] in
theorem weak_iff (X : Frame A J) (d : J ≃ Fin (Fintype.card J))
    (h : Compatible X d D₀ k T) (C : Submodule M.K M.V) :
    (M.asPeriod X d h).weakAt p C ↔ M.weak (Fintype.card J) C := by
  constructor
  · rintro ⟨hc,_,eq,ine⟩
    exact ⟨hc,eq,fun B hb s ↦ ine B hb s (fun _ _ ↦ B.zero_mem)⟩
  · rintro ⟨hc,eq,ine⟩
    exact ⟨hc,fun _ _ ↦ C.zero_mem,eq,fun B hb s _ ↦ ine B hb s⟩

end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.IterationBeforeTheChoiceOfAResidueEmbedding
section


/-! # All the coordinate formulas from the semilinear step on the tensor product -/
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


namespace Evaluation
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (δ : K →ₐ[ℚ_[p]] F) (γ : E →ₐ[ℚ_[p]] F) (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])

variable {Y : Type u} {k : ℤ} {φ : Y → Y} {f : Y → W → K ⊗[ℚ_[p]] E}

theorem iterate (h : ∀ x, f (φ x) = advance φ₀ R k (f x)) (n : ℕ) (x : Y) :
    atPair δ γ ∘ f (φ^[n] x) = ((p : F) ^ k)^n •
      ((algebraMap ℚ_[p] F).mapMatrix R ^ n *ᵥ
        (atPair (δ.comp (φ₀ ^ n).toAlgHom) γ ∘ f x)) := by
  induction n generalizing δ with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,pow_zero,one_smul,one_mulVec,pow_zero]
    rfl
  | succ n ih =>
    have c : (δ.comp φ₀.toAlgHom).comp (φ₀ ^ n).toAlgHom =
        δ.comp (φ₀ ^ (n+1)).toAlgHom := by
      rw [pow_succ']
      rfl
    rw [Function.iterate_succ_apply',h,evaluate,ih,c,mulVec_smul,mulVec_mulVec,smul_smul,
      pow_succ' ((p:F)^k),pow_succ' ((algebraMap ℚ_[p] F).mapMatrix R)]

theorem period (h : ∀ x, f (φ x) = advance φ₀ R k (f x))
    (n : ℕ) (hn : φ₀ ^ n = 1) (x : Y) :
    atPair δ γ ∘ f (φ^[n] x) = (((p^n : ℕ) : F) ^ k) •
      ((algebraMap ℚ_[p] F).mapMatrix R ^ n *ᵥ (atPair δ γ ∘ f x)) := by
  rw [iterate δ γ φ₀ R h,hn,Nat.cast_pow,← zpow_natCast,← _root_.zpow_mul, mul_comm k,
    _root_.zpow_mul, zpow_natCast]
  rfl

end Evaluation

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheProjectedCrystalInOrdinaryTensorCoordinates
section


/-! # The projected crystal with ordinary tensor coordinates at every embedding -/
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
structure TensorFibre (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] F] (ν : Slope F q)
    (A : Matrix W W F) (R : Matrix W W ℚ_[p]) (a : S → ℕ)
    (D₀ : S → ℤ → Submodule F (space F A)) (k : ℤ) where
  labels : Nonempty S
  K : Type u
  [fieldK : Field K]
  [embed : Algebra K F]
  [base : Algebra ℚ_[p] K]
  [finiteK : FiniteDimensional ℚ_[p] K]
  [via : IsScalarTower ℚ_[p] K F]
  L : Type u
  [fieldL : Field L]
  [extendsK : Algebra K L]
  [over : Algebra L F]
  [tower : IsScalarTower K L F]
  E : Type u
  [field : Field E]
  [coeff : Algebra ℚ_[p] E]
  [finite : FiniteDimensional ℚ_[p] E]
  [inc : Algebra E F]
  [overQ : IsScalarTower ℚ_[p] E F]
  ι : K →ₐ[ℚ_[p]] E
  f : ℕ
  residue : 0 < f
  degree : finrank ℚ_[p] K = f
  φ₀ : K ≃ₐ[ℚ_[p]] K
  order : orderOf φ₀ = f
  V : Type u
  [add : AddCommGroup V]
  [moduleV : Module K V]
  [dim : FiniteDimensional K V]
  [action : Module (K ⊗[ℚ_[p]] E) V]
  [kt : IsScalarTower K (K ⊗[ℚ_[p]] E) V]
  φ : V → V
  inj : Function.Injective φ
  plus : ∀ x y, φ (x+y) = φ x + φ y
  semilinear : ∀ (t : K) (u : E) x, φ ((t ⊗ₜ[ℚ_[p]] u) • x) =
    (φ₀ t ⊗ₜ[ℚ_[p]] u) • φ x
  coord : V →ₗ[K ⊗[ℚ_[p]] E] (W → K ⊗[ℚ_[p]] E)
  image : ∀ x, atPair ι (AlgHom.id ℚ_[p] E) ∘ coord x ∈ space E A
  nextCoord : ∀ x, coord (φ x) = advance φ₀ R k (coord x)
  J : Type u
  [fin : Fintype J]
  [mult : Nonempty J]
  τ : S × J → F ≃+* F
  isometric : ∀ i x, ν.val (τ i x) = ν.val x
  σ : S × J ≃ (E →ₐ[ℚ_[p]] F)
  extend : ∀ i x, σ i x = τ i (algebraMap E F x)
  select : ∀ i : S × J, a i.1 < f ∧
    ∀ t : K, σ i (ι ((φ₀ ^ a i.1) t)) = algebraMap K F t
  fil : ℤ → Submodule L (L ⊗[K] V)
  split : (F ⊗[L] (L ⊗[K] V)) ≃ₗ[F] slots A τ
  filtration : ∀ j x, x ∈ (fil j).baseChange F ↔ levels A τ D₀ (j-k) (split x)
  components : ∀ x i,
    (split (1 ⊗ₜ[L] (1 ⊗ₜ[K] x)) i).val =
      atPair (IsScalarTower.toAlgHom ℚ_[p] K F) (σ i) ∘ coord x

attribute [instance] TensorFibre.fieldK TensorFibre.embed TensorFibre.base TensorFibre.finiteK TensorFibre.via
  TensorFibre.fieldL TensorFibre.extendsK TensorFibre.over TensorFibre.tower TensorFibre.field TensorFibre.coeff TensorFibre.finite
  TensorFibre.inc TensorFibre.add TensorFibre.moduleV TensorFibre.dim TensorFibre.action TensorFibre.kt TensorFibre.overQ
  TensorFibre.fin TensorFibre.mult
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TakingCoordinatesOverTheChosenCoefficientExtension
section


/-! # Coordinates of the projection over the finite coefficient field -/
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

def sample : M.V →+ (Fin (Fintype.card J) → M.E) where
  toFun x := (D.coordinates *ᵥ M.z x) ∘ d.symm
  map_zero' := by rw [map_zero,mulVec_zero]; rfl
  map_add' := fun x y ↦ by rw [map_add,mulVec_add]; rfl

omit [DecidableEq W] in
theorem sample_smul (t : M.K) (u : M.E) (x : M.V) (j : Fin (Fintype.card J)) :
    M.sample D d ((t ⊗ₜ[ℚ_[p]] u) • x) j = (u * M.ι t) * M.sample D d x j := by
  change (D.coordinates *ᵥ M.z _) (d.symm j) = _
  rw [M.scalar,mulVec_smul]
  rfl

omit [DecidableEq W] in
theorem sample_image (x : M.V) (j : Fin (Fintype.card J)) :
    algebraMap M.E F (M.sample D d x j) =
      (X.L *ᵥ (algebraMap M.E F ∘ M.z x)) (d.symm j) := by
  rw [← D.down,← view_mul]
  rfl
end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheActualSubmoduleCutOutByTheCoefficientProjector
section


/-! # The fixed submodule for the coefficient action on the tensor product -/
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

variable (K p)

abbrev right : E →ₐ[ℚ_[p]] (K ⊗[ℚ_[p]] E) := Algebra.TensorProduct.includeRight

def cut : Submodule (K ⊗[ℚ_[p]] E) (W → K ⊗[ℚ_[p]] E) :=
  LinearMap.ker (((right p K).toRingHom.mapMatrix P).mulVecLin - LinearMap.id)

theorem mem (x : W → K ⊗[ℚ_[p]] E) :
    x ∈ cut p K P ↔ (right p K).toRingHom.mapMatrix P *ᵥ x = x := by
  rw [cut,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  rfl

theorem fixed (x : cut p K P) :
    (right p K).toRingHom.mapMatrix P *ᵥ x.val = x.val :=
  (mem p K P _).mp x.property

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheRescaledFrobeniusActsByTheLiftedEigenvalues
section


/-! # The residue formula is forced by the ambient Frobenius -/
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
    {a : ℕ → F} (b : Fin (Fintype.card J) → M.E)

omit [DecidableEq W] in
theorem sample_frobenius (h : Ψ * X.U = X.U * diagonal (fun i ↦ a (d i).val))
    (hb : ∀ j, algebraMap M.E F (b j) = a j.val)
    (x : M.V) (j : Fin (Fintype.card J)) :
    M.sample D d (M.φ^[M.f] x) j = b j * M.sample D d x j := by
  apply (algebraMap M.E F).injective
  rw [map_mul,hb,M.sample_image,M.sample_image,M.frobenius]
  let y := algebraMap M.E F ∘ M.z x
  have hr : X.U *ᵥ (X.L *ᵥ y) = y := by
    rw [mulVec_mulVec,X.ul]
    exact M.image x
  have e : X.L *ᵥ (Ψ *ᵥ y) =
      diagonal (fun i ↦ a (d i).val) *ᵥ (X.L *ᵥ y) := by
    calc
      _ = X.L *ᵥ (Ψ *ᵥ (X.U *ᵥ (X.L *ᵥ y))) := by rw [hr]
      _ = _ := by
        rw [mulVec_mulVec _ Ψ,h,← mulVec_mulVec,mulVec_mulVec _ X.L X.U,X.lu,one_mulVec]
  rw [e,mulVec_diagonal,d.apply_symm_apply]
end Fibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end
