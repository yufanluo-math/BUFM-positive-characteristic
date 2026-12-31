import CoreBatch10007
import CoreBatch00464
import CoreBatch00500
import CoreBatch00312
import CoreBatch00425
import CoreBatch00504


-- Positive.SeparatingTheNormalizedModulusAndTheDeterminantPowers
section


/-! # The modulus factor and the individual determinant powers -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped Multiplicative
variable (a : I → ℕ) (s : I → ℤ) (m : I → ℤ)


variable {F : Type u} [Field F] (μ : Multiplicative ℤ →* Fˣ)

theorem normalized_factorization :
    (μ (Multiplicative.ofAdd (normalizedDegree a 0 m))).val *
        (∏ i, (μ (Multiplicative.ofAdd (s i * m i))).val) =
      (μ (Multiplicative.ofAdd (normalizedDegree a s m))).val := by
  let q := (Units.coeHom F).comp μ
  have hz : normalizedDegree a 0 m = modulusDegree a m := by
    simp [normalizedDegree]
  rw [hz]
  change q (Multiplicative.ofAdd (modulusDegree a m)) *
    (∏ i, q (Multiplicative.ofAdd (s i * m i))) = q _
  rw [← map_prod q,← ofAdd_sum,← map_mul]
  rfl

theorem factor_on_blocks (d : Blocks ι D) (v : P.Valuation) (g : d.group P) :
    (μ (d.normalize P v 0 g)).val *
        (∏ i, (μ (Multiplicative.ofAdd
          (s i * v.order (GeneralLinearGroup.det (d.project P i g))))).val) =
      (μ (d.normalize P v s g)).val :=
  normalized_factorization (fun i ↦ Fintype.card (D i)) s (d.valDet P v g) μ

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheNormalizedTensorIntertwinerForBlockDeterminantTwists
section



/-! # Conjugacy of normalized tensor actions before and after factoring the twists -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped Multiplicative
open scoped TensorProduct
variable {F : Type u} [Field F] (d : Blocks ι D) (v : P.Valuation) (μ : Multiplicative ℤ →* Fˣ)
    {C T : ∀ i, CompactModule F (P.hyp (D i))}

theorem move_twists (s : I → ℤ)
    (r : ∀ i, GL (D i) P.F →* Module.End F (C i).space)
    (t : ∀ i, GL (D i) P.F →* Module.End F (T i).space)
    (e : ∀ i, (C i).space ≃ₗ[F] (T i).space)
    (h : ∀ i g x, e i (r i g x) =
      (μ (Multiplicative.ofAdd (s i * v.order (GeneralLinearGroup.det g)))).val • t i g (e i x))
    (g : d.group P) (x : ⨂[F] i, (C i).space) :
    PiTensorProduct.congr e (d.tensor C r (d.normalize P v 0) μ g x) =
      d.tensor T t (d.normalize P v s) μ g (PiTensorProduct.congr e x) := by
  let a := fun i ↦ (μ (Multiplicative.ofAdd
    (s i * v.order (GeneralLinearGroup.det (d.project P i g))))).val
  let r₀ := fun i ↦ r i (d.project P i g)
  let t₀ := fun i ↦ t i (d.project P i g)
  change PiTensorProduct.congr e ((μ (d.normalize P v 0 g)).val • PiTensorProduct.map r₀ x) =
    (μ (d.normalize P v s g)).val • PiTensorProduct.map t₀ (PiTensorProduct.congr e x)
  rw [map_smul,move_scalar_factors e r₀ t₀ a (fun i ↦ h i _),smul_smul]
  exact congrArg (· • PiTensorProduct.map t₀ (PiTensorProduct.congr e x))
    (factor_on_blocks s μ d v g)

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheProjectionAndModulusOfASingleParabolicBlock
section




/-! # One block gives the entire group and a trivial modulus -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}


namespace Blocks
open scoped TensorProduct Multiplicative
open PositiveBG.ChangeBasis
variable {κ : Type u} [LinearOrder κ] [Fintype κ] [Subsingleton I]
    {F : Type u} [Field F]

variable (d : Blocks ι (fun _ : I ↦ κ))

def loneBasis (i : I) : ι ≃ κ where
  toFun a := (d.e a).2
  invFun b := d.e.symm ⟨i,b⟩
  left_inv a := by
    dsimp only
    apply d.e.injective
    rw [Equiv.apply_symm_apply]
    obtain ⟨j,b⟩ := d.e a
    rw [Subsingleton.elim j i]
  right_inv b := by dsimp only; rw [Equiv.apply_symm_apply]

omit [Fintype I] [Fintype κ] [LinearOrder κ] in
theorem full (P : Panel.Place.{u}) (g : GL ι P.F) : g ∈ d.group P := by
  intro a b h
  exact (lt_irrefl _ (show d.tag a < d.tag a by simpa only [Subsingleton.elim (d.tag b) (d.tag a)] using h)).elim

theorem wholeProjection (i : I) (g : GL ι P.F) :
    d.project P i ⟨g,d.full P g⟩ = gl (d.loneBasis i) P.F g := by
  apply Units.ext
  rfl

theorem trivial_modulus (v : P.Valuation) (g : d.group P) :
    d.normalize P v 0 g = 1 := by
  have hl : ∀ i j : I, ¬ i < j := fun i j ↦ (Subsingleton.elim i j) ▸ lt_irrefl _
  change Multiplicative.ofAdd (normalizedDegree _ 0 _) = _
  simp [normalizedDegree,modulusDegree,hl]

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheActionOnTheTensorProductOfOneFactor
section


/-! # Equivariance of evaluation at the sole tensor factor -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}


namespace Blocks
open scoped TensorProduct Multiplicative
open PositiveBG.ChangeBasis
variable {κ : Type u} [LinearOrder κ] [Fintype κ] [Subsingleton I]
    {F : Type u} [Field F]

omit [Fintype I] [LinearOrder I] in
theorem one_tensor {V : Type u} [AddCommGroup V] [Module F V] (i : I)
    (f : I → Module.End F V) (x : ⨂[F] _ : I, V) :
    PiTensorProduct.subsingletonEquiv i (PiTensorProduct.map f x) =
      f i (PiTensorProduct.subsingletonEquiv i x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod a t =>
    simp only [map_smul,PiTensorProduct.map_tprod,PiTensorProduct.subsingletonEquiv_apply_tprod]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem single_tensor (d : Blocks ι (fun _ : I ↦ κ)) (i : I)
    (C : CompactModule F (P.hyp κ)) (r : GL κ P.F →* Module.End F C.space)
    (v : P.Valuation) (s : Multiplicative ℤ →* Fˣ)
    (g : GL ι P.F) (x : ⨂[F] _ : I, C.space) :
    PiTensorProduct.subsingletonEquiv i
      (d.tensor (P:=P) (fun _ ↦ C) (fun _ ↦ r) (d.normalize P v 0) s ⟨g,d.full P g⟩ x) =
      r (gl (d.loneBasis i) P.F g) (PiTensorProduct.subsingletonEquiv i x) := by
  simp only [tensor,MonoidHom.coe_mk,OneHom.coe_mk,trivial_modulus,map_one,Units.val_one,one_smul]
  rw [one_tensor]
  rw [d.wholeProjection]

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.AnIrreducibleSubquotientOfSingleFactorInductionInAnyBasis
section




/-! # The single-factor induction test is precisely independence of the chosen coordinates -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}


namespace Blocks
open scoped TensorProduct Multiplicative
open PositiveBG.ChangeBasis
variable {κ : Type u} [LinearOrder κ] [Fintype κ] [Subsingleton I]
    {F : Type u} [Field F]

open SingleBlock
variable [TopologicalSpace P.F] [IsTopologicalRing P.F]

theorem lone_equivalence {W : Type u} [AddCommGroup W] [Module F W] [Nontrivial W]
    (d : Blocks ι (fun _ : I ↦ κ)) (i : I) (e : ι ≃ κ)
    (C : CompactModule F (P.hyp κ)) (r : GL κ P.F →* Module.End F C.space)
    (v : P.Valuation) (s : Multiplicative ℤ →* Fˣ) (t : GL ι P.F →* Module.End F W)
    (simple : ∀ X : Submodule F C.space, (∀ g, ∀ x ∈ X, r g x ∈ X) → X = ⊥ ∨ X = ⊤)
    (X : Submodule F (smoothVectors (d.tensor (P:=P) (fun _ ↦ C) (fun _ ↦ r)
      (d.normalize P v 0) s)))
    (h : Preserved (translate (d.tensor (P:=P) (fun _ ↦ C) (fun _ ↦ r)
      (d.normalize P v 0) s)) X)
    (p : X →ₗ[F] W) (hp : Function.Surjective p)
    (a : ∀ g x, p (h.subaction g x) = t g (p x)) :
    ∃ f : W ≃ₗ[F] C.space, ∀ g x, f (t g x) = r (gl e P.F g) (f x) := by
  let A : (⨂[F] _ : I, C.space) ≃ₗ[F] C.space := PiTensorProduct.subsingletonEquiv i
  refine Exists.elim (SingleBlock.compare (F:=F) (U:=↥X) (V:=C.space) (W:=W)
    (r:=r) (s:=t) (gl (d.loneBasis i) P.F) h.subaction simple
    (A.toLinearMap.comp (SingleBlock.evaluate X)) (A.injective.comp (SingleBlock.injective (d.full P) X))
    ?_ p hp a) (fun f hf ↦ otherBasis (d.loneBasis i) e t r f hf)
  intro g x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,SingleBlock.act h g (d.full P g)]
  exact single_tensor d i C r v s g (SingleBlock.evaluate X x)

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheModulusCharacterIsTrivialOnScalarMatrices
section



/-! # The modulus is one on all scalar matrices, in every block type -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

variable (d : Blocks ι D) (v : P.Valuation)

theorem scalar_determinant (ι : Type u) [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] (x : Fˣ) :
    GeneralLinearGroup.det (scalarElement ι F x) = x ^ Fintype.card ι := by
  apply Units.ext
  change (Matrix.scalar ι x.val).det = _
  rw [Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,Units.val_pow_eq_pow_val]

theorem ord_scalar_block (x : P.Fˣ) (i : I) :
    d.valDet P v ⟨_,d.scalar_group x⟩ i = (Fintype.card (D i) : ℤ) * v.order x := by
  have ho (a : ℕ) : v.order (x^a) = a * v.order x := by
    induction a with
    | zero => rw [pow_zero,v.toDiscrete.one,Nat.cast_zero,zero_mul]
    | succ a ih => rw [pow_succ,v.mul,ih,Nat.cast_succ,add_mul,one_mul]
  rw [valDet,d.scalar_project,scalar_determinant,ho]

theorem scalar_modulus (x : P.Fˣ) :
    d.normalize P v 0 ⟨_,d.scalar_group x⟩ = 1 := by
  let g : d.group P := ⟨_,d.scalar_group x⟩
  have hm : modulusDegree (fun i ↦ Fintype.card (D i)) (d.valDet P v g) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    simp only [g,d.ord_scalar_block]
    split
    · ring
    · rfl
  change Multiplicative.ofAdd (normalizedDegree _ 0 (d.valDet P v g)) = 1
  simp [normalizedDegree,hm]

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheProductOfTheCentralCharactersOnTheInducingTensor
section



/-! # The product of the block central characters acts on the normalized inducing module -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

open scoped TensorProduct Multiplicative
variable (d : Blocks ι D) {F : Type u} [Field F]

omit [LinearOrder I] in
theorem product_on_tensor {M : I → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (r : ∀ i, Module.End F (M i)) (a : I → F) (ha : ∀ i y, r i y = a i • y)
    (x : ⨂[F] i, M i) : PiTensorProduct.map r x = (∏ i, a i) • x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod b t =>
    rw [map_smul,PiTensorProduct.map_tprod]
    simp only [ha]
    rw [MultilinearMap.map_smul_univ,smul_comm]
  | add y z hy hz => rw [map_add,hy,hz,smul_add]

theorem product_on_blocks (C : ∀ i, CompactModule F (P.hyp (D i)))
    (r : ∀ i, GL (D i) P.F →* Module.End F (C i).space)
    (v : P.Valuation) (scale : Multiplicative ℤ →* Fˣ) (z : P.Fˣ)
    (a : I → F) (ha : ∀ i y, r i (scalarElement (D i) P.F z) y = a i • y)
    (x : ⨂[F] i, (C i).space) :
    d.tensor C r (d.normalize P v 0) scale ⟨_,d.scalar_group z⟩ x =
      (∏ i, a i) • x := by
  simp only [tensor,MonoidHom.coe_mk,OneHom.coe_mk,d.scalar_modulus,map_one,Units.val_one,
    one_smul,d.scalar_project]
  exact product_on_tensor _ _ ha x

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.ExtractingScalarMultipliersFromMapsOfAllTensorFactors
section



/-! # Extracting one scalar multiplier from each morphism of tensor factors -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

open scoped TensorProduct Multiplicative
variable (d : Blocks ι D)

variable {F : Type u} [Field F] {M N : I → Type u}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module F (N i)]

omit [LinearOrder I] in
theorem scalar_maps (a : I → F) (f : ∀ i, M i →ₗ[F] N i) (x : ⨂[F] i, M i) :
    PiTensorProduct.map (fun i ↦ a i • f i) x =
      (∏ i, a i) • PiTensorProduct.map f x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod b t =>
    rw [map_smul,PiTensorProduct.map_tprod,map_smul,PiTensorProduct.map_tprod]
    simp only [LinearMap.smul_apply]
    rw [MultilinearMap.map_smul_univ,smul_comm]
  | add y z hy hz => rw [map_add,hy,hz,map_add,smul_add]

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TensorProductsOfInjectiveIntertwinersOnTheOrderedBlocks
section


/-! # Tensoring a family of injective intertwining maps -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

open scoped TensorProduct Multiplicative
variable (d : Blocks ι D)

variable {F : Type u} [Field F] {M N : I → Type u}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module F (N i)]

omit [LinearOrder I] [Fintype I] in
theorem injective_tensor (f : ∀ i, M i →ₗ[F] N i) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (PiTensorProduct.map f) := by
  choose g hg using fun i ↦ LinearMap.exists_leftInverse_of_injective (f i)
    (LinearMap.ker_eq_bot.mpr (hf i))
  have he : (PiTensorProduct.map g).comp (PiTensorProduct.map f) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    have ha : (fun i ↦ (g i).comp (f i)) = fun i ↦ (LinearMap.id : Module.End F (M i)) := by
      funext i
      exact hg i
    rw [ha,PiTensorProduct.map_id]
  exact Function.LeftInverse.injective (g:=PiTensorProduct.map g) fun x ↦ LinearMap.congr_fun he x

omit [LinearOrder I] [Fintype I] in
theorem tensor_intertwining (f : ∀ i, M i →ₗ[F] N i) (r : ∀ i, Module.End F (M i))
    (s : ∀ i, Module.End F (N i)) (h : ∀ i x, f i (r i x) = s i (f i x)) (x : ⨂[F] i, M i) :
    PiTensorProduct.map f (PiTensorProduct.map r x) =
      PiTensorProduct.map s (PiTensorProduct.map f x) := by
  have he : (fun i ↦ (f i).comp (r i)) = fun i ↦ (s i).comp (f i) :=
    funext fun i ↦ LinearMap.ext (h i)
  change ((PiTensorProduct.map f).comp (PiTensorProduct.map r)) x =
    ((PiTensorProduct.map s).comp (PiTensorProduct.map f)) x
  rw [← PiTensorProduct.map_comp,he,PiTensorProduct.map_comp]

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheNormalizedTensorActsTriviallyOnTheUnipotentRadical
section




/-! # Triviality of the normalized tensor on the simultaneous kernel of the block projections -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

open scoped TensorProduct Multiplicative
variable (d : Blocks ι D) (g : d.unipotentPart P)

theorem normalize_radical (v : P.Valuation) (s : I → ℤ) :
    d.normalize P v s ⟨g.val,d.contained P g.prop⟩ = 1 := by
  have he : d.valDet P v ⟨g.val,d.contained P g.prop⟩ = 0 := by
    apply funext
    intro i
    rw [valDet,d.identity_blocks]
    simpa only [valDet,map_one] using d.valDet_one P v i
  change Multiplicative.ofAdd (normalizedDegree _ s (d.valDet P v _)) = 1
  rw [he,normalized_zero]
  rfl

theorem tensor_radical {F : Type u} [Field F] (C : ∀ i, CompactModule F (P.hyp (D i)))
    (r : ∀ i, GL (D i) P.F →* Module.End F (C i).space)
    (v : P.Valuation) (s : I → ℤ) (scale : Multiplicative ℤ →* Fˣ) :
    d.tensor C r (d.normalize P v s) scale ⟨g.val,d.contained P g.prop⟩ = 1 := by
  change (scale (d.normalize P v s _)).val • PiTensorProduct.map (fun i ↦
    r i (d.project P i ⟨g.val,d.contained P g.prop⟩)) = 1
  simp only [d.normalize_radical,d.identity_blocks,map_one,Units.val_one,
    one_smul,PiTensorProduct.map_one]

end Blocks
end BUFM.Jacquet.Parabolic

end
end
