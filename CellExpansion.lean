import CoreBatch00619



/-! # A finite family of representatives supplies a tensor of functions -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Iterated
open Module LinearMap
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000
set_option linter.unusedSectionVars false
variable {I : Type u} [Fintype I] {F : Type u} [Field F]
  {V W : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
variable {G C : I → Type u}
open PiTensorProduct

def point (F : Type u) [Field F] (V : I → Type u) [∀ i, AddCommGroup (V i)]
    [∀ i, Module F (V i)] (G : I → Type u) (i : I) (g : G i) : (G i → V i) →ₗ[F] V i :=
  LinearMap.proj g

def sample (x : ⨂[F] i, (G i → V i)) (g : ∀ i, G i) :=
  PiTensorProduct.map (fun i ↦ point F V G i (g i)) x

theorem sample_value (x : ⨂[F] i, (G i → V i)) (g : ∀ i, G i) (l : ∀ i, V i →ₗ[F] F) :
    value l (sample x g) =
      value (fun i ↦ (l i).comp (point F V G i (g i))) x := value_map _ _ _

theorem tensor_vanish (f : ∀ i, V i →ₗ[F] W i) (i : I) (h : f i = 0)
    (x : ⨂[F] i, V i) : PiTensorProduct.map f x = 0 := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    rw [map_smul,PiTensorProduct.map_tprod,
      MultilinearMap.map_coord_zero _ i (by rw [h];rfl),smul_zero]
  | add a b ha hb => rw [map_add,ha,hb,add_zero]

variable [∀ i, Fintype (C i)] (c : ∀ i, G i → C i) (A : ∀ i, G i → Module.End F (V i))

def oneCell (i : I) (b : C i) : V i →ₗ[F] (G i → V i) :=
  LinearMap.pi fun g ↦ if c i g = b then A i g else 0

theorem sample_cell (b : ∀ i, C i) (x : ⨂[F] i, V i) (g : ∀ i, G i) :
    sample (PiTensorProduct.map (fun i ↦ oneCell c A i (b i)) x) g =
     if (fun i ↦ c i (g i)) = b then PiTensorProduct.map (fun i ↦ A i (g i)) x else 0 := by
  let T := fun i ↦ (point F V G i (g i)).comp (oneCell c A i (b i))
  change (PiTensorProduct.map (fun i ↦ point F V G i (g i)) ∘ₗ
    PiTensorProduct.map (fun i ↦ oneCell c A i (b i))) x = _
  rw [← PiTensorProduct.map_comp]
  have ht (i : I) : T i = if c i (g i) = b i then A i (g i) else 0 := by
    apply LinearMap.ext
    intro v
    rfl
  by_cases h : (fun i ↦ c i (g i)) = b
  · rw [if_pos h]
    have e : T = fun i ↦ A i (g i) := funext fun i ↦ (ht i).trans (if_pos (congrFun h i))
    exact congrArg (fun f ↦ PiTensorProduct.map f x) e
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact tensor_vanish T i ((ht i).trans (if_neg hi)) x

theorem from_cells (r : ∀ i, C i → G i) (f : (∀ i, G i) → ⨂[F] i, V i)
    (hf : ∀ g : ∀ i, G i, f g =
      PiTensorProduct.map (fun i ↦ A i (g i)) (f fun i ↦ r i (c i (g i)))) :
    ∃ x : ⨂[F] i, (G i → V i), ∀ g, sample x g = f g := by
  refine ⟨∑ b : ∀ i, C i,
    PiTensorProduct.map (fun i ↦ oneCell c A i (b i)) (f fun i ↦ r i (b i)),?_⟩
  intro g
  unfold sample
  rw [map_sum,Finset.sum_eq_single (fun i ↦ c i (g i))]
  · exact (sample_cell c A _ _ g).trans ((if_pos rfl).trans (hf g).symm)
  · intro b _ hb
    exact (sample_cell c A b _ g).trans (if_neg (Ne.symm hb))
  · simp

end BUFM.Jacquet.Parabolic.Iterated
end
