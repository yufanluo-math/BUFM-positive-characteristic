import KTHermEval
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.DefiniteForm
open scoped Classical
open Function
universe u v w

open Module Matrix
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {A X₁ Y₁ : Matrix ι ι K}

open BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
variable {σ : K ≃+* K} {g : GL ι K}

variable {x y z : ι → K} {i j : ι} {S : Finset ι}

def Gram (σ : K ≃+* K) (P A : Matrix ι ι K) := adj σ P * A * P

lemma starred_mul (P : Matrix ι ι K) (x : ι → K) :
    (fun i ↦ σ ((P *ᵥ x) i)) = (fun i ↦ σ (x i)) ᵥ* (adj σ P) := by
  funext i
  simp only [Matrix.mulVec,Matrix.vecMul,dotProduct,map_sum,map_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

lemma gram_eval (P : Matrix ι ι K) :
    eval σ (Gram σ P A) x y = eval σ A (P *ᵥ x) (P *ᵥ y) := by
  rw [eval,eval,starred_mul,← Matrix.dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Gram]

lemma gram_entry (P : Matrix ι ι K) (i j : ι) :
    Gram σ P A i j = eval σ A (P.col i) (P.col j) := by
  rw [← eval_entry (σ:=σ) (A:=Gram σ P A) i j,gram_eval,coord,coord,mulVec_single_one,mulVec_single_one]
  rfl

lemma gram_comp (P Q : Matrix ι ι K) :
    Gram σ (P * Q) A = Gram σ Q (Gram σ P A) := by
  simp only [Gram,adj_mul,mul_assoc]

lemma positive_gram (hσ : Involutive σ) (h : Positive σ A) (P : GL ι K) :
    Positive σ (Gram σ P.val A) := by
  constructor
  · rw [Gram,adj_mul,adj_mul,adj_adj hσ,h.1,mul_assoc]
  intro x hx e
  rw [gram_eval]
  apply h.2
  intro he
  have hh := congrArg ((P⁻¹).val.mulVec) he
  rw [mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec,mulVec_zero] at hh
  exact hx hh

lemma adj_det (P : Matrix ι ι K) : (adj σ P).det = σ P.det := by
  rw [← P.det_transpose,show σ Pᵀ.det = σ.toRingHom Pᵀ.det from rfl,RingHom.map_det]
  rfl

lemma discriminant_gram (h : Discriminant σ A) (P : Matrix ι ι K) :
    Discriminant σ (Gram σ P A) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a * P.det,?_⟩
  rw [Gram,Matrix.det_mul,Matrix.det_mul,adj_det,ha,map_mul]
  ring

#print axioms discriminant_gram
end BUFM.Jacquet.Transpose.DefiniteForm
end
