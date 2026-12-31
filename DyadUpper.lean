import DyadSwap
import CoreBatch10233



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}
open Matrix
variable {k : Type v} [Field k] [CharP k 2]
    {X Y Z : M₂ k}

def U (a : k) : M₂ k := !![1,a;0,1]
def V (a : k) : M₂ k := !![1,0;a,1]
def D (a : k) : M₂ k := !![a,0;0,a⁻¹]
def J (a : k) : M₂ k := !![0,a;a⁻¹,0]

theorem inject_U : Injective (U (k:=k)) :=
  fun _ _ h ↦ congrArg (fun X : M₂ k ↦ X 0 1) h

theorem inject_D : Injective (D (k:=k)) :=
  fun _ _ h ↦ congrArg (fun X : M₂ k ↦ X 0 0) h

theorem unit_upper : U (0:k) = 1 := by
  exact matrix_ext₂ (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U])

theorem unit_diagonal : D (1:k) = 1 := by
  exact matrix_ext₂ (by simp [D]) (by simp [D]) (by simp [D]) (by simp [D])

theorem upper_add (a b : k) : U a * U b = U (a+b) := by
  apply matrix_ext₂ <;> simp [U,mul_apply,Fin.sum_univ_two,add_comm]

theorem upper_invol (a : k) : U a * U a = 1 := by
  rw [upper_add,CharTwo.add_self_eq_zero,unit_upper]

theorem lower_invol (a : k) : V a * V a = 1 := by
  apply matrix_ext₂ <;> simp [V,mul_apply,Fin.sum_univ_two,CharTwo.add_self_eq_zero]

theorem noncomm {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) : U a * V b ≠ V b * U a := by
  intro e
  have h := congrArg (fun X : M₂ k ↦ X 0 0) e
  simp [U,V,mul_apply,Fin.sum_univ_two] at h
  exact h.elim ha hb

theorem sq_eq {x y : k} (h : x^2=y^2) : x=y := by
  apply sub_eq_zero.mp
  exact sq_eq_zero_iff.mp (by
    rw [sub_sq,h,show (2:k)=0 from CharTwo.two_eq_zero,zero_mul,zero_mul,sub_zero,CharTwo.add_self_eq_zero])

theorem dual {x y : k} (e : x*y=1) : x≠0 ∧ y=x⁻¹ :=
  ⟨left_ne_zero_of_mul_eq_one e,eq_inv_of_mul_eq_one_right e⟩

theorem anti {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (d : X.det=1)
    (h : X * U a = V b * X) (h' : X * V b = U a * X) :
    ∃ z : k, z ≠ 0 ∧ X=J z ∧ z^2*b = a := by
  have e := congrArg (fun W : M₂ k ↦ W 0 1) h
  have e' := congrArg (fun W : M₂ k ↦ W 1 0) h'
  have e'' := congrArg (fun W : M₂ k ↦ W 1 1) h
  simp [mul_apply,Fin.sum_univ_two,U,V,ha,hb] at e e' e''
  rw [det_fin_two,e,e',zero_mul,zero_sub,CharTwo.neg_eq] at d
  obtain ⟨ne,u⟩ := dual d
  refine ⟨X 0 1,ne,matrix_ext₂ e rfl u e',?_⟩
  rw [sq,mul_assoc,mul_comm (X 0 1) b,← e'',← mul_assoc,d,one_mul]

theorem anti_mul {a b : k} : J a * J b = D (a/b) := by
  apply matrix_ext₂ <;> simp [mul_apply,Fin.sum_univ_two,J,D,div_eq_mul_inv,mul_comm]

theorem diag_upper {a : k} (ha : a ≠ 0) (b : k) : D a * U b = U (a^2*b)*D a := by
  apply matrix_ext₂ <;> simp [mul_apply,Fin.sum_univ_two,D,U]
  rw [sq,mul_right_comm (a*a),mul_assoc a a,mul_inv_cancel₀ ha,mul_one]

theorem diag_anti (a b : k) : J a * D b = D b⁻¹ * J a := by
  apply matrix_ext₂ <;> simp [mul_apply,Fin.sum_univ_two,D,J,mul_comm]

theorem diag_inv {a : k} (h : a ≠ 0) : D a * D a⁻¹ = 1 := by
  apply matrix_ext₂ <;> simp [mul_apply,Fin.sum_univ_two,D,h]

theorem upper_comm {a : k} (ha : a ≠ 0) (d : X.det=1) :
    U a * X = X * U a ↔ ∃ b : k, X=U b := by
  constructor
  · intro h
    have e := congrArg (fun W : M₂ k ↦ W 0 0) h
    have e' := congrArg (fun W : M₂ k ↦ W 0 1) h
    simp [mul_apply,Fin.sum_univ_two,U,ha] at e e'
    have t : X 0 0 = X 1 1 := mul_left_cancel₀ ha (by
      rw [mul_comm a (X 0 0)];linear_combination -e')
    rw [det_fin_two,e,mul_zero,sub_zero,t] at d
    have q := sq_eq (show X 1 1^2=(1:k)^2 from (sq _).trans (d.trans (one_pow _).symm))
    exact ⟨X 0 1, matrix_ext₂ (t.trans q) rfl e q⟩
  · rintro ⟨b,rfl⟩
    rw [upper_add,upper_add,add_comm]

end BUFM.Dwork.Pencils.Dyad
end

