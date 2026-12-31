import BlkOver



/-! # Jets of matrix arcs -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

def layer (k : Type u) [Field k] (n : ℕ) : Ideal (PS k) :=
  Ideal.span ({PowerSeries.X ^ n} : Set (PS k))

abbrev proj (k : Type u) [Field k] (n : ℕ) := Ideal.Quotient.mk (layer k n)
abbrev red : GL ι (PS k) →* GL ι k := gl (zeroAt k).toRingHom
abbrev q (n : ℕ) := gl (ι:=ι) (proj k n)

def term (n : ℕ) (A : GL ι (PS k)) : Matrix ι ι k :=
  Matrix.of fun i j ↦ coeff k n (A.val i j)

theorem term_ij (A : GL ι (PS k)) (n : ℕ) (i j : ι) :
    term n A i j = coeff k n (A.val i j) := rfl

theorem term_zero (A : GL ι (PS k)) : term 0 A = (red A).val := by
  ext i j
  exact coeff_zero_eq_constantCoeff_apply _

theorem proj_eq {f g : PS k} : proj k n f = proj k n g ↔
    ∀ m < n, coeff k m f = coeff k m g := by
  rw [Ideal.Quotient.eq,layer,Ideal.mem_span_singleton,X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero]

theorem q_eq : q n A = q n B ↔ ∀ m < n, term m A = term m B := by
  constructor
  · intro h m hm
    ext i j
    exact (proj_eq.mp (congrArg (fun Z ↦ Z.val i j) h)) m hm
  intro h
  apply Units.ext
  ext i j
  exact proj_eq.mpr fun m hm ↦ congrArg (fun Z : Matrix ι ι k ↦ Z i j) (h m hm)

theorem red_eq (hn : 0 < n) (h : q n A = q n B) : red A = red B := by
  have hh := q_eq.mp h 0 hn
  rw [term_zero,term_zero] at hh
  exact Units.ext hh

theorem q_one : q 1 A = q 1 B ↔ red A = red B := by
  refine ⟨red_eq Nat.one_pos,fun h ↦ q_eq.mpr ?_⟩
  intro m hm
  rw [show m = 0 by omega,term_zero,term_zero,h]

theorem q_succ : q (n+1) A = q (n+1) B ↔ q n A = q n B ∧ term n A = term n B := by
  simp only [q_eq]
  exact ⟨fun h ↦ ⟨fun m hm ↦ h m (Nat.lt_succ_of_lt hm),h n n.lt_succ_self⟩,
    fun ⟨h,e⟩ m hm ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm)).elim (h m) (fun u ↦ u.symm ▸ e)⟩

@[simp] theorem red_base (P : GL ι k) : red (base (PS k) P) = P := specialize _ _

end Jet


end BUFM.SingleBlock.Direct
end
