import CoreBatch00615
import GKPlace
import CoreBatch10916


-- JMSeparatedCurves
section



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
def MD (A : ℂ → Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) :=
  ∀ i j, HasDerivAt (fun z ↦ A z i j) (B i j) x

theorem MD.mul {A B : ℂ → Matrix (Fin n) (Fin n) ℂ} {x : ℂ}
    (ha : MD A N x) (hb : MD B M x) :
    MD (fun z ↦ A z * B z) (N * B x + A x * M) x := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.sum fun k _ ↦ (ha i k).mul (hb k j)

theorem MD.cancel {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (ha : ∀ x, MD (fun z ↦ A (x+z)) 0 0) (z : ℂ) : A z = A 0 := by
  ext i j
  have hd (x : ℂ) : HasDerivAt (fun t ↦ A t i j) 0 x := by
    have h := (ha x i j).comp_of_eq x ((hasDerivAt_id' x).sub_const x) (sub_self x).symm
    simpa [Function.comp_def] using h
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt) (fun x ↦ (hd x).deriv) z 0

theorem upper_zero' : upper 0 = 1 := by
  simpa using upper_nat 0

theorem upper_neg' (z : ℂ) : upper (-z) = (upper z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← upper_sum,add_neg_cancel,upper_zero'])
end BUFM.PositiveBG.DeligneSL
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
theorem MD.constant (M : Matrix (Fin n) (Fin n) ℂ) : MD (fun _ ↦ M) 0 0 :=
  fun _ _ ↦ hasDerivAt_const _ _

theorem upper_from_nilpotent
    (hφ : Differential φ N) (hψ : Differential ψ M)
    (he : N * S.val = S.val * M) (x : ℂ) :
    factor φ (upper x) * S = S * factor ψ (upper x) := by
  let A := fun z ↦ (factor φ (upper z)).val
  let B := fun z : ℂ ↦ (factor ψ (upper (-z))).val
  have ha : MD A N 0 := hφ
  have hb : MD B (-M) 0 := by
    intro i j
    have h := (hψ i j).comp_of_eq 0 (hasDerivAt_id' (0:ℂ)).neg neg_zero.symm
    simpa [B,Function.comp_def,factor] using h
  have ha0 : A 0 = 1 := by simp [A,upper_zero']
  have hb0 : B 0 = 1 := by simp [B,upper_zero']
  have h0 : MD (fun z ↦ A z * S.val * B z) 0 0 := by
    simpa only [Matrix.zero_mul, Matrix.mul_zero, add_zero, ha0,hb0, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_neg,he,add_neg_cancel] using
      (ha.mul (MD.constant S.val)).mul hb
  have h : ∀ z, MD (fun t ↦ A (z+t) * S.val * B (z+t)) 0 0 := by
    intro z
    have ae (t) : A (z+t) = A z * A t := by simp only [A,upper_sum,map_mul,Units.val_mul]
    have be (t) : B (z+t) = B t * B z := by
      simp only [B,neg_add_rev,upper_sum,map_mul,Units.val_mul]
    simp only [ae,be,Matrix.mul_assoc]
    simpa only [Matrix.zero_mul,Matrix.mul_zero,add_zero,Matrix.mul_assoc] using
      ((MD.constant (A z)).mul h0).mul (MD.constant (B z))
  have hx := MD.cancel (A:=fun z ↦ A z * S.val * B z) h x
  rw [ha0,hb0,Matrix.one_mul,Matrix.mul_one] at hx
  apply mul_inv_eq_iff_eq_mul.mp
  apply Units.ext
  simp only [B,upper_neg',map_inv] at hx
  exact hx
end BUFM.PositiveBG.DeligneSL
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
/-- Finite sums of separated functions. Only the first variable varies
continuously, and no uniform estimate is required of the second variable. -/
inductive SplitCurve : (ℂ → ℕ → ℂ) → Prop
| pure (u : ℂ → ℂ) (a : ℕ → ℂ) (h : Continuous u) : SplitCurve (fun z k ↦ u z * a k)
| add {f g} (hf : SplitCurve f) (hg : SplitCurve g) : SplitCurve (fun z k ↦ f z k + g z k)

namespace SplitCurve
variable {U V : ℂ → ℕ → ℂ}

theorem left (u : ℂ → ℂ) (h : Continuous u) : SplitCurve (fun z _ ↦ u z) := by
  simpa using pure u (fun _ ↦ 1) h

theorem right (a : ℕ → ℂ) : SplitCurve (fun _ k ↦ a k) := by
  simpa using pure (fun _ ↦ 1) a continuous_const

theorem mul (hU : SplitCurve U) (hV : SplitCurve V) :
    SplitCurve (fun z k ↦ U z k * V z k) := by
  induction hU with
  | pure u a hu =>
    induction hV with
    | pure v b hv =>
      simp_rw [mul_mul_mul_comm (u _) (a _)]
      exact pure _ _ (hu.mul hv)
    | add _ _ ih jh =>
      simp only [mul_add]
      exact add ih jh
  | add _ _ ih jh =>
    simp only [add_mul]
    exact add ih jh

theorem neg (hU : SplitCurve U) : SplitCurve (fun z k ↦ -U z k) := by
  simpa using (right (fun _ ↦ (-1:ℂ))).mul hU

theorem sum {ι : Type*} (t : Finset ι) (u : ι → ℂ → ℕ → ℂ)
    (h : ∀ i, SplitCurve (u i)) : SplitCurve (fun z k ↦ ∑ i ∈ t, u i z k) := by
  induction t using Finset.induction_on with
  | empty => simpa using right (fun _ ↦ 0)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i) ih

theorem continuous_image (hU : SplitCurve U) (L : (ℕ → ℂ) →ₗ[ℂ] ℂ) :
    Continuous (fun z ↦ L (U z)) := by
  induction hU with
  | pure u a hu =>
    change Continuous (fun z ↦ L (u z • a))
    simp only [map_smul,smul_eq_mul]
    exact hu.mul continuous_const
  | @add f g _ _ ih jh =>
    change Continuous (fun z ↦ L (f z + g z))
    simp only [map_add]
    exact ih.add jh

theorem at_zero (hU : SplitCurve U) {D : Submodule ℂ (ℕ → ℂ)}
    (h : ∀ z ≠ 0, U z ∈ D) : U 0 ∈ D := by
  by_contra hc
  obtain ⟨L,hL,he⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hc inferInstance
  have eq : (fun z ↦ L (U z)) = fun _ ↦ 0 := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℂ))
      (hU.continuous_image L) continuous_const
    intro z hz
    have hh : L (U z) ∈ D.map L := ⟨_,h z hz,rfl⟩
    rwa [he,Submodule.mem_bot] at hh
  exact hL (congrFun eq 0)
end SplitCurve
end BUFM.PositiveBG.DeligneSL
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def entryLine (i j : Fin n) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → Sq n) where
  toFun a k := Matrix.of (fun b c ↦ if j = c then (if i = b then a k else 0) else 0)
  map_add' a b := by
    funext k; ext s t; simp; split_ifs <;> simp
  map_smul' c a := by
    funext k; ext s t; simp

def SplitEntries (U : ℂ → ℕ → Sq n) : Prop :=
  ∀ i j, SplitCurve (fun z k ↦ U z k i j)

namespace SplitEntries
variable {A B : ℂ → ℕ → Sq n}

theorem const (T : Sq n) : SplitEntries (fun _ _ ↦ T) :=
  fun _ _ ↦ SplitCurve.right _

theorem mul (ha : SplitEntries A) (hb : SplitEntries B) :
    SplitEntries (fun z k ↦ A z k * B z k) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact SplitCurve.sum _ (fun l z k ↦ A z k i l * B z k l j) fun l ↦ (ha _ _).mul (hb _ _)

theorem at_zero (ha : SplitEntries A) {D : Submodule ℂ (ℕ → Sq n)}
    (h : ∀ z ≠ 0, A z ∈ D) : A 0 ∈ D := by
  by_contra hc
  obtain ⟨L,hL,he⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hc inferInstance
  have hu : Continuous (fun z ↦ L (A z)) := by
    have eq (z : ℂ) : A z = ∑ i, ∑ j, entryLine i j (fun k ↦ A z k i j) := by
      funext k; ext i j
      simp [Finset.sum_apply,Matrix.sum_apply,entryLine]
    have eq' : (fun z ↦ L (A z)) =
        fun z ↦ ∑ i, ∑ j, (L.comp (entryLine i j)) (fun k ↦ A z k i j) := by
      funext z
      exact (congrArg L (eq z)).trans (by simp [map_sum])
    rw [eq']
    exact continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun j _ ↦
      (ha i j).continuous_image (L.comp (entryLine i j))
  have eq : (fun z ↦ L (A z)) = fun _ ↦ 0 := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℂ)) hu continuous_const
    intro z hz
    have hh : L (A z) ∈ D.map L := ⟨_,h z hz,rfl⟩
    rwa [he,Submodule.mem_bot] at hh
  exact hL (congrFun eq 0)
end SplitEntries
end BUFM.PositiveBG.DeligneSL
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
theorem regular.curve (h : regular f) {A : ℂ → ℕ → Two}
    (ha : SplitEntries (fun z k ↦ (A z k).val)) :
    SplitEntries (fun z k ↦ (f (A z k)).val) := by
  intro i j
  obtain ⟨p,hp⟩ := h i j
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact SplitCurve.right _
  | add p q ih jh =>
    simp only [map_add]
    exact ih.add jh
  | mul_X p k ih =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact ih.mul (ha k.1 k.2)

theorem regular.seq (h : regular f) {A : ℕ → Two} {b : Two}
    (ha : Tendsto (fun k ↦ (A k).val) atTop (𝓝 b.val)) :
    Tendsto (fun k ↦ (f (A k)).val) atTop (𝓝 (f b).val) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨p,hp⟩ := h i j
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact tendsto_const_nhds
  | add p q ih jh =>
    simp only [map_add]
    exact ih.add jh
  | mul_X p k ih =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact ih.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ha k.1) k.2)
end BUFM.PositiveBG.DeligneSL
end

end


-- JMUniquenessFull
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
def edge (a : ℂˣ) (z : ℂ) : Two := ⟨!![a.val,0;z,a.inv],by simp [Matrix.det_fin_two]⟩
def side (z : ℂˣ) (x : ℂ) : Two := ⟨!![x,-z.inv;z.val,0],by simp [Matrix.det_fin_two]⟩
def lowerOne : Two := ⟨!![1,0;1,1], by simp [Matrix.det_fin_two]⟩

theorem edge_zero (a : ℂˣ) : edge a 0 = torus a := rfl

theorem edge_side (a z : ℂˣ) :
    edge a z.val = side z a.val * upper (z.inv * a.inv) := by
  apply Subtype.ext
  change !![a.val,(0:ℂ);z.val,a.inv] = !![a.val,-z.inv;z.val,(0:ℂ)] *
    !![1,z.inv * a.inv;0,1]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,← mul_assoc,mul_left_comm]
  rw [mul_comm a.val _,mul_assoc,mul_inv_cancel₀ a.ne_zero,mul_one]; simp

theorem lower_side (z : ℂˣ) : lowerOne * side z 0 = side z 0 * upper (-(z.inv^2)) := by
  apply Subtype.ext
  change !![(1:ℂ),0;1,1] * !![0,-z.inv;z.val,0] =
    !![(0:ℂ),-z.inv;z.val,0] * !![1,-(z.inv^2);0,1]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,pow_two,← mul_assoc]

theorem lower_reflect : reflection = upper (-1) * lowerOne * upper (-1) := by
  apply Subtype.ext
  change !![(0:ℂ),-1;1,0] = !![1,-1;0,1] * !![1,0;1,1] * !![1,-1;0,1]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]

theorem upper_torus_move (z : ℂ) (a : ℂˣ) :
    upper z * torus a = torus a * upper (z * a.inv^2) := by
  apply Subtype.ext
  change !![(1:ℂ),z;0,1] * !![a.val,0;0,a.inv] =
    !![a.val,0;0,a.inv] * !![1,z*a.inv^2;0,1]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,pow_two,← mul_assoc,mul_left_comm]
  rw [mul_comm a.val _,mul_assoc,mul_inv_cancel₀ a.ne_zero,mul_one]
end BUFM.PositiveBG.DeligneSL
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
theorem edge_split (a : ℕ → ℂˣ) :
    SplitEntries (fun z k ↦ (edge (a k) z).val) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact SplitCurve.right _
  · exact SplitCurve.right _
  · exact SplitCurve.left _ continuous_id
  · exact SplitCurve.right _

theorem edge_inv_split (a : ℕ → ℂˣ) :
    SplitEntries (fun z k ↦ (edge (a k) z)⁻¹.val) := by
  intro i j
  simp only [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact edge_split a 1 1
  · exact (edge_split a 0 1).neg
  · exact (edge_split a 1 0).neg
  · exact edge_split a 0 0

theorem side_lim {a : ℕ → ℂˣ} (ha : Tendsto (fun k ↦ (a k).val) atTop (𝓝 0)) (z : ℂˣ) :
    Tendsto (fun k ↦ (side z (a k).val).val) atTop (𝓝 (side z 0).val) := by
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

theorem side_inv_lim {a : ℕ → ℂˣ} (ha : Tendsto (fun k ↦ (a k).val) atTop (𝓝 0)) (z : ℂˣ) :
    Tendsto (fun k ↦ ((side z (a k).val)⁻¹).val) atTop (𝓝 ((side z 0)⁻¹).val) := by
  simp only [SpecialLinearGroup.coe_inv,adjugate_fin_two]
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact ha
end BUFM.PositiveBG.DeligneSL
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
def carry (f g : Two →* GL (Fin n) ℂ) (S : GL (Fin n) ℂ) (t : Two) :=
  f t * S * g (t⁻¹)

theorem carry_comp (a b : Two) :
    carry f g S (a*b) = f a * carry f g S b * g a⁻¹ := by
  simp only [carry,map_mul,_root_.mul_inv_rev,mul_assoc]

theorem carry_move (h : ∀ z, f (upper z) * S = S * g (upper z))
    (a : Two) (z : ℂ) : carry f g S (a*upper z) = carry f g S a := by
  have e : carry f g S (upper z) = S := by
    rw [carry,h,map_inv,mul_inv_cancel_right]
  rw [carry_comp,e]
  rfl

theorem carry_fix (h : ∀ z, f (upper z) * S = S * g (upper z))
    (a b : Two) (z : ℂ) (he : a*b = b*upper z) :
    f a * carry f g S b = carry f g S b * g a := by
  have hs := carry_move h b z
  rw [← he,carry_comp,map_inv] at hs
  exact mul_inv_eq_iff_eq_mul.mp hs

theorem carry_split (hf : regular f) (hg : regular g)
    (a : ℕ → ℂˣ) (T : GL (Fin n) ℂ) :
    SplitEntries (fun z k ↦ (carry f g T (edge (a k) z)).val) :=
  ((hf.curve (A:=fun z k ↦ edge (a k) z) (edge_split a)).mul (SplitEntries.const T.val)).mul
    (hg.curve (A:=fun z k ↦ (edge (a k) z)⁻¹) (edge_inv_split a))
end BUFM.PositiveBG.DeligneSL
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
def stableLimit (A B : Sq n) : Submodule ℂ (ℕ → Sq n) where
  carrier := {u | ∃ x : Sq n, Tendsto u atTop (𝓝 x) ∧ A * x = x * B}
  zero_mem' := ⟨0,tendsto_const_nhds,by simp⟩
  add_mem' := by
    rintro u v ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨x+y,hx.add hy,by rw [mul_add,add_mul,ex,ey]⟩
  smul_mem' := by
    rintro c u ⟨x,hx,ex⟩
    exact ⟨c • x,hx.const_smul c,by rw [Matrix.mul_smul,Matrix.smul_mul,ex]⟩

theorem carry_limit (hf : regular f) (hg : regular g)
    (h : ∀ z, f (upper z) * S = S * g (upper z))
    {a : ℕ → ℂˣ} (ha : Tendsto (fun k ↦ (a k).val) atTop (𝓝 0)) :
    ∃ X : Sq n, Tendsto (fun k ↦ (carry f g S (torus (a k))).val) atTop (𝓝 X) ∧
      (f lowerOne).val * X = X * (g lowerOne).val := by
  apply (carry_split hf hg a S).at_zero (D:=stableLimit (f lowerOne).val (g lowerOne).val)
  intro x hx
  let z : ℂˣ := Units.mk0 x hx
  have eq (k) : carry f g S (edge (a k) x) = carry f g S (side z (a k).val) := by
    change carry f g S (edge (a k) z.val) = _
    rw [edge_side, carry_move h]
  refine ⟨(carry f g S (side z 0)).val,?_,congrArg Units.val
    (carry_fix h lowerOne (side z 0) _ (lower_side z))⟩
  simp only [eq]
  exact ((hf.seq (A:=fun k ↦ side z (a k).val) (b:=side z 0) (side_lim ha z)).mul
    (tendsto_const_nhds (x:=S.val))).mul
      (hg.seq (A:=fun k ↦ (side z (a k).val)⁻¹) (b:=(side z 0)⁻¹) (side_inv_lim ha z))
end BUFM.PositiveBG.DeligneSL
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
theorem small_units : ∃ a : ℕ → ℂˣ, Tendsto (fun k ↦ (a k).val) atTop (𝓝 0) := by
  let a := fun k : ℕ ↦ (1 / ((k:ℝ)+1))
  have ha (k) : (a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold a; positivity)
  refine ⟨fun k ↦ Units.mk0 (a k : ℂ) (ha k),?_⟩
  have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Complex.ofReal_zero] at h
  exact h

theorem carry_inverse (f g : Two →* GL (Fin n) ℂ) (S : GL (Fin n) ℂ) (b : Two) :
    carry g f S⁻¹ b = (carry f g S b)⁻¹ := by
  simp only [carry,map_inv,_root_.mul_inv_rev,inv_inv,mul_assoc]

theorem limit_commute {a : ℕ → GL (Fin n) ℂ} {T : GL (Fin n) ℂ}
    (ha : Tendsto (fun k ↦ (a k).val) atTop (𝓝 T.val))
    {X Y : GL (Fin n) ℂ} (h : ∀ k, X * a k = a k * Y) : X*T = T*Y := by
  apply Units.ext
  have h1 := (tendsto_const_nhds (x:=X.val)).mul ha
  have h2 := ha.mul (tendsto_const_nhds (x:=Y.val))
  apply tendsto_nhds_unique h1
  exact h2.congr' (Eventually.of_forall fun k ↦ congrArg Units.val (h k).symm)

theorem limit_units (b : ℕ → GL (Fin n) ℂ)
    {X Y : Sq n} (hx : Tendsto (fun k ↦ (b k).val) atTop (𝓝 X))
    (hy : Tendsto (fun k ↦ ((b k)⁻¹).val) atTop (𝓝 Y)) :
    ∃ T : GL (Fin n) ℂ, T.val = X := by
  have hl : X*Y = 1 := tendsto_nhds_unique (hx.mul hy)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (b k).val_inv.symm))
  have hr : Y*X = 1 := tendsto_nhds_unique (hy.mul hx)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (b k).inv_val.symm))
  exact ⟨⟨X,Y,hl,hr⟩,rfl⟩
end BUFM.PositiveBG.DeligneSL
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
/-- A map of upper unipotent groups has a Levi limit intertwining SL₂.
The same limit works for all auxiliary operators commuting with the torus. -/
theorem extend_to_SL (hf : regular f) (hg : regular g)
    (h : ∀ z, f (upper z) * S = S * g (upper z)) :
    ∃ T : GL (Fin n) ℂ, (∀ b, f b * T = T * g b) ∧
      ∀ X Y : GL (Fin n) ℂ, X * S = S * Y →
      (∀ a, X * f (torus a) = f (torus a) * X) →
      (∀ a, Y * g (torus a) = g (torus a) * Y) → X * T = T * Y := by
  obtain ⟨a,ha⟩ := small_units
  have hi (z) : g (upper z) * S⁻¹ = S⁻¹ * f (upper z) := by
    calc
      _ = S⁻¹ * (S * g (upper z)) * S⁻¹ := by group
      _ = _ := by rw [← h]; group
  obtain ⟨U,hu,hl⟩ := carry_limit hf hg h ha
  obtain ⟨V,hv,-⟩ := carry_limit hg hf hi ha
  simp only [carry_inverse] at hv
  obtain ⟨T,hT⟩ := limit_units (fun k ↦ carry f g S (torus (a k))) hu hv
  rw [← hT] at hu hl
  have ht (z) : f (upper z) * T = T * g (upper z) :=
    limit_commute (a:=fun k ↦ carry f g S (torus (a k))) hu fun k ↦
      carry_fix h (upper z) (torus (a k)) _ (upper_torus_move z _)
  have ht' : f lowerOne * T = T * g lowerOne := Units.ext hl
  refine ⟨T,by_generators f g T ht ?_,?_⟩
  · rw [lower_reflect,map_mul,map_mul,map_mul,map_mul,mul_assoc,ht,← mul_assoc,
      mul_assoc _ (f lowerOne),ht',← mul_assoc,ht]
    simp only [mul_assoc]
  intro X Y he hx hy
  apply limit_commute (a:=fun k ↦ carry f g S (torus (a k))) hu
  intro k
  have he' : Y * g (torus (a k))⁻¹ = g (torus (a k))⁻¹ * Y := by
    rw [map_inv]
    exact (Commute.inv_right (hy _))
  rw [carry,← mul_assoc,← mul_assoc,hx,mul_assoc _ X,he,mul_assoc,mul_assoc,he']
  simp only [mul_assoc]
end BUFM.PositiveBG.DeligneSL
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5500
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open scoped Classical
open Filter Topology Matrix Module
universe u v w
variable {n : ℕ}
  {f g : Two →* GL (Fin n) ℂ} {S : GL (Fin n) ℂ}
  {N M : Matrix (Fin n) (Fin n) ℂ}
  {G H : Type u} [Group G] [Group H]
  {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
theorem torus_commutes (a b : ℂˣ) : torus a * torus b = torus b * torus a := by
  apply Subtype.ext
  change !![a.val,0;0,a.inv] * !![b.val,0;0,b.inv] =
    !![b.val,0;0,b.inv] * !![a.val,0;0,a.inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem parameter_commutes (φ : G × Two →* GL (Fin n) ℂ) (x : G) (a b : ℂˣ) :
    φ (x,torus a) * factor φ (torus b) = factor φ (torus b) * φ (x,torus a) := by
  change φ _ * φ (1,torus b) = φ (1,torus b) * φ _
  rw [← map_mul,← map_mul]
  simp [Prod.mk_mul_mk,torus_commutes a b]

theorem parameter_eq (φ : G × Two →* GL (Fin n) ℂ) (x : G) (a : ℂˣ) (t : Two) :
    φ (x,t) = φ (x,torus a) * factor φ ((torus a)⁻¹ * t) := by
  change φ _ = φ _ * φ (1,_)
  rw [← map_mul]
  simp

/-- Conjugacy on the Weil--Deligne side implies simultaneous conjugacy
on the Weil group and SL₂. No choice of an associated triple is fixed. -/
theorem jm_unique {σ : G → H} (r : G → ℂˣ)
    (hf : regular (factor φ)) (hg : regular (factor ψ))
    (hφ : Differential φ N) (hψ : Differential ψ M) (he : N * S.val = S.val * M)
    (hw : ∀ x, φ (x,torus (r x)) * S = S * ψ (σ x,torus (r x))) :
    ∃ T : GL (Fin n) ℂ, ∀ x b, φ (x,b) * T = T * ψ (σ x,b) := by
  obtain ⟨T,ht,hu⟩ := extend_to_SL hf hg (upper_from_nilpotent hφ hψ he)
  refine ⟨T, fun x b ↦ ?_⟩
  have e := hu _ _ (hw x) (parameter_commutes φ x (r x)) (parameter_commutes ψ (σ x) (r x))
  rw [parameter_eq φ x (r x) b,parameter_eq ψ (σ x) (r x) b,mul_assoc,ht,← mul_assoc,e,mul_assoc]

end BUFM.PositiveBG.DeligneSL
end


end


-- GKHecke
section



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open BUFM.PositiveBG SignedSatake BUFM.Control.Adeles.SphericalHecke
open Whittaker.GK
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {G M V W : Type u} [Group G] [Group M]
  [AddCommGroup V] [Module Cplx.{u} V] [AddCommGroup W] [Module Cplx.{u} W]
  {H : Subgroup G} {K : Subgroup M} {e : G ≃* M}
  {r : G →* Module.End Cplx.{u} V} {s : G →* Module.End Cplx.{u} W}
  [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Module.End Cplx.{u} V}
def cellDegree (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G)) (t : G) :=
  ((SignedSatake.indicator hc t).coefficients ho).support.card

theorem cellDegree_ne (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G)) (t : G) :
    cellDegree hc ho t ≠ 0 := by
  apply Finset.card_ne_zero.mpr
  refine ⟨(t : G ⧸ H),(coefficients_mem ho hc _ _).mpr ?_⟩
  have he := Quotient.out_eq (t : G ⧸ H)
  have hs : t⁻¹ * (t : G ⧸ H).out ∈ H :=
    QuotientGroup.eq.mp he.symm
  exact ⟨1, ⟨_,hs⟩,by simp⟩

def project (h : Projector r H P) : V →ₗ[Cplx.{u}] CongruenceTest.fixed H r :=
  P.codRestrict _ (fun x g ↦ h.fixed x g g.property)

theorem project_apply (h : Projector r H P) (x : CongruenceTest.fixed H r) :
    project h x.val = x := Subtype.ext (h.preserve fun g hg ↦ x.property ⟨g,hg⟩)

theorem operator_project (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (h : Projector r H P) (t : G) (v : CongruenceTest.fixed H r) :
    CongruenceTest.operator hc ho r t v = cellDegree hc ho t • project h (r t v.val) := by
  apply Subtype.ext
  let x := CongruenceTest.operator hc ho r t v
  change x.val = cellDegree hc ho t • P (r t v.val)
  rw [← h.preserve (x:=x.val) (fun g hg ↦ x.property ⟨g,hg⟩)]
  simp only [x, CongruenceTest.operator, Test.evaluation, Finsupp.sum_embDomain]
  simp only [Finsupp.sum, map_sum]
  unfold cellDegree
  rw [← Finset.sum_const]
  apply Finset.sum_congr rfl; intro q hq
  change P ((ULift.up (if SignedSatake.cell H t q.out then (1:ℂ) else 0) : Cplx.{u}) • r q.out v.val) = _
  have hh := (coefficients_mem ho hc _ _).mp hq
  rw [if_pos hh,show (ULift.up (1:ℂ) : Cplx.{u}) = 1 from rfl,one_smul]
  obtain ⟨a,b,he⟩ := hh
  rw [he,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
    v.property b,h.left a.property]

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open BUFM.PositiveBG SignedSatake BUFM.Control.Adeles.SphericalHecke
open Whittaker.GK
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {G M V W : Type u} [Group G] [Group M]
  [AddCommGroup V] [Module Cplx.{u} V] [AddCommGroup W] [Module Cplx.{u} W]
  {H : Subgroup G} {K : Subgroup M} {e : G ≃* M}
  {r : G →* Module.End Cplx.{u} V} {s : G →* Module.End Cplx.{u} W}
  [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Module.End Cplx.{u} V}
theorem common_vector {A : Submodule Cplx.{u} V} {B : Submodule Cplx.{u} W}
    (hr : simpleRep r) (hs : simpleRep s)
    (ξ : V →ₗ[Cplx.{u}] A) (η : W →ₗ[Cplx.{u}] B)
    (E : A ≃ₗ[Cplx.{u}] B) (v : A) (hv : v ≠ 0)
    (hξ : ξ v.val = v)
    (h : ∀ g, E (ξ (r g v.val)) = η (s g (E v).val)) :
    ∃ i : V ≃ₗ[Cplx.{u}] W, ∀ g z, i (r g z) = s g (i z) := by
  have hv' : v ∉ (⊥ : Submodule Cplx.{u} A) := by rwa [Submodule.mem_bot]
  obtain ⟨l,hl,-⟩ := Submodule.exists_dual_map_eq_bot_of_nmem (R:=Cplx.{u}) (M:=A) hv' inferInstance
  let f := fun g ↦ l (ξ (r g v.val))
  have h' : f = fun g ↦ l (E.symm (η (s g (E v).val))) := by
    funext g; dsimp [f]; rw [← h, E.symm_apply_apply]
  have hn : f ≠ 0 := by
    intro hj
    have eq := congrFun hj 1
    change l (ξ (r 1 v.val)) = 0 at eq
    rw [map_one,Module.End.one_apply,hξ] at eq
    exact hl eq
  refine overlap (x:=f) (a:=rightReg G Cplx.{u}) hr hs (matrix_coefficient r (l.comp ξ) v.val) ?_ hn
  rw [h']
  exact matrix_coefficient s ((l.comp E.symm.toLinearMap).comp η) (E v).val

theorem cellDegree_eq [TopologicalSpace M] [IsTopologicalGroup M]
    (h : ∀ g, e g ∈ K ↔ g ∈ H)
    (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (kc : IsCompact (K : Set M)) (ko : IsOpen (K : Set M)) (t : G) :
    cellDegree hc ho t = cellDegree kc ko (e t) := by
  let f : (G ⧸ H) ≃ (M ⧸ K) :=
    Quotient.congr e.toEquiv (fun a b ↦ by
      rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply]
      simpa using (h (a⁻¹ * b)).symm)
  unfold cellDegree
  apply Finset.card_equiv f
  intro q
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
  change (indicator hc t).value q.out ≠ 0 ↔ (indicator kc (e t)).value (f q).out ≠ 0
  have ho' : (e q.out : M ⧸ K) = (f q).out :=
    (congrArg f (Quotient.out_eq q)).trans (Quotient.out_eq (f q)).symm
  have hv : (indicator kc (e t)).value (e q.out) = (indicator kc (e t)).value (f q).out := by
    have he := QuotientGroup.eq.mp ho'
    let y : K := ⟨_,he⟩
    have eq : e q.out * y.val = (f q).out := by simp [y]
    rw [← eq,(indicator kc (e t)).right]
  rw [← hv]
  simp only [indicator,CongruenceTest.cells h]

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open BUFM.PositiveBG SignedSatake BUFM.Control.Adeles.SphericalHecke
open Whittaker.GK
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {G M V W : Type u} [Group G] [Group M]
  [AddCommGroup V] [Module Cplx.{u} V] [AddCommGroup W] [Module Cplx.{u} W]
  {H : Subgroup G} {K : Subgroup M} {e : G ≃* M}
  {r : G →* Module.End Cplx.{u} V} {s : G →* Module.End Cplx.{u} W}
  [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Module.End Cplx.{u} V}
theorem reflect_hecke [TopologicalSpace M] [IsTopologicalGroup M]
    {t : M →* Module.End Cplx.{u} W}
    (hr : Whittaker.GK.Irreducible r) (ht : Whittaker.GK.Irreducible t)
    (h : ∀ g, e g ∈ K ↔ g ∈ H)
    (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (kc : IsCompact (K : Set M)) (ko : IsOpen (K : Set M))
    (E : CongruenceTest.fixed H r ≃ₗ[Cplx.{u}] CongruenceTest.fixed K t)
    (hE : ∀ g v, E (CongruenceTest.operator hc ho r g v) =
      CongruenceTest.operator kc ko t (e g) (E v))
    (v : CongruenceTest.fixed H r) (hv : v ≠ 0) :
    ∃ i : V ≃ₗ[Cplx.{u}] W, ∀ g z, i (r g z) = t (e g) (i z) := by
  obtain ⟨P,hP⟩ := Projector.exists_proj hr (K:=H) (τ:=id) ⟨hc,ho, fun _ hx ↦ hx⟩
  obtain ⟨Q,hQ⟩ := Projector.exists_proj ht (K:=K) (τ:=id) ⟨kc,ko, fun _ hx ↦ hx⟩
  have hs : simpleRep (t.comp e.toMonoidHom) := by
    intro T hT
    apply ht.simple
    intro m w hw
    obtain ⟨g,rfl⟩ := e.surjective m
    exact hT _ _ hw
  refine common_vector (r:=r) hr.simple hs (project hP) (project hQ) E v hv
    (project_apply hP v) ?_
  intro g
  have hh := hE g v
  rw [operator_project hc ho hP,operator_project kc ko hQ,cellDegree_eq h hc ho kc ko,
    map_nsmul] at hh
  apply smul_right_injective _ (Nat.cast_ne_zero (R:=Cplx.{u}).mpr (cellDegree_ne kc ko (e g)))
  simpa only [Nat.cast_smul_eq_nsmul] using hh

end BUFM.Jacquet.Transpose
end

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5800
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest
open BUFM.Jacquet.Transpose BUFM.Jacquet.Whittaker.GK
theorem simple_as_irreducible (V : LocalSpace (panel b) ι) (hV : V.simple) :
    letI := (placeTopology b).top
    BUFM.Jacquet.Whittaker.GK.Irreducible V.r := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := (placeTopology b).sep
  letI : SigmaCompactSpace (panel b).F :=
    field_sigma (panel b).nonzero (placeTopology b).cp (Local.clear (panel_factors b))
  letI : SigmaCompactSpace (GL ι (panel b).F) := FormTests.gl_sigma
  letI : Nontrivial V.space := hV.nonzero
  letI : IsAlgClosed (ULift.{u} ℂ) := LocalWD.copyClosed
  letI : Uncountable (ULift.{u} ℂ) := CountableSchur.complex_uncountable
  refine irreducible_of_smooth hV.simple (fun v ↦ ?_)
  obtain ⟨K,hK⟩ := hV.smooth v
  filter_upwards [K.isOpen.mem_nhds K.one_mem] with g hg using hK g hg

theorem HeckeMatch.reflect {a : O y ≃+* O x} (hd : Lifts d a)
    {U : LocalSpace (panel y) ι} {V : LocalSpace (panel x) ι}
    (hU : U.simple) (hV : V.simple) {r : ℕ}
    (hu : HasVector U r) (hh : HeckeMatch d r U V) :
    ∃ A : U.space ≃ₗ[ULift.{u} ℂ] V.space,
      ∀ g z, A (U.r g z) = V.r (matrixIso d ι g) (A z) := by
  letI := (placeTopology y).top
  letI := (placeTopology y).ring
  letI := (placeTopology x).top
  letI := (placeTopology x).ring
  have p := compact_open y ι r
  have q := compact_open x ι r
  obtain ⟨v,hv,hv'⟩ := hu
  obtain ⟨E,hE⟩ := hh
  exact reflect_hecke (simple_as_irreducible U hU) (simple_as_irreducible V hV)
    (principal_iff hd r) p.1 p.2 q.1 q.2 E hE
    ⟨v,fun k ↦ hv' k.val k.property⟩ (fun he ↦ hv (congrArg Subtype.val he))
end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end



end
