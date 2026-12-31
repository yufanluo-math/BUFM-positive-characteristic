import RedIPShear
import Mathlib.LinearAlgebra.Matrix.Block


-- RedIPStabilizer
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Pivot
open Matrix Set
open scoped Classical Matrix
universe u v
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {𝕜 : Type v} [Field 𝕜]
    {m a b i j : ι} {g h : Matrix ι ι 𝕜}


def X (m j : ι) (z : 𝕜) (g : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun a b => if a < j then z * vec m m g a * col m j gᵀ b else 0

def Y (m j : ι) (z : 𝕜) (g : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun a b => if b < m then z * col m m g a * vec m j gᵀ b else 0

lemma X_zero (hj : j ≤ m) (h : ¬ (a < j ∧ j ≤ b)) (z : 𝕜) (g : Matrix ι ι 𝕜) :
    X m j z g a b = 0 := by
  rw [X,of_apply]
  split
  · next e =>
      have h' := lt_of_not_ge (fun he => h ⟨e,he⟩)
      rw [col_small (h'.le.trans hj),if_neg h'.ne,mul_zero]
  rfl

lemma Y_zero (h : ¬ (m ≤ a ∧ b < m)) (j : ι) (z : 𝕜) (g : Matrix ι ι 𝕜) :
    Y m j z g a b = 0 := by
  rw [Y,of_apply]
  split
  · next e =>
      have h' := lt_of_not_ge (fun he => h ⟨he,e⟩)
      rw [col_small h'.le,if_neg h'.ne,mul_zero,zero_mul]
  rfl

lemma X_focus (hi : i < j) (hj : j ≤ m) (z : 𝕜) (g : Matrix ι ι 𝕜) :
    X m j z g i j = z * vec m m g i * delta m g := by
  rw [X,of_apply,if_pos hi,col_at hj,delta_transpose]

lemma X_shear (hj : j ≤ m) (ha : a < j) (b : ι) (z t : 𝕜) (g : Matrix ι ι 𝕜) :
    X m j z (transvection a b t * g) a b =
    X m j z g a b + t * (z * vec m m g b * col m j gᵀ b) := by
  rw [X,X,of_apply,of_apply,if_pos ha,if_pos ha,transpose_mul,transpose_shear,
    col_right (ha.le.trans hj) ha.ne',vec_left_same (ha.le.trans hj)]
  ring

lemma Y_shear (hb : b < m) (a j : ι) (z t : 𝕜) (g : Matrix ι ι 𝕜) :
    Y m j z (g * transvection a b t) a b =
    Y m j z g a b + t * (z * col m m g a * vec m j gᵀ a) := by
  rw [Y,Y,of_apply,of_apply,if_pos hb,if_pos hb,transpose_mul,transpose_shear,
    col_right hb.le hb.ne',vec_left_same hb.le]
  ring

lemma X_mul (m j a b : ι) (z : 𝕜) (g : Matrix ι ι 𝕜) :
    (X m j z g * g) a b = if a < j then z * vec m m g a * vec m j gᵀ b else 0 := by
  rw [mul_apply]
  by_cases ha : a < j
  · rw [if_pos ha]
    change _ = z * vec m m g a * (gᵀ *ᵥ col m j gᵀ) b
    simp only [mulVec,dotProduct,transpose_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [X,of_apply,if_pos ha]
    ring
  simp only [X,of_apply,if_neg ha,zero_mul,Finset.sum_const_zero]

lemma mul_Y (m j a b : ι) (z : 𝕜) (g : Matrix ι ι 𝕜) :
    (g * Y m j z g) a b = if b < m then z * vec m m g a * vec m j gᵀ b else 0 := by
  rw [mul_apply]
  by_cases hb : b < m
  · rw [if_pos hb]
    change _ = z * (g *ᵥ col m m g) a * vec m j gᵀ b
    simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Y,of_apply,if_pos hb]
    ring
  simp only [Y,of_apply,if_neg hb,mul_zero,Finset.sum_const_zero]


end BUFM.Jacquet.Whittaker.Pivot
end

end


-- RedIPFixed
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Pivot
open Matrix Set
open scoped Classical Matrix
universe u v
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {𝕜 : Type v} [Field 𝕜]
    {m a b i j : ι} {g h : Matrix ι ι 𝕜}


def Fixed (φ : 𝕜 →+* 𝕜) (g : Matrix ι ι 𝕜) : Prop := ∀ i j, φ (g i j) = g i j

namespace Fixed

variable {φ : 𝕜 →+* 𝕜}

lemma trans (h : Fixed φ g) : Fixed φ gᵀ := fun i j => h j i

lemma det (h : Fixed φ g) : φ g.det = g.det := by
  have he : φ.mapMatrix g = g := Matrix.ext h
  rw [RingHom.map_det,he]

lemma adj (h : Fixed φ g) : Fixed φ g.adjugate := by
  intro i j
  rw [adjugate_apply]
  apply det
  intro a b
  simp only [updateRow_apply,Pi.single_apply]
  split_ifs <;> simp [h _ _]

lemma mask (h : Fixed φ g) (m : ι) : Fixed φ (block m g) := by
  intro i j
  rw [block_apply]
  split_ifs <;> simp [h _ _]

lemma vector (h : Fixed φ g) {x : ι → 𝕜} (hx : ∀ i, φ (x i) = x i) (a : ι) :
    φ ((g *ᵥ x) a) = (g *ᵥ x) a := by
  simp only [mulVec,dotProduct,map_sum,map_mul,h _ _,hx]

lemma column (h : Fixed φ g) (m i a : ι) : φ (col m i g a) = col m i g a := by
  apply (h.mask m).adj.vector
  intro j
  simp only [rhs]
  split_ifs <;> simp [h _ _]

lemma value (h : Fixed φ g) (m i a : ι) : φ (vec m i g a) = vec m i g a :=
  h.vector (h.column m i) a

lemma left (h : Fixed φ g) (m j : ι) {z : 𝕜} (hz : φ z = z) : Fixed φ (X m j z g) := by
  intro a b
  simp only [X,of_apply]
  split <;> simp only [map_mul,hz,h.value,h.trans.column,map_zero]

lemma right (h : Fixed φ g) (m j : ι) {z : 𝕜} (hz : φ z = z) : Fixed φ (Y m j z g) := by
  intro a b
  simp only [Y,of_apply]
  split <;> simp only [map_mul,hz,h.column,h.trans.value,map_zero]

end Fixed


end BUFM.Jacquet.Whittaker.Pivot
end

end


-- RedIPTriangular
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Pivot
open Matrix Set
open scoped Classical Matrix
universe u v
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {𝕜 : Type v} [Field 𝕜]
    {m a b i j : ι} {g h : Matrix ι ι 𝕜}


open OrderDual

def Lower (g : Matrix ι ι 𝕜) := g.BlockTriangular toDual
def Unipotent (g : Matrix ι ι 𝕜) := g.BlockTriangular id ∧ ∀ i, g i i = 1

lemma Lower.one : Lower (1 : Matrix ι ι 𝕜) := blockTriangular_one
lemma Unipotent.one : Unipotent (1 : Matrix ι ι 𝕜) :=
  ⟨blockTriangular_one,one_apply_eq⟩

lemma Lower.entry (hg : Lower g) (e : i < j) : g i j = 0 := @hg i j e
lemma Unipotent.entry (hg : Unipotent g) (e : j < i) : g i j = 0 := @hg.1 i j e

lemma Lower.mul (hg : Lower g) (hh : Lower h) : Lower (g*h) :=
  Matrix.BlockTriangular.mul hg hh

lemma Lower.inv (hg : Lower g) (e : g * h = 1) : Lower h := by
  letI := Matrix.invertibleOfRightInverse _ _ e
  rw [← Matrix.inv_eq_right_inv e]
  exact Matrix.blockTriangular_inv_of_blockTriangular hg

lemma Lower.diag_ne (hg : Lower g) (hd : g.det ≠ 0) (a : ι) : g a a ≠ 0 := by
  rw [det_of_lowerTriangular _ hg,Finset.prod_ne_zero_iff] at hd
  exact hd a (Finset.mem_univ _)

lemma diag_upper (hg : g.BlockTriangular id) (hh : h.BlockTriangular id) (a : ι) :
    (g*h) a a = g a a * h a a := by
  rw [Matrix.mul_apply,Finset.sum_eq_single a]
  · intro b _ he
    rcases lt_or_gt_of_ne he with e|e
    · rw [show g a b = 0 from hg e,zero_mul]
    rw [show h b a = 0 from hh e,mul_zero]
  simp

lemma Unipotent.mul (hg : Unipotent g) (hh : Unipotent h) : Unipotent (g*h) := by
  refine ⟨hg.1.mul hh.1,fun a => ?_⟩
  rw [diag_upper hg.1 hh.1,hg.2,hh.2,one_mul]

lemma Unipotent.inv (hg : Unipotent g) (e : g * h = 1) : Unipotent h := by
  letI := Matrix.invertibleOfRightInverse _ _ e
  have hh : h.BlockTriangular id := by
    rw [← Matrix.inv_eq_right_inv e]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg.1
  refine ⟨hh,fun a => ?_⟩
  have hv := diag_upper hg.1 hh a
  rw [e,one_apply_eq,hg.2,one_mul] at hv
  exact hv.symm

lemma Unipotent.det (hg : Unipotent g) : g.det = 1 := by
  rw [det_of_upperTriangular hg.1]
  exact Finset.prod_eq_one (fun i _ => hg.2 i)

lemma Unipotent.inter (hg : Unipotent g) (hg' : Lower g) : g = 1 := by
  ext i j
  rcases lt_trichotomy i j with e|e|e
  · rw [hg'.entry e,one_apply_ne e.ne]
  · rw [e,hg.2,one_apply_eq]
  rw [hg.entry e,one_apply_ne e.ne']

lemma cutoff_kernel (A B A' B' : Matrix ι ι 𝕜)
    (ha : Unipotent A) (hb : Lower B) (ea : A*A'=1) (eb : B'*B=1)
    (p : ι → Prop) (hp : ∀ a b, p a → a ≤ b → p b)
    (x : ι → 𝕜) (hx : ∀ j, ¬p j → x j = 0)
    (hy : ∀ i, p i → ((A*B) *ᵥ x) i = 0) : x = 0 := by
  have hh := ha.inv ea
  have h : B *ᵥ x = 0 := by
    funext i
    by_cases hi : p i
    · rw [show B *ᵥ x = A' *ᵥ ((A*B) *ᵥ x) from by
        rw [mulVec_mulVec,← mul_assoc,mul_eq_one_comm.mp ea,one_mul]]
      apply Finset.sum_eq_zero
      intro j _
      change A' i j * ((A*B) *ᵥ x) j = 0
      rcases lt_or_ge j i with hji|hji
      · rw [hh.entry hji,zero_mul]
      rw [hy j (hp i j hi hji),mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    change B i j * x j = 0
    rcases lt_or_ge i j with hij|hij
    · rw [hb.entry hij,zero_mul]
    rw [hx j (fun hj => hi (hp j i hj hij)),mul_zero]
  have hz := congrArg (B' *ᵥ ·) h
  dsimp only at hz
  rwa [mulVec_mulVec,eb,one_mulVec,mulVec_zero] at hz

lemma openCell_of_factors {A B A' B' : Matrix ι ι 𝕜}
    (ha : Unipotent A) (hb : Lower B) (ea : A*A'=1) (eb : B'*B=1) :
    openCell (A*B) := by
  intro m
  have hd : delta m (A*B) ≠ 0 := by
    intro e
    obtain ⟨x,hx,h₁,h₂⟩ := singular.mp e
    exact hx (cutoff_kernel _ _ _ _ ha hb ea eb (fun i => m < i)
      (fun _ _ hi hj => hi.trans_le hj) _ (fun i h => h₁ _ (le_of_not_gt h)) h₂)
  intro he
  let x := col m m (A*B)
  have h₁ : ∀ j, ¬ m ≤ j → x j = 0 := by
    intro j h
    have hj := lt_of_not_ge h
    exact (col_small hj.le m (A*B)).trans (if_neg hj.ne)
  have h₂ : ∀ i, m ≤ i → ((A*B) *ᵥ x) i = 0 := fun i hi =>
    hi.eq_or_lt.elim (fun e => e ▸ he) (fun e => vec_large e le_rfl _)
  have hz := cutoff_kernel _ _ _ _ ha hb ea eb (fun i => m ≤ i)
    (fun _ _ hi hj => hi.trans hj) x h₁ h₂
  exact hd ((col_at le_rfl (A*B)).symm.trans (congrFun hz m))


end BUFM.Jacquet.Whittaker.Pivot
end

end


-- RedIPFactor
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Pivot
open Matrix Set
open scoped Classical Matrix
universe u v
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {𝕜 : Type v} [Field 𝕜]
    {m a b i j : ι} {g h : Matrix ι ι 𝕜}


def normalize (g : Matrix ι ι 𝕜) (d : ι → 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => col j j g i * d j

def denominator (g : Matrix ι ι 𝕜) := normalize g (fun i => (vec i i g i)⁻¹)
def topFactor (g : Matrix ι ι 𝕜) := g * denominator g

lemma normalize_apply (g : Matrix ι ι 𝕜) (d : ι → 𝕜) (i j : ι) :
    (g * normalize g d) i j = vec j j g i * d j := by
  simp only [normalize,mul_apply,of_apply,vec,mulVec,dotProduct,Finset.sum_mul,mul_assoc]

lemma lower_denominator (g : Matrix ι ι 𝕜) : Lower (denominator g) := by
  intro i j h
  change i < j at h
  change col j j g i * _ = 0
  rw [col_small h.le,if_neg h.ne,zero_mul]

lemma unipotent_top (h : openCell g) : Unipotent (topFactor g) := by
  constructor
  · intro i j e
    change j < i at e
    rw [topFactor,denominator,normalize_apply,vec_large e le_rfl,zero_mul]
  intro i
  rw [topFactor,denominator,normalize_apply,mul_inv_cancel₀ (h i)]

lemma Fixed.top {φ : 𝕜 →+* 𝕜} (h : Fixed φ g) : Fixed φ (topFactor g) := by
  intro i j
  simp only [topFactor,denominator,normalize_apply,map_mul,map_inv₀,h.value]

lemma top_inverse (h : openCell g) : topFactor g * (topFactor g).adjugate = 1 := by
  rw [mul_adjugate,(unipotent_top h).det,one_smul]

lemma inverse_top (h : openCell g) : (topFactor g).adjugate * topFactor g = 1 := by
  rw [adjugate_mul,(unipotent_top h).det,one_smul]

lemma denominator_inv (h : openCell g) :
    ((topFactor g).adjugate * g) * denominator g = 1 := by
  rw [mul_assoc]
  exact inverse_top h

lemma lower_bottom (h : openCell g) : Lower ((topFactor g).adjugate * g) :=
  (lower_denominator g).inv (mul_eq_one_comm.mp (denominator_inv h))


end BUFM.Jacquet.Whittaker.Pivot
end

end


-- RedIPEliminate
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Pivot
open Matrix Set
open scoped Classical Matrix
universe u v
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {𝕜 : Type v} [Field 𝕜]
    {m a b i j : ι} {g h : Matrix ι ι 𝕜}


def below (g : Matrix ι ι 𝕜) : Finset (ι × ι) :=
  Finset.univ.filter fun p => p.2 < p.1 ∧ g p.1 p.2 ≠ 0

lemma below_mem : (i,j) ∈ below g ↔ j < i ∧ g i j ≠ 0 := by
  simp only [below,Finset.mem_filter,Finset.mem_univ,true_and]

lemma lower_empty (hg : Lower g) (h : ¬ (below g).Nonempty) :
    g = diagonal (fun i => g i i) := by
  ext i j
  rcases lt_trichotomy i j with e|e|e
  · rw [hg.entry e,diagonal_apply_ne _ e.ne]
  · rw [e,diagonal_apply_eq]
  rw [diagonal_apply_ne _ e.ne']
  exact not_ne_iff.mp fun he => h ⟨(i,j),below_mem.mpr ⟨e,he⟩⟩

lemma lower_shear (h : j < i) (z : 𝕜) : Lower (transvection i j z) :=
  blockTriangular_transvection (b:=OrderDual.toDual) (i:=i) (j:=j) h.le z

lemma lower_clean (hg : Lower g) (hd : g.det ≠ 0) (h : (below g).Nonempty) :
    ∃ i j, j < i ∧
      (below (transvection i j (-(g i j / g j j)) * g)).card < (below g).card := by
  obtain ⟨⟨i,j⟩,he,hmin⟩ := Finset.exists_min_image _ Prod.fst h
  obtain ⟨hij,hn⟩ := below_mem.mp he
  have hj : ∀ k, k ≠ j → g j k = 0 := by
    intro k hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact not_ne_iff.mp fun h' => not_le_of_lt hij (hmin (j,k) (below_mem.mpr ⟨h,h'⟩))
    exact hg.entry h
  let z := -(g i j / g j j)
  let M := transvection i j z * g
  have hm : M i j = 0 := by
    rw [show M = transvection i j z * g from rfl,transvection_mul_apply_same]
    dsimp only [z]
    rw [neg_mul,div_mul_cancel₀ _ (hg.diag_ne hd _),add_neg_cancel]
  have hl : below M ⊆ below g := by
    rintro ⟨a,b⟩ hab
    obtain ⟨h₁,h₂⟩ := below_mem.mp hab
    refine below_mem.mpr ⟨h₁,?_⟩
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · exact False.elim (h₂ (hb.symm ▸ hm))
      change (transvection i j z * g) i b ≠ 0 at h₂
      rwa [transvection_mul_apply_same,hj b hb,mul_zero,add_zero] at h₂
    change (transvection i j z * g) a b ≠ 0 at h₂
    rwa [transvection_mul_apply_of_ne _ _ _ _ ha] at h₂
  exact ⟨i,j,hij,Finset.card_lt_card ⟨hl,fun h' => (below_mem.mp (h' he)).2 hm⟩⟩


end BUFM.Jacquet.Whittaker.Pivot
end

end
