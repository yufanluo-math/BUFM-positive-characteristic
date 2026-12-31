import VOne
import CoreBatch10099
import CoreBatch10127
import CoreBatch10118
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import CoreBatch10131


-- VGeneration
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Multiplicative 
namespace Root
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {a b i j : ι}

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {r : GL ι F →* End K V}
    {f : Dual K V} {ψ : Multiplicative F →* Kˣ} {s t : F}

def positions (g : GL ι F) : Finset (ι × ι) :=
  Finset.univ.filter fun x ↦ g.val x.1 x.2 ≠ (1: Matrix ι ι F) x.1 x.2

theorem mem_pos {g : GL ι F} :
    (i,j) ∈ positions g ↔ g.val i j ≠ (1:Matrix ι ι F) i j := by simp [positions]

def form (z : ι → ι → F) (M : Matrix ι ι F) : F :=
  ∑ i, ∑ j, z i j * M i j

theorem form_add (z : ι → ι → F) (M : Matrix ι ι F) (t : F) :
    form z (M + stdBasisMatrix i j t) = z i j * t + form z M := by
  unfold form
  simp only [Matrix.add_apply,_root_.mul_add,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j,StdBasisMatrix.apply_same]
    · intro b _ hb
      rw [StdBasisMatrix.apply_of_col_ne _ _ hb.symm,mul_zero]
    simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [StdBasisMatrix.apply_of_row_ne ha.symm,mul_zero]
  simp

theorem generated {g : GL ι F} {z : ι → ι → F} (hz : ∀ i, z i i = 0)
    (hs : ∀ i j, (i,j) ∈ positions g → i < j ∧ One r ψ f i j (z i j)) (x : V) :
    f (r g x) = (ψ (ofAdd (form z g.val))).val * f x := by
  induction g using WellFounded.induction
      (measure (fun a : GL ι F ↦ (positions a).card)).wf with
  | h g ih =>
    by_cases hg : (positions g).Nonempty
    · obtain ⟨⟨i,j⟩,hm,hle⟩ := Finset.exists_max_image (positions g) Prod.fst hg
      have h := (hs i j hm).1
      have hrow (b : ι) : g.val j b = (1:Matrix ι ι F) j b := by
        by_contra hh
        exact (not_le.mpr h) (hle (j,b) (mem_pos.mpr hh))
      let t := g.val i j
      let w := X h.ne (-t) * g
      have hw : w.val = g.val + stdBasisMatrix i j (-t) := by
        apply Matrix.ext
        intro a b
        change (transvection i j (-t) * g.val) a b = _
        rw [Matrix.add_apply]
        by_cases ha : a = i
        · subst a
          rw [transvection_mul_apply_same,hrow]
          by_cases hb : j = b
          · subst b
            rw [Matrix.one_apply_eq,mul_one,StdBasisMatrix.apply_same]
          rw [Matrix.one_apply_ne hb,mul_zero,StdBasisMatrix.apply_of_col_ne _ _ hb]
        rw [transvection_mul_apply_of_ne _ _ _ _ ha,StdBasisMatrix.apply_of_row_ne (Ne.symm ha),add_zero]
      have hw' : (i,j) ∉ positions w := by
        rw [mem_pos,hw,Matrix.add_apply,StdBasisMatrix.apply_same,Matrix.one_apply_ne h.ne]
        exact not_not.mpr (add_neg_cancel t)
      have hsub : positions w ⊆ positions g := by
        rintro ⟨a,b⟩ hab
        have hne : ¬(i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩; exact hw' hab
        rw [mem_pos,hw,Matrix.add_apply,StdBasisMatrix.apply_of_ne _ _ _ _ _ hne,add_zero] at hab
        exact mem_pos.mpr hab
      have hi := ih w (Finset.card_lt_card ⟨hsub,fun he ↦ hw' (he hm)⟩)
        (fun a b hab ↦ hs a b (hsub hab))
      have he : X h.ne t * w = g := by
        have hh : X h.ne t * X h.ne (-t) = 1 := by
          apply Units.ext
          change transvection i j t * transvection i j (-t) = 1
          rw [transvection_mul_transvection_same _ _ h.ne,add_neg_cancel,transvection_zero]
        rw [show w = _ from rfl,← mul_assoc,hh,one_mul]
      have hf' : form z g.val = z i j * t + form z w.val := by
        rw [hw,form_add,mul_neg,add_neg_cancel_left]
      rw [hf',ofAdd_add,map_mul ψ,Units.val_mul,mul_assoc,← hi,← (hs i j hm).2 h.ne t,
        ← End.mul_apply,← map_mul r,he]
    have he : g = 1 := Units.ext (Matrix.ext fun i j ↦
      not_not.mp (fun h ↦ hg ⟨_,mem_pos.mpr h⟩))
    have hh : form z 1 = 0 := by
      unfold form
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        by_cases h : i = j
        · subst j; rw [hz,zero_mul]
        rw [Matrix.one_apply_ne h,mul_zero]
    rw [he,map_one,End.one_apply,Units.val_one,hh,ofAdd_zero,map_one,Units.val_one,one_mul]

end Root
end BUFM.LLC
end

end


-- VNormalize
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Multiplicative 
namespace Root
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {a b i j : ι}

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {r : GL ι F →* End K V}
    {f : Dual K V} {ψ : Multiplicative F →* Kˣ} {s t : F}

variable {x : V} {c : ι → F}

theorem pivot (h : High r ψ f j) (hf : f x ≠ 0)
    (hs : ∀ a, a < j → One r ψ f a j (c a))
    (hi : i < j) (ha : a < j) (hn : c a ≠ 0) :
    ∃ (p : Dual K V) (y : V), p y ≠ 0 ∧ High r ψ p j ∧ One r ψ p i j 1 ∧
      ∀ b, b < j → b ≠ i → One r ψ p b j (c b) := by
  by_cases hc : c i = 0
  · have e : a ≠ i := fun he ↦ hn (he.symm ▸ hc)
    let g := X e ((c a)⁻¹)
    obtain ⟨y,hy⟩ := trans_ne hf r g
    refine ⟨_,_,hy,h.shear ha hi.le e _,?_,fun b hb he ↦
      (hs b hb).off e he.symm ha.ne' _⟩
    have hh := (hs i hi).same (hs a ha) e ha.ne ((c a)⁻¹)
    rwa [mul_inv_cancel₀ hn,hc,add_zero] at hh
  let z := (Units.mk0 (c i) hc)⁻¹
  obtain ⟨y,hy⟩ := trans_ne hf r (D i z)
  refine ⟨_,_,hy,h.diag hi z,?_,?_⟩
  · have hh := (hs i hi).diagonal hi.ne z
    rw [if_pos rfl,show z.val = (c i)⁻¹ from rfl,mul_inv_cancel₀ hc] at hh
    exact hh
  intro b hb he
  have hh := (hs b hb).diagonal hi.ne z
  rwa [if_neg he.symm,mul_one] at hh

theorem adjust (h : High r ψ f j) (hf : f x ≠ 0)
    (h₀ : One r ψ f i j 1) (hi : i < j)
    (hs : ∀ b, b < j → b ≠ i → One r ψ f b j (c b))
    (z : ι → F) (S : Finset ι) (hS : ∀ b ∈ S, b < j ∧ b ≠ i) :
    ∃ (p : Dual K V) (y : V), p y ≠ 0 ∧ High r ψ p j ∧ One r ψ p i j 1 ∧
      ∀ b, b < j → b ≠ i → One r ψ p b j (if b ∈ S then z b else c b) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,_,hf,h,h₀,by simpa using hs⟩
  | @insert a S ha ih =>
    obtain ⟨p,y,hp,hp',hp₀,hp''⟩ := ih (fun _ ht ↦ hS _ (Finset.mem_insert_of_mem ht))
    obtain ⟨ha',he⟩ := hS a (Finset.mem_insert_self _ _)
    let g := X he.symm (z a - c a)
    obtain ⟨w,hw⟩ := trans_ne hp r g
    refine ⟨_,_,hw,hp'.shear hi ha'.le he.symm _,hp₀.off he.symm he hi.ne' _,
      fun b hb hbi ↦ ?_⟩
    by_cases hba : b = a
    · subst b
      have hh := (hp'' a ha' he).same hp₀ he.symm hi.ne (z a - c a)
      rw [if_neg ha,one_mul,sub_add_cancel] at hh
      rw [if_pos (Finset.mem_insert_self _ _)]
      exact hh
    simp only [Finset.mem_insert,or_iff_right hba]
    exact (hp'' b hb hbi).off he.symm (Ne.symm hba) hi.ne' _

theorem normalized (h : High r ψ f j) (hf : f x ≠ 0)
    (hs : ∀ a, a < j → One r ψ f a j (c a))
    (hc : ∃ a, a < j ∧ c a ≠ 0) (hi : i ⋖ j) :
    ∃ (p : Dual K V) (y : V), p y ≠ 0 ∧ High r ψ p i := by
  obtain ⟨a,ha,hn⟩ := hc
  obtain ⟨p,y,hp,hp',hp₀,hp''⟩ := pivot h hf hs hi.lt ha hn
  let S := Finset.univ.filter fun b ↦ b < j ∧ b ≠ i
  have hS (b) : b ∈ S ↔ b < j ∧ b ≠ i := by simp [S]
  obtain ⟨q,w,hq,hq',hq₀,hq''⟩ := adjust hp' hp hp₀ hi.lt hp'' (fun b ↦ weight F b j)
    S (fun b ↦ (hS b).mp)
  refine ⟨_,_,hq,fun k l hl hk ↦ ?_⟩
  rcases lt_trichotomy j l with hj|rfl|hj
  · exact hq' _ _ hj hk
  · by_cases he : k = i
    · subst k
      rw [weight,if_pos hi]
      exact hq₀
    have hh := hq'' k hk he
    rwa [if_pos ((hS k).mpr ⟨hk,he⟩)] at hh
  exact False.elim (hi.2 hl hj)

end Root
end BUFM.LLC
end

end


-- PModulus
section




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey


open PositiveBG.Hermitian Census Isobaric.Chamber
namespace Moduli

theorem maximal_chunk (T : PanelTopology P) :
    letI := T.top
    letI := T.ring
    Chunk ⊤ (P.hyp ι) := by
  letI := T.top
  letI := T.ring
  exact ⟨le_top,T.compact_gl _,(T.open_gl ι).isOpen_range.preimage continuous_subtype_val⟩

variable [CharZero K] (T : PanelTopology P)

include T in
theorem transfer_axis {x : c.group P} {i : ι} (hx : x.val = step P {i}) :
    letI := T.top
    letI := T.ring
    letI := T.sep
    transfer (K:=K) (block_closed T c) (maximal_chunk T) x *
      (Fintype.card P.K : K) ^ (weight (ahead c) i) = 1 := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  have hd : PositiveBG.Hermitian.dual x.val = x.val⁻¹ := by rw [hx,dual_axis]
  let h := maximal_chunk (ι:=ι) T
  let hc := block_closed T c
  have hv : volume K (carry x.val (P.hyp ι)) (P.hyp ι) = 1 := by
    rw [volume,symmetric_index PositiveBG.Hermitian.dual dual_hyp hd,div_self ((h.carry x.val).ne h)]
  have hn : volume K (c.group P ⊓ carry x.val (P.hyp ι)) (c.group P ⊓ P.hyp ι) ≠ 0 :=
    ((h.carry x.val).cut hc).volume_ne (h.cut hc)
  have hs := symmetric_sub (M:=(parahoric c P).map (clipping c P))
    PositiveBG.Hermitian.dual (dual_levi c) hd
  unfold parahoric at hs
  have he : (clipping c P).ker = radicalIn c P :=
    Subgroup.ext (fun y ↦ ((clippingProj c c 1 P).kern y).symm)
  have hh : volume K (c.group P ⊓ carry x.val (P.hyp ι)) (c.group P ⊓ P.hyp ι) =
      (Fintype.card P.K : K) ^ (weight (ahead c) i) := by
    rw [volume_to_subgroup x] at hn ⊢
    rw [volume_ker (clipping c P) (show clipping c P x = x from
      Subtype.ext ((clip_step c hx).trans hx.symm)) (clippingProj c c 1 P).idem
      (fun _ hh ↦ clip_hyp c hh) hs hn,he]
    exact (full_pattern c P).axis T hx
  rw [transfer_value,mass,hv,← hh,one_div,inv_mul_cancel₀ hn]

theorem modulus (l : Local.Factors P)
    (hμ : (μ (Multiplicative.ofAdd 2)).val = (Fintype.card P.K : K)) :
    letI := T.top
    letI := T.ring
    letI := T.sep
    transfer (K:=K) (block_closed T c) (maximal_chunk T) * (normChar c μ P d 0)^2 = 1 := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  apply parabolic_chars d c
  · intro x hx
    obtain ⟨H,_,hH,he⟩ := unipotent_bounded c T l {x.val} isCompact_singleton (Set.singleton_subset_iff.mpr hx)
    change transfer (K:=K) (block_closed T c) (maximal_chunk T) x * (μ (c.normalize P d 0 x)).val ^ 2 = 1
    rw [transfer_compact _ _ x hH (he (Set.mem_singleton _)),
      norm_on_radical c d 0 ⟨x.val,hx⟩]
    simp
  · intro x hx
    change transfer (K:=K) (block_closed T c) (maximal_chunk T) x * (μ (c.normalize P d 0 x)).val ^ 2 = 1
    rw [transfer_value,carry_self hx,mass_self,normalize_hyp c d 0 hx]
    simp
  intro v x hx
  change transfer (K:=K) (block_closed T c) (maximal_chunk T) x * (μ (c.normalize P d 0 x)).val ^ 2 = 1
  have hm := transfer_axis (K:=K) c T hx
  rw [root_power μ hμ,two_mul] at hm
  rw [normalized_step d c hx,Pi.zero_apply,add_zero,pow_two,← Units.val_mul,← map_mul]
  exact hm

#print axioms modulus
end Moduli

end BUFM.LLC
end

end


-- SOpposite
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open PositiveBG.Hermitian Census Isobaric.Chamber
namespace Moduli

def reflect (ι : Type u) [Fintype ι] [LinearOrder ι] : ιᵒᵈ ≃o ι :=
  (Fintype.orderIsoFinOfCardEq ιᵒᵈ rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq _ (Fintype.card_congr OrderDual.toDual))

def opposite : Blocks ι (fun i : Iᵒᵈ ↦ D (OrderDual.ofDual i)) where
  e := (reflect ι).symm.toEquiv.trans (rev b).e
  sorted := fun _ _ h ↦ (rev b).sorted ((reflect ι).symm.monotone h)

def mirror (ι F : Type u) [Fintype ι] [LinearOrder ι] [Field F] : GL ι F :=
  Cells.weyl ((reflect ι).toEquiv : Equiv.Perm ι)

theorem mirrored (g : GL ι P.F) (i j : ι) :
    let w := mirror ι P.F
    (w⁻¹ * g * w).val i j = g.val ((reflect ι) i) ((reflect ι) j) := by
  let w := mirror ι P.F
  have h : (w*(w⁻¹*g*w)*w⁻¹).val ((reflect ι) i) ((reflect ι) j) = (w⁻¹*g*w).val i j :=
    Cells.weyl_conjugate ((reflect ι).toEquiv : Equiv.Perm ι) _ i j
  rw [← mul_assoc,mul_inv_cancel_right,mul_inv_cancel_left] at h
  exact h.symm

def back (g : (opposite b).group P) : (rev b).group P :=
  ⟨(mirror ι P.F)⁻¹ * g.val * mirror ι P.F, by
    intro i j h
    rw [mirrored]
    apply g.prop
    change ((rev b).e ((reflect ι).symm ((reflect ι) j))).1 <
      ((rev b).e ((reflect ι).symm ((reflect ι) i))).1
    rwa [OrderIso.symm_apply_apply,OrderIso.symm_apply_apply]⟩

theorem back_proj (g : (opposite b).group P) (i : Iᵒᵈ) :
    (rev b).project P i (back b g) = (opposite b).project P i g := by
  apply Units.ext
  apply Matrix.ext
  intro j k
  exact mirrored _ _ _

def turned (g : (opposite b).group P) : b.group P :=
  ⟨PositiveBG.Hermitian.dual (back b g).val,(rev_mem b _).mp
    (by
      let v : GL ι P.F := (back b g).val
      have h : dual (dual v) = v := flip_twice _
      rw [h]
      exact (back b g).prop)⟩

theorem turn_proj (g : (opposite b).group P) (i : I) :
    b.project P i (turned b g) =
    PositiveBG.Hermitian.dual ((opposite b).project P (OrderDual.toDual i) g) := by
  have h : rev_map b P (turned b g) = back b g := Subtype.ext (flip_twice _)
  rw [← back_proj,← h,rev_proj]
  exact (flip_twice _).symm


theorem turn_det (g : (opposite b).group P) (i : I) :
    (opposite b).valDet P d g (OrderDual.toDual i) = -b.valDet P d (turned b g) i := by
  have h : rev_map b P (turned b g) = back b g := Subtype.ext (flip_twice _)
  rw [← rev_det, h, valDet, valDet, back_proj]

theorem turn_degree (g : (opposite b).group P) :
    (opposite b).normalize P d (fun i ↦ -a (OrderDual.ofDual i)) g =
      b.normalize P d a (turned b g) := by
  change Multiplicative.ofAdd (normalizedDegree _ _ _) = Multiplicative.ofAdd (normalizedDegree _ _ _)
  apply congrArg
  unfold normalizedDegree
  have ht (i : Iᵒᵈ) : (opposite b).valDet P d g i =
      -b.valDet P d (turned b g) (OrderDual.ofDual i) := turn_det b d g _
  congr 1
  · unfold modulusDegree
    rw [Finset.sum_comm]
    apply Fintype.sum_equiv (OrderDual.ofDual : Iᵒᵈ ≃ I)
    intro i
    apply Fintype.sum_equiv (OrderDual.ofDual : Iᵒᵈ ≃ I)
    intro j
    change (if OrderDual.ofDual i < OrderDual.ofDual j then _ else _) = _
    split
    · rw [ht,ht]
      ring
    rfl
  apply Fintype.sum_equiv (OrderDual.ofDual : Iᵒᵈ ≃ I)
  intro i
  rw [ht,neg_mul_neg]

end Moduli
end BUFM.LLC
end

end


-- WTwist
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}
variable {I : Type u} [Group I] [TopologicalSpace I] {i : I →* G} {f : G}
namespace Rep
variable {A B C : Rep G}

variable {χ : G →* ℂˣ}

theorem Simple.twist (h : A.Simple) (χ : G →* ℂˣ) : (A.twist χ).Simple := by
  refine ⟨h.nonzero,fun U hu ↦ h.all U ?_⟩
  intro g x hx
  have he : (χ g).val • A.r g x ∈ U := hu g _ hx
  have k := U.smul_mem (χ g)⁻¹.val he
  rw [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at k
  exact k

def twistCode (χ : G →* ℂˣ) : Code G →+ Code G where
  toFun := Quotient.lift (fun A : Rep G ↦ (A.twist χ).code)
    fun _ _ h ↦ code_iff.mpr ⟨h.some.twist χ⟩
  map_zero' := zero_dim (A:=(zeroRep G).twist χ) (degree_zero (G:=G))
  map_add' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ A =>
    induction b using Quotient.inductionOn with
    | _ B =>
    exact (code_iff (A := (A.plus B).twist χ) (B := (A.twist χ).plus (B.twist χ))).mpr
      ⟨⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩⟩

theorem twist_code (χ : G →* ℂˣ) (A : Rep G) : (A.twist χ).code = twistCode χ A.code := rfl

@[simp] theorem degree_twist (χ : G →* ℂˣ) (a : Code G) :
    degree (twistCode χ a) = degree a := Quotient.inductionOn a (fun _ ↦ rfl)

@[simp] theorem twist_one (a : Code G) : twistCode 1 a = a := by
  induction a using Quotient.inductionOn with
  | _ A =>
  refine code_iff.mpr ⟨⟨LinearEquiv.refl _ _,fun g x ↦ ?_⟩⟩
  exact one_smul ℂ _

theorem twist_twice (χ ψ : G →* ℂˣ) (a : Code G) :
    twistCode χ (twistCode ψ a) = twistCode (χ * ψ) a := by
  induction a using Quotient.inductionOn with
  | _ A =>
  refine code_iff.mpr ⟨⟨LinearEquiv.refl _ _,fun g x ↦ ?_⟩⟩
  exact smul_smul (χ g).val (ψ g).val _

def twistAtom (hc : IsLocallyConstant (fun x ↦ χ (i x))) (a : Atom i f) : Atom i f :=
  ⟨twistCode χ a.val,_,by rw [twist_code,rep_code],(rep_good a).twist hc,
    (rep_simple a).twist χ⟩

theorem formal_twist (hc : IsLocallyConstant (fun x ↦ χ (i x))) (s : Multiset (Atom i f)) :
    formal (s.map (twistAtom hc)) = twistCode χ (formal s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons,formal_cons,formal_cons,map_add,ih]
    rfl

end Rep

end WD

end BUFM.LLC
end

end


-- WDual
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}
namespace Rep
variable {A B C : Rep G}

def dual (A : Rep G) : Rep G where
  E := Dual ℂ A.E
  r := {
    toFun g := (A.r g⁻¹).dualMap
    map_one' := by
      rw [inv_one,map_one]
      rfl
    map_mul' := by
      intro g h
      rw [mul_inv_rev,map_mul]
      rfl }

theorem dual_dim (A : Rep G) : A.dual.dim = A.dim := Subspace.dual_finrank_eq

def Iso.dual (h : Iso A B) : Iso A.dual B.dual where
  e := h.e.symm.dualMap
  law := by
    intro g x
    apply LinearMap.ext
    intro y
    change Dual ℂ A.E at x
    exact congrArg x (h.symm.law g⁻¹ y).symm

def bidual (A : Rep G) : Iso A A.dual.dual where
  e := Module.evalEquiv ℂ A.E
  law := by
    intro g x
    apply LinearMap.ext
    intro y
    change Dual ℂ A.E at y
    change y (A.r g x) = y (A.r g⁻¹⁻¹ x)
    rw [inv_inv]

def dualPlus (A B : Rep G) : Iso (A.dual.plus B.dual) (A.plus B).dual where
  e := Module.dualProdDualEquivDual ℂ A.E B.E
  law := fun _ _ ↦ rfl

def dualCode : Code G →+ Code G where
  toFun := Quotient.lift (fun A : Rep G ↦ A.dual.code)
    fun _ _ h ↦ code_iff.mpr ⟨h.some.dual⟩
  map_zero' := zero_dim (A:=(zeroRep G).dual) ((dual_dim _).trans (degree_zero (G:=G)))
  map_add' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ A =>
    induction b using Quotient.inductionOn with
    | _ B =>
    exact code_iff.mpr ⟨(dualPlus A B).symm⟩

theorem dual_code (A : Rep G) : A.dual.code = dualCode A.code := rfl

@[simp] theorem degree_dual (a : Code G) :
    degree (dualCode a) = degree a := Quotient.inductionOn a dual_dim

@[simp] theorem dual_twice (a : Code G) : dualCode (dualCode a) = a :=
  Quotient.inductionOn a (fun A ↦ code_iff.mpr ⟨(bidual A).symm⟩)

theorem dual_twist (χ : G →* ℂˣ) (a : Code G) :
    dualCode (twistCode χ a) = twistCode χ⁻¹ (dualCode a) := by
  induction a using Quotient.inductionOn with
  | _ A =>
  refine code_iff.mpr ⟨⟨LinearEquiv.refl _ _,fun g x ↦ ?_⟩⟩
  apply LinearMap.ext
  intro y
  change Dual ℂ A.E at x
  change x ((χ g⁻¹).val • A.r g⁻¹ y) = (χ g)⁻¹.val • x (A.r g⁻¹ y)
  rw [map_inv,map_smul]

theorem Simple.dual (h : A.Simple) : A.dual.Simple := by
  constructor
  · exact Module.finrank_pos_iff.mp ((dual_dim A).symm ▸
      (show 0 < A.dim from Module.finrank_pos_iff.mpr h.nonzero))
  intro U hu
  change Submodule ℂ (Dual ℂ A.E) at U
  have hv : stable A.r U.dualCoannihilator := by
    intro g x hx
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    intro y hy
    have hk := hx _ (hu g⁻¹ _ hy)
    change y (A.r g⁻¹⁻¹ x) = 0 at hk
    rwa [inv_inv] at hk
  have he : U.dualCoannihilator.dualAnnihilator = U :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rcases h.all _ hv with hb|ht
  · rw [hb,Submodule.dualAnnihilator_bot] at he
    exact .inr he.symm
  · rw [ht,Submodule.dualAnnihilator_top] at he
    exact .inl he.symm

end Rep

namespace Pair
variable {A B : Pair G}

def dual (A : Pair G) : Pair G := ⟨A.toRep.dual,-A.N.dualMap⟩

def Iso.dual (h : Iso A B) : Iso A.dual B.dual :=
  ⟨h.toIso.dual,fun x ↦ LinearMap.ext fun y ↦ congrArg (fun z ↦ -(show Dual ℂ A.E from x) z) (h.symm.mon y).symm⟩

def bidual (A : Pair G) : Iso A A.dual.dual :=
  ⟨Rep.bidual _,fun x ↦ LinearMap.ext fun y ↦ (neg_neg ((show Dual ℂ A.E from y) (A.N x))).symm⟩

def dualCode : Code G → Code G :=
  Quotient.lift (fun A : Pair G ↦ A.dual.code) fun _ _ h ↦ code_iff.mpr ⟨h.some.dual⟩

@[simp] theorem dual_twice (a : Code G) : dualCode (dualCode a) = a :=
  Quotient.inductionOn a (fun A ↦ code_iff.mpr ⟨(bidual A).symm⟩)

end Pair

end WD

end BUFM.LLC
end

end


-- WSlot
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

variable {A : Fin n → Rep G}

def slot (A : Fin n → Rep G) (i : Fin n) (j : Fin (i.val+1)) : (A i).E →ₗ[ℂ] Col A :=
  (LinearMap.single ℂ (fun k : Fin n ↦ Fin (k.val+1) → (A k).E) i).comp
    (LinearMap.single ℂ (fun _ : Fin (i.val+1) ↦ (A i).E) j)

theorem slot_i {i : Fin n} {j : Fin (i.val+1)} (x : (A i).E) :
    slot A i j x i = Pi.single j x := Pi.single_eq_same i _

theorem slot_ne {i k : Fin n} (h : k ≠ i) {j : Fin (i.val+1)} (x : (A i).E) :
    slot A i j x k = 0 := Pi.single_eq_of_ne h _

theorem slot_sum (x : Col A) : (∑ i, ∑ j, slot A i j (x i j)) = x := by
  simp only [slot,LinearMap.comp_apply,← map_sum]
  simp only [LinearMap.single_apply,Finset.univ_sum_single]

theorem slot_action (q : G →* ℂˣ) (g : G) {i : Fin n} {j : Fin (i.val+1)} (x : (A i).E) :
    action q A g (slot A i j x) =
      (q g).val ^ (2*j.val) • slot A i j ((A i).r g x) := by
  funext k l
  rw [action_apply,Pi.smul_apply,Pi.smul_apply]
  by_cases hk : k = i
  · subst k
    rw [slot_i,slot_i]
    by_cases hl : l = j
    · subst l
      rw [Pi.single_eq_same,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hl,map_zero,smul_zero,smul_zero]
  rw [slot_ne hk,slot_ne hk,Pi.zero_apply,map_zero,smul_zero,smul_zero]

theorem slot_last {i : Fin n} (x : (A i).E) : shift A (slot A i (Fin.last _) x) = 0 := by
  funext k l
  rw [shift_apply,Pi.zero_apply,Pi.zero_apply]
  cases l using Fin.cases with
  | zero => rw [step_zero]
  | succ l =>
    rw [step_succ]
    by_cases hk : k = i
    · subst k
      rw [slot_i,Pi.single_eq_of_ne (Fin.castSucc_ne_last _)]
    rw [slot_ne hk,Pi.zero_apply]

theorem slot_shift {i : Fin n} (j : Fin i.val) (x : (A i).E) :
    shift A (slot A i j.castSucc x) = slot A i j.succ x := by
  funext k l
  rw [shift_apply]
  by_cases hk : k = i
  · subst k
    rw [slot_i,slot_i]
    cases l using Fin.cases with
    | zero => rw [step_zero,Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm]
    | succ l =>
      rw [step_succ]
      by_cases he : l = j
      · subst l
        rw [Pi.single_eq_same,Pi.single_eq_same]
      rw [Pi.single_eq_of_ne (show l.castSucc ≠ j.castSucc from fun h ↦ he (Fin.castSucc_injective _ h)),
        Pi.single_eq_of_ne (show l.succ ≠ j.succ from fun h ↦ he (Fin.succ_injective _ h))]
  rw [slot_ne hk,slot_ne hk]
  cases l using Fin.cases <;> simp

end WD

end BUFM.LLC
end

end


-- WUnderlying
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}
namespace Rep
variable {A B C : Rep G}

def direct (A : Fin n → Rep G) : Rep G where
  E := (j : Fin n) → (A j).E
  r := {
    toFun g := overPi (fun j ↦ (A j).r g)
    map_one' := by
      apply LinearMap.ext
      intro x
      funext j
      change (A j).r 1 (x j) = x j
      rw [map_one,End.one_apply]
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      funext j
      change (A j).r (g*h) (x j) = (A j).r g ((A j).r h (x j))
      rw [map_mul,End.mul_apply] }

def splitFirst (A : Fin (n+1) → Rep G) :
    Iso (direct A) ((A 0).plus (direct fun j : Fin n ↦ A j.succ)) where
  e := {
    (Fin.consEquiv (fun j ↦ (A j).E)).symm with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  law := fun _ _ ↦ rfl

theorem code_direct (A : Fin n → Rep G) : (direct A).code = ∑ j, (A j).code := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.sum_empty]
    apply zero_dim
    exact finrank_zero_iff.mpr (show Subsingleton ((j : Fin 0) → (A j).E) from inferInstance)
  | succ n ih =>
    rw [code_iff.mpr ⟨splitFirst A⟩,code_plus,ih,Fin.sum_univ_succ]

end Rep

theorem underlying (q : G →* ℂˣ) (A : Fin n → Rep G) :
    (strings q A).toRep.code =
      ∑ i, ∑ j : Fin (i.val+1), Rep.twistCode (q^(2*j.val)) (A i).code := by
  let B (i : Fin n) (j : Fin (i.val+1)) := (A i).twist (q^(2*j.val))
  have he : Rep.Iso (strings q A).toRep (Rep.direct fun i ↦ Rep.direct (B i)) := by
    refine ⟨LinearEquiv.refl _ _,fun g x ↦ ?_⟩
    funext i j
    change (q g).val ^ (2*j.val) • (A i).r g (x i j) =
      ((q^(2*j.val)) g).val • (A i).r g (x i j)
    rw [MonoidHom.pow_apply,Units.val_pow_eq_pow_val]
  rw [Rep.code_iff.mpr ⟨he⟩,Rep.code_direct]
  exact Finset.sum_congr rfl fun i _ ↦ Rep.code_direct (B i)

end WD

end BUFM.LLC
end

end


-- WAtomDual
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}
variable {I : Type u} [Group I] [TopologicalSpace I] {i : I →* G} {f : G}

variable {A : Rep G}

theorem stable_inv (f : G) {U : Submodule ℂ A.E} (h : U ∈ (A.r f).invtSubmodule) :
    U ∈ (A.r f⁻¹).invtSubmodule := by
  have hk (x : A.E) : A.r f⁻¹ (A.r f x) = x := by
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  let a := (A.r f).restrict (p:=U) h
  have hi : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    rw [← hk x.val,← hk y.val]
    exact congrArg (A.r f⁻¹) (congrArg Subtype.val h)
  intro x hx
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective (f:=a) hi ⟨x,hx⟩
  have he : A.r f y.val = x := congrArg Subtype.val hy
  rw [Submodule.mem_comap,← he,hk]
  exact y.prop

theorem Good.dual (h : Good i f A) : Good i f A.dual := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h.lc x] with y hy
    change A.r (i y) = A.r (i x) at hy
    change (A.r (i y)⁻¹).dualMap = (A.r (i x)⁻¹).dualMap
    rw [← mul_one (A.r (i y)⁻¹),← map_one A.r,← mul_inv_cancel (i x), map_mul,← hy,
      ← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  rw [End.isSemisimple_iff]
  intro U hu
  change Submodule ℂ (Dual ℂ A.E) at U
  have hsv : U.dualCoannihilator ∈ (A.r f⁻¹).invtSubmodule := by
    intro x hx
    rw [Submodule.mem_comap]
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    exact fun y hy ↦ hx _ (hu hy)
  have ht := stable_inv (A:=A) _ hsv
  rw [inv_inv] at ht
  obtain ⟨V,hv,hc⟩ := End.isSemisimple_iff.mp h.ss _ ht
  have he := Subspace.isCompl_dualAnnihilator hc
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at he
  refine ⟨V.dualAnnihilator,?_,he⟩
  intro y hy
  change Dual ℂ A.E at y
  rw [Submodule.mem_comap]
  rw [Submodule.mem_dualAnnihilator] at hy ⊢
  intro x hx
  exact hy _ (stable_inv (A:=A) _ hv hx)

namespace Rep

def dualAtom (a : Atom i f) : Atom i f :=
  ⟨dualCode a.val,_,by rw [dual_code,rep_code],(rep_good a).dual,(rep_simple a).dual⟩

@[simp] theorem dual_twice_atom (a : Atom i f) : dualAtom (dualAtom a) = a :=
  Subtype.ext (dual_twice _)

theorem formal_dual (s : Multiset (Atom i f)) :
    formal (s.map dualAtom) = dualCode (formal s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons,formal_cons,formal_cons,map_add,ih]
    rfl

end Rep

end WD

end BUFM.LLC
end

end


-- WDualMatrix
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

open Matrix

def toDual (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] Dual ℂ ((Fin n → ℂ)) where
  toFun x := {
    toFun y := x ⬝ᵥ y
    map_add' := dotProduct_add x
    map_smul' := fun c y ↦ dotProduct_smul c x y }
  map_add' x y := LinearMap.ext fun z ↦ add_dotProduct x y z
  map_smul' c x := LinearMap.ext fun y ↦ smul_dotProduct c x y

theorem toDual_inj (n : ℕ) : Function.Injective (toDual n) := by
  intro x y h
  funext i
  have he : (x ⬝ᵥ Pi.single i 1) = y ⬝ᵥ Pi.single i 1 := LinearMap.congr_fun h _
  rwa [dotProduct_single,dotProduct_single,mul_one,mul_one] at he

def dotIso (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℂ] Dual ℂ ((Fin n → ℂ)) :=
  LinearEquiv.ofBijective (toDual n)
    ⟨toDual_inj _, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=toDual n) Subspace.dual_finrank_eq.symm).mp (toDual_inj _)⟩

theorem dotTranspose (A : Matrix (Fin n) (Fin n) ℂ) (x : (Fin n → ℂ)) :
    dotIso n (toLin' Aᵀ x) = (toLin' A).dualMap (dotIso n x) := by
  apply LinearMap.ext
  intro y
  change Aᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ A *ᵥ y
  rw [mulVec_transpose,dotProduct_mulVec]

theorem dotNegative (A : Matrix (Fin n) (Fin n) ℂ) (x : (Fin n → ℂ)) :
    dotIso n (toLin' (-Aᵀ) x) = -((toLin' A).dualMap (dotIso n x)) := by
  rw [map_neg,LinearMap.neg_apply,map_neg,dotTranspose]

end WD

end BUFM.LLC
end

end


-- WFixed
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}
variable {I : Type u} [Group I] [TopologicalSpace I] {i : I →* G} {f : G}
namespace Rep
variable {A B C : Rep G}

theorem Simple.iso (h : A.Simple) (e : Iso A B) : B.Simple := by
  letI : Nontrivial A.E := h.nonzero
  refine ⟨e.e.injective.nontrivial,?_⟩
  intro U hu
  have hs : stable A.r (U.comap e.e.toLinearMap) := by
    intro g x hx
    change e.e (A.r g x) ∈ U
    rw [e.law]
    exact hu g _ hx
  have he : (U.comap e.e.toLinearMap).map e.e.toLinearMap = U :=
    Submodule.map_comap_eq_of_surjective e.e.surjective U
  rcases h.all _ hs with hb|ht
  · rw [hb,Submodule.map_bot] at he
    exact .inl he.symm
  · rw [ht,Submodule.map_top,show LinearMap.range e.e.toLinearMap = ⊤ from LinearMap.range_eq_top.mpr e.e.surjective] at he
    exact .inr he.symm

def trivialAt (a : G) : Code G → Prop :=
  Quotient.lift (fun A : Rep G ↦ ∀ x, A.r a x = x) fun A B h ↦ by
    have aux {A B : Rep G} (e : Iso A B) (h : ∀ x, A.r a x = x) (y : B.E) :
        B.r a y = y := by
      obtain ⟨x,rfl⟩ := e.e.surjective y
      rw [← e.law,h]
    exact propext ⟨aux h.some,aux h.some.symm⟩

theorem trivialAt_code (a : G) (A : Rep G) :
    trivialAt a A.code ↔ ∀ x, A.r a x = x := Iff.rfl

@[simp] theorem trivialAt_zero (a : G) : trivialAt a (0 : Code G) :=
  fun _ ↦ Subsingleton.elim _ _

@[simp] theorem trivialAt_add (a : G) (x y : Code G) :
    trivialAt a (x+y) ↔ trivialAt a x ∧ trivialAt a y := by
  induction x using Quotient.inductionOn with
  | _ A =>
  induction y using Quotient.inductionOn with
  | _ B =>
  exact ⟨fun h ↦ ⟨fun x ↦ congrArg Prod.fst (h (x,0)),fun y ↦ congrArg Prod.snd (h (0,y))⟩,
    fun ⟨h,k⟩ z ↦ Prod.ext (h z.1) (k z.2)⟩

@[simp] theorem trivialAt_formal (a : G) (s : Multiset (Atom i f)) :
    trivialAt a (formal s) ↔ ∀ b ∈ s, trivialAt a b.val := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp [ih]

theorem formal_empty_iff (s : Multiset (Atom i f)) :
    formal s = 0 ↔ s = 0 := ⟨fun h ↦ formal_inj (h.trans formal_empty.symm),by rintro rfl; rfl⟩

end Rep

variable {A : Fin n → Rep G}

theorem shift_zero : shift A = 0 ↔ ∀ i : Fin n, 0 < i.val → (A i).code = 0 := by
  constructor
  · intro h i hi
    apply Rep.zero_dim
    apply finrank_zero_iff.mpr
    apply subsingleton_of_forall_eq 0
    intro x
    have he := first_killed (x:=push A i x)
      (show (shift A ^ 1) (push A i x) = 0 by rw [pow_one,h,LinearMap.zero_apply]) hi
    rwa [push_head] at he
  intro h
  apply LinearMap.ext
  intro x
  funext i j
  cases j using Fin.cases with
  | zero => rw [shift_apply, step_zero]; rfl
  | succ j =>
    have hz : Subsingleton (A i).E := finrank_zero_iff.mp
      ((congrArg Rep.degree (h i (Nat.zero_lt_of_lt j.isLt))).trans Rep.degree_zero)
    exact Subsingleton.elim _ _

theorem trivial_action {g : G} (hq : q g = 1) :
    Rep.trivialAt g (strings q A).toRep.code ↔ ∀ i, Rep.trivialAt g (A i).code := by
  constructor
  · intro h i x
    have he : action q A g (push A i x) = push A i x := h _
    rw [← push_action] at he
    exact (push_head i _).symm.trans ((congrArg (fun z ↦ z i 0) he).trans (push_head i x))
  intro h x
  funext i j
  change action q A g x i j = _
  rw [action_apply,hq,Units.val_one,one_pow,one_smul]
  exact h i _

end WD

end BUFM.LLC
end

end


-- WMirror
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

abbrev Opp (A : Fin n → Rep G) := (i : Fin n) → Fin (i.val+1) → Dual ℂ (A i).E

def mirror (A : Fin n → Rep G) : Dual ℂ (Col A) →ₗ[ℂ] Opp A :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ (-1:ℂ)^j.val • (slot A i j.rev).dualMap

theorem mirror_eval {A : Fin n → Rep G} (p : Dual ℂ (Col A)) (i : Fin n)
    (j : Fin (i.val+1)) (x : (A i).E) :
    mirror A p i j x = (-1:ℂ)^j.val * p (slot A i j.rev x) := rfl

theorem mirror_inj (A : Fin n → Rep G) : Function.Injective (mirror A) := by
  intro p r h
  apply LinearMap.ext
  intro x
  rw [← slot_sum x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : mirror A p i j.rev (x i j) = mirror A r i j.rev (x i j) := by rw [h]
  rw [mirror_eval,mirror_eval,Fin.rev_rev] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

theorem col_dual_dim (A : Fin n → Rep G) : finrank ℂ (Dual ℂ (Col A)) = finrank ℂ (Opp A) := by
  rw [Subspace.dual_finrank_eq,finrank_pi_fintype,finrank_pi_fintype]
  simp_rw [finrank_pi_fintype,Subspace.dual_finrank_eq]

def opposite (A : Fin n → Rep G) : Dual ℂ (Col A) ≃ₗ[ℂ] Opp A :=
  LinearEquiv.ofBijective (mirror A)
    ⟨mirror_inj A,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=mirror A) (col_dual_dim A)).mp (mirror_inj A)⟩

def reverseRow (q : G →* ℂˣ) (A : Fin n → Rep G) (i : Fin n) : Rep G :=
  (A i).dual.twist ((q^(2*i.val))⁻¹)

theorem reverse_exp (g : G) (j : Fin (m+1)) :
    (q g⁻¹).val ^ (2*j.rev.val) =
      (q g).val ^ (2*j.val) * ((q^(2*m))⁻¹ g).val := by
  rw [map_inv,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,
    ← Units.val_mul,MonoidHom.inv_apply,MonoidHom.pow_apply]
  apply congrArg Units.val
  rw [inv_pow,show 2*m = 2*(j.rev.val+j.val) from congrArg (2*·) (Fin.rev_add_cast j).symm,
    Nat.mul_add,pow_add,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

def dual_strings (q : G →* ℂˣ) (A : Fin n → Rep G) :
    Pair.Iso (strings q A).dual (strings q (reverseRow q A)) where
  e := opposite A
  law := by
    intro g p
    change Dual ℂ (Col A) at p
    funext i j
    apply LinearMap.ext
    intro x
    change mirror A ((action q A g⁻¹).dualMap p) i j x = (q g).val ^ (2*j.val) •
      (((q^(2*i.val))⁻¹ g).val • mirror A p i j ((A i).r g⁻¹ x))
    rw [mirror_eval,LinearMap.dualMap_apply,slot_action,map_smul,mirror_eval,reverse_exp]
    simp only [smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]
  mon := by
    intro p
    change Dual ℂ (Col A) at p
    funext i j
    apply LinearMap.ext
    intro x
    change mirror A (-(shift A).dualMap p) i j x = step (mirror A p i) j x
    rw [mirror_eval,LinearMap.neg_apply,LinearMap.dualMap_apply]
    cases j using Fin.cases with
    | zero => simp only [step_zero,Fin.rev_zero,slot_last,map_zero,neg_zero,mul_zero,LinearMap.zero_apply]
    | succ j =>
      rw [Fin.rev_succ,slot_shift,step_succ,mirror_eval,Fin.rev_castSucc,
        Fin.coe_castSucc,Fin.val_succ,pow_succ,mul_neg_one,neg_mul_neg]

end WD

end BUFM.LLC
end

end


-- WProjectors
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

namespace Pair

def Indecomposable (A : Pair G) : Prop :=
  ∀ P : End ℂ A.E, (∀ g, Commute P (A.r g)) → Commute P A.N →
    IsIdempotentElem P → P = 0 ∨ P = 1

theorem Indecomposable.iso {A B : Pair G} (h : A.Indecomposable) (e : Iso A B) :
    B.Indecomposable := by
  intro P hp hn hi
  let R := e.e.symm.conjRingEquiv
  have hu (g) : R (B.r g) = A.r g := by
    apply LinearMap.ext
    intro x
    change e.e.symm (B.r g (e.e x)) = A.r g x
    rw [← e.law,LinearEquiv.symm_apply_apply]
  have hv : R B.N = A.N := by
    apply LinearMap.ext
    intro x
    change e.e.symm (B.N (e.e x)) = A.N x
    rw [← e.mon,LinearEquiv.symm_apply_apply]
  have hs := h (R P) (fun g ↦ by rw [← hu g]; exact (hp g).map R)
    (by rw [← hv]; exact hn.map R) (by
      change R P * R P = R P
      rw [← map_mul, hi.eq])
  rcases hs with he|he
  · exact .inl (R.injective (he.trans (map_zero R).symm))
  · exact .inr (R.injective (he.trans (map_one R).symm))

end Pair

variable {A : Fin n → Rep G}

theorem at_end (i : Fin n) (h : ∀ j, j ≠ i → (A j).code = 0)
    {x : Col A} (hx : shift A x = 0) :
    slot A i (Fin.last _) (x i (Fin.last _)) = x := by
  funext k l
  by_cases he : k = i
  · subst k
    rw [slot_i]
    cases l using Fin.lastCases with
    | last => rw [Pi.single_eq_same]
    | cast j =>
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last _)]
      have ht : shift A x i j.succ = 0 := congrArg (fun z : Col A ↦ z i j.succ) hx
      rw [shift_apply,step_succ] at ht
      exact ht.symm
  have hz : Subsingleton (A k).E := finrank_zero_iff.mp
    ((congrArg Rep.degree (h k he)).trans Rep.degree_zero)
  exact Subsingleton.elim _ _

theorem determined_by_end (P : End ℂ (Col A)) (hc : Commute P (shift A))
    (hp : IsIdempotentElem P) (hz : ∀ x, shift A x = 0 → P x = 0) : P = 0 := by
  suffices ∀ k : ℕ, ∀ x, (shift A^k) x = 0 → P x = 0 by
    exact LinearMap.ext fun x ↦ this n x (by rw [shift_nil,LinearMap.zero_apply])
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [pow_zero,End.one_apply] at hx
    rw [hx,map_zero]
  | succ k ih =>
    intro x hx
    rw [pow_succ,End.mul_apply] at hx
    have hd : shift A (P x) = 0 :=
      (congrArg (fun T : End ℂ (Col A) ↦ T x) hc.eq.symm).trans (ih _ hx)
    exact (congrArg (fun T : End ℂ (Col A) ↦ T x) hp.eq.symm).trans (hz _ hd)

theorem one_row (q : G →* ℂˣ) (i : Fin n) (h : ∀ j, j ≠ i → (A j).code = 0)
    (hs : (A i).Simple) : (strings q A).Indecomposable := by
  intro P hp hn hi
  change End ℂ (Col A) at P
  let L := slot A i (Fin.last _)
  let U := LinearMap.ker (P.comp L)
  have hu : stable (A i).r U := by
    intro g x hx
    change P (L x) = 0 at hx
    change P (L ((A i).r g x)) = 0
    have he : P (action q A g (L x)) = action q A g (P (L x)) :=
      congrArg (fun T : End ℂ (Col A) ↦ T (L x)) (hp g).eq
    rw [hx,map_zero] at he
    dsimp only [L] at he
    rw [slot_action,map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ (q g).ne_zero)
  rcases hs.all U hu with hb|ht
  · right
    symm
    apply sub_eq_zero.mp
    apply determined_by_end (1-P) (Commute.one_left _ |>.sub_left hn) hi.one_sub
    intro x hx
    have hz : shift A ((1-P) x) = 0 := by
      have hk : shift A (P x) = P (shift A x) :=
        congrArg (fun T : End ℂ (Col A) ↦ T x) hn.eq.symm
      rw [LinearMap.sub_apply,End.one_apply,map_sub,hk,hx,map_zero,sub_zero]
    let y := ((1-P) x) i (Fin.last _)
    have he : L y = (1-P) x := at_end i h hz
    have hy : y ∈ U := by
      change P (L y) = 0
      rw [he,← End.mul_apply,mul_sub,mul_one,hi.eq,sub_self,LinearMap.zero_apply]
    rw [hb,Submodule.mem_bot] at hy
    rw [← he,hy,map_zero]
  · left
    apply determined_by_end P hn hi
    intro x hx
    rw [← at_end i h hx]
    exact show x i (Fin.last _) ∈ U by rw [ht]; exact Submodule.mem_top

end WD

end BUFM.LLC
end

end


-- YEmbed
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

namespace Shuffle

open PositiveBG.ChangeBasis
variable (φ : J → I) (i : I)

variable {b c σ φ i}
namespace Frame
variable (m : Frame b c σ φ i)

def inner (P : Panel.Place.{u}) : m.part.group P →* b.group P :=
  (b.insert P i).comp ((gl m.spin P.F).toMonoidHom.comp (m.part.group P).subtype)

def outer (P : Panel.Place.{u}) : m.part.group P →* GL ι P.F :=
  (MulAut.conj (Cells.weyl σ.symm)).toMonoidHom.comp ((b.group P).subtype.comp (m.inner P))

theorem entries (x : m.part.group P) (y z : ι) :
    (m.outer P x).val (σ.symm y) (σ.symm z) = (m.inner P x).val.val y z :=
  Cells.weyl_conjugate σ.symm _ y z

theorem belongs (x : m.part.group P) : m.outer P x ∈ c.group P := by
  intro y z h
  obtain ⟨y,rfl⟩ := σ.symm.surjective y
  obtain ⟨z,rfl⟩ := σ.symm.surjective z
  rw [m.entries]
  by_contra hh
  have hne : y ≠ z := fun he ↦ lt_irrefl _ (he ▸ h)
  obtain ⟨a,t,rfl,rfl,hv⟩ := insert_aux b (gl m.spin P.F x.val) y z
    (by rw [Matrix.one_apply_ne hne]; exact hh)
  obtain ⟨a,rfl⟩ := m.spin.surjective a
  obtain ⟨t,rfl⟩ := m.spin.surjective t
  rw [m.in_fibre,m.in_fibre] at h
  apply hv
  rw [PositiveBG.ChangeBasis.entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply,x.prop
    (show m.part.tag t < m.part.tag a from h),Matrix.one_apply_ne (ne_of_apply_ne (b.row i) hne)]

def mid (P : Panel.Place.{u}) : m.part.group P →* c.group P :=
  (m.outer P).codRestrict _ m.belongs

theorem undo (x : m.part.group P) :
    Cells.weyl σ * (m.mid P x).val * (Cells.weyl σ)⁻¹ = (m.inner P x).val := by
  let w : GL ι P.F := Cells.weyl σ
  change w*(w⁻¹*(m.inner P x).val*(w⁻¹)⁻¹)*w⁻¹ = _
  group

def factor (P : Panel.Place.{u}) : m.part.group P →* overlap b c σ P :=
  (m.mid P).codRestrict _ fun g ↦ by
    change Cells.weyl σ * (m.mid P g).val * (Cells.weyl σ)⁻¹ ∈ b.group P
    rw [m.undo]; exact (m.inner P g).prop

theorem factor_inner (x : m.part.group P) :
    twistCross b c σ P (m.factor P x) = m.inner P x := Subtype.ext (m.undo x)

theorem outer_at (x : m.part.group P) (j : fibre φ i) (y : E j.val) (k : fibre φ i)
    (z : E k.val) :
    (m.outer P x).val (c.row j.val y) (c.row k.val z) =
      x.val.val (m.part.row j y) (m.part.row k z) := by
  have h := m.entries x (b.row i (m.spin (m.part.row j y))) (b.row i (m.spin (m.part.row k z)))
  rw [m.row,m.row,σ.symm_apply_apply,σ.symm_apply_apply] at h
  rw [h,← m.row j y,← m.row k z]
  change (b.project P i (b.insert P i (gl m.spin P.F x.val))).val
    (m.spin (m.part.row j y)) (m.spin (m.part.row k z)) = _
  rw [b.at_insert,PositiveBG.ChangeBasis.entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem mid_at (x : m.part.group P) (j : fibre φ i) :
    c.project P j.val (m.mid P x) = m.part.project P j x := by
  exact Units.ext (Matrix.ext fun y z ↦ m.outer_at x j y j z)

theorem mid_off (x : m.part.group P) (j : J) (hj : φ j ≠ i) :
    c.project P j (m.mid P x) = 1 := by
  apply Units.ext
  ext y z
  change (m.outer P x).val (c.row j y) (c.row j z) = (1 : Matrix _ _ _) y z
  have h := m.entries x (σ (c.row j y)) (σ (c.row j z))
  rw [σ.symm_apply_apply,σ.symm_apply_apply] at h
  rw [h]
  by_contra hh
  obtain ⟨a,_,ha,_,_⟩ := insert_aux b (gl m.spin P.F x.val) (σ (c.row j y)) (σ (c.row j z))
    (by simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq,EmbeddingLike.apply_eq_iff_eq] at hh ⊢; exact hh)
  apply hj
  have hh' := m.assigned a
  rwa [ha,σ.symm_apply_apply,c.tag_row] at hh'

end Frame
end Shuffle
end BUFM.LLC
end

end


-- YBalance
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

namespace Shuffle

open PositiveBG.ChangeBasis
variable (φ : J → I) (i : I)

variable {b c σ φ i}
namespace Frame
variable (m : Frame b c σ φ i)

open Census
def loc (v : D i) : ι := σ.symm (b.row i (m.spin v))

def residual (b : Blocks ι D) (c : Blocks ι E) (σ : Equiv.Perm ι) (x y : ι) :=
  2*direction (compatible b c σ) x y -
    (direction (ahead c) x y + direction (ahead b) (σ x) (σ y))

theorem residual_off (h : ∀ v, b.tag (σ v) = φ (c.tag v))
    {x y : ι} (he : b.tag (σ x) ≠ b.tag (σ y)) : residual (b:=b) (c:=c) (σ:=σ) x y = 0 := by
  have hc : c.tag x ≠ c.tag y := fun h' ↦ he (by rw [h,h,h'])
  unfold residual direction ahead compatible
  rcases lt_or_gt_of_ne hc with hx|hx <;> rcases lt_or_gt_of_ne he with hy|hy <;>
    simp [hx,hy,hx.le,hy.le,not_le.mpr hx,not_le.mpr hy,not_lt.mpr hx.le,not_lt.mpr hy.le] <;>
    norm_num

theorem residual_on (v z : D i) :
    residual (b:=b) (c:=c) (σ:=σ) (m.loc v) (m.loc z) = direction (ahead m.part) v z := by
  unfold residual direction ahead compatible loc
  simp only [σ.apply_symm_apply,b.tag_row,m.in_fibre,le_refl,and_true,lt_self_iff_false,if_false]
  change 2 * _ - (_ + (0 - 0 : ℤ)) = _
  simp only [Subtype.coe_lt_coe]
  ring

theorem balanced (h : ∀ v, b.tag (σ v) = φ (c.tag v)) (v : D i) :
    2 * weight (compatible b c σ) (m.loc v) -
        (weight (ahead c) (m.loc v) + weight (ahead b) (b.row i (m.spin v))) =
      weight (ahead m.part) v := by
  let x := m.loc v
  have hs : σ x = b.row i (m.spin v) := σ.apply_symm_apply _
  rw [← hs,weight_sum,weight_sum,weight_sum,
    ← Equiv.sum_comp σ (direction (ahead b) (σ x)),
    ← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  change ∑ y, residual (b:=b) (c:=c) (σ:=σ) x y = _
  rw [← Equiv.sum_comp σ.symm (residual (b:=b) (c:=c) (σ:=σ) x),
    ← Equiv.sum_comp b.e.symm (fun z ↦ residual (b:=b) (c:=c) (σ:=σ) x (σ.symm z)),
    Fintype.sum_sigma,Fintype.sum_eq_single i]
  · rw [← Equiv.sum_comp m.spin (fun v ↦ residual (b:=b) (c:=c) (σ:=σ) x
        (σ.symm (b.e.symm ⟨i,v⟩))),weight_sum]
    exact Finset.sum_congr rfl fun z _ ↦ m.residual_on v z
  intro j hj
  exact Finset.sum_eq_zero fun z _ ↦ residual_off h (by
    change b.tag (σ x) ≠ b.tag (σ (σ.symm (b.row j z)))
    rw [hs,σ.apply_symm_apply,b.tag_row,b.tag_row]; exact hj.symm)

end Frame
end Shuffle
end BUFM.LLC
end

end


-- YIntegrality
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

namespace Shuffle

open PositiveBG.ChangeBasis
variable (φ : J → I) (i : I)

variable {b c σ φ i}
namespace Frame
variable (m : Frame b c σ φ i)

open Census Isobaric.Chamber
theorem reindex_hyp {κ : Type u} [LinearOrder κ] [Fintype κ] (e : ι ≃ κ)
    {g : GL ι P.F} (hg : g ∈ P.hyp ι) :
    gl e P.F g ∈ P.hyp κ := by
  have hi (x : GL ι P.F) (hx : x ∈ P.hyp ι) : integral P (gl e P.F x) :=
    fun _ _ ↦ Panel.Place.hyp_entry hx _ _
  apply hyp_iff.mpr
  exact ⟨hi g hg,by rw [← map_inv]; exact hi _ ((P.hyp ι).inv_mem hg)⟩

theorem at_compact {g : m.part.group P} (hg : g.val ∈ P.hyp (D i)) :
    (m.inner P g).val ∈ P.hyp ι ∧ (m.mid P g).val ∈ P.hyp ι := by
  have hi (x : m.part.group P) (hx : x.val ∈ P.hyp (D i)) :
      (m.inner P x).val ∈ P.hyp ι := b.inside P i ⟨_,reindex_hyp m.spin hx⟩
  have hh (x : m.part.group P) (hx : x.val ∈ P.hyp (D i)) :
      integral P (m.mid P x).val := by
    intro u v
    obtain ⟨u,rfl⟩ := σ.symm.surjective u
    obtain ⟨v,rfl⟩ := σ.symm.surjective v
    change (m.outer P x).val (σ.symm u) (σ.symm v) ∈ P.O
    rw [m.entries]
    exact Panel.Place.hyp_entry (hi x hx) _ _
  refine ⟨hi _ hg,hyp_iff.mpr ⟨hh _ hg,?_⟩⟩
  rw [← Subgroup.coe_inv,← map_inv]
  exact hh _ ((P.hyp _).inv_mem hg)

theorem at_step {g : m.part.group P} {v : D i} (he : g.val = step P {v}) :
    (m.inner P g).val = step P {b.row i (m.spin v)} ∧
    (m.mid P g).val = step P {m.loc v} := by
  have hx : gl m.spin P.F g.val = step P {m.spin v} := by
    apply Units.ext
    ext x y
    obtain ⟨x,rfl⟩ := m.spin.surjective x
    obtain ⟨y,rfl⟩ := m.spin.surjective y
    rw [PositiveBG.ChangeBasis.entry,m.spin.symm_apply_apply,m.spin.symm_apply_apply,he]
    simp only [step,Panel.Place.torus_matrix,diagonal_apply,vector,
      Finset.mem_singleton,Equiv.apply_eq_iff_eq]
  have hi : (m.inner P g).val = step P {b.row i (m.spin v)} := by
    change (b.insert P i (gl m.spin P.F g.val)).val = _
    rw [hx,step_insert]
  refine ⟨hi,?_⟩
  apply Units.ext
  ext x y
  obtain ⟨x,rfl⟩ := σ.symm.surjective x
  obtain ⟨y,rfl⟩ := σ.symm.surjective y
  change (m.outer P g).val (σ.symm x) (σ.symm y) = _
  rw [m.entries,hi]
  simp only [loc,step,Panel.Place.torus_matrix,diagonal_apply,vector,
    Finset.mem_singleton,Equiv.apply_eq_iff_eq]

end Frame
end Shuffle
end BUFM.LLC
end

end
