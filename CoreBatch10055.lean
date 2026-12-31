import RedIHCStages
import CoreBatch10052


-- RedIHCDescent
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.HarishChandra

open Module
open scoped Classical
universe u v w
variable {C : Type u} [Field C] {V : Type v} [AddCommGroup V] [Module C V]
    {I : Type w} {H : I → End C V} {x : V}


variable {J L : Type*} {A : J → End C V} {U : L → End C V} {F : Submodule C V}

def diagonal (H : I → End C V) (F : Submodule C V) (k : ℕ) : Submodule C V :=
  Submodule.span C {y | ∃ (w : List I) (x : V), w.length = k ∧ x ∈ F ∧ word H w x = y}

lemma diagonal.succ (i : I) (k : ℕ) (y : V) (hy : y ∈ diagonal H F k) :
    H i y ∈ diagonal H F (k+1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,x,rfl,hx,rfl⟩ := hy
    exact Submodule.subset_span ⟨i::w,x,rfl,hx,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul a y _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

structure Triangular (A : J → End C V) (U : L → End C V)
    (H : I → End C V) (F : Submodule C V) : Prop where
  commute : ∀ i j, Commute (H i) (H j)
  increase : ∀ i k, ∀ y ∈ drop A U F k, H i y ∈ drop A U F (k+1)
  split : ∀ j : J, (∀ k, ∀ y ∈ stage A F k, A j y ∈ drop A U F (k+1)) ∨
    ∃ i, A j = H i

lemma Triangular.decompose (h : Triangular A U H F) (k : ℕ) :
    stage A F k ≤ drop A U F k ⊔ diagonal H F k := by
  induction k with
  | zero =>
    intro x hx
    exact (le_sup_right : diagonal H F 0 ≤ drop A U F 0 ⊔ _) (Submodule.subset_span ⟨[],x,rfl,hx,rfl⟩)
  | succ k ih =>
    apply step.le ((drop.base A U F k).trans le_sup_left)
    intro j y hy
    rcases h.split j with hj | ⟨i,hi⟩
    · exact (le_sup_left : drop A U F (k+1) ≤ _ ⊔ diagonal H F (k+1)) (hj k _ hy)
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (ih hy)
    rw [hi,map_add]
    exact Submodule.mem_sup.mpr ⟨_,h.increase i _ _ hu,_,diagonal.succ _ _ _ hv,rfl⟩

variable [Fintype I] [CharZero C]

theorem Triangular.bound (h : Triangular A U H F)
    (hp : ∀ x ∈ F, ∀ k : ℕ, (∑ i, (H i ^ (k+1)) x) ∈ drop A U F (k+1))
    {k : ℕ} (hk : Fintype.card I * Fintype.card I < k) :
    stage A F k ≤ drop A U F k := by
  refine (h.decompose k).trans (sup_le le_rfl (Submodule.span_le.mpr ?_))
  rintro _ ⟨w,x,rfl,hx,rfl⟩
  exact words_drop h.commute h.increase (hp x hx) _ hk

theorem Triangular.reduce (h : Triangular A U H F)
    (hp : ∀ x ∈ F, ∀ k : ℕ, (∑ i, (H i ^ (k+1)) x) ∈ drop A U F (k+1))
    (j : J) (x : V) (hx : x ∈ stage A F (Fintype.card I * Fintype.card I)) :
    A j x ∈ step U (stage A F (Fintype.card I * Fintype.card I)) :=
  h.bound hp (Nat.lt_succ_self _) (stage.image A _ j hx)


end BUFM.Jacquet.Whittaker.HarishChandra
end

end


-- RedIHCPrincipal
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.HarishChandra

open Module
open scoped Classical
universe u v w
variable {C : Type u} [Field C] {V : Type v} [AddCommGroup V] [Module C V]
    {I : Type w} {H : I → End C V} {x : V}


open Matrix
variable {J L : Type*} {A : J → End C V} {U : L → End C V} {F : Submodule C V}
variable [Fintype I] [DecidableEq I] {M : Matrix I I (End C V)}

structure Principal (A : J → End C V) (U : L → End C V)
    (H : I → End C V) (F : Submodule C V) (M : Matrix I I (End C V)) : Prop where
  entry : ∀ i j k, ∀ x ∈ stage A F k, M i j x ∈ stage A F (k+1)
  diag : ∀ i k, ∀ x ∈ stage A F k, M i i x - H i x ∈ drop A U F (k+1)
  off : ∀ i j, i ≠ j → ∀ k, ∀ x ∈ stage A F k, M i j x ∈ drop A U F (k+1)
  scalar : ∀ k, ∃ c : C, ∀ x, (M ^ k).trace x = c • x

lemma Principal.powers (h : Principal A U H F M) (hx : x ∈ F) (k : ℕ) (i j : I) :
    (M ^ k) i j x ∈ stage A F k := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split
    · exact hx
    exact F.zero_mem
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply,LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun l _ => h.entry i l k _ (ih l)

lemma Principal.leading (h : Principal A U H F M) (ht : Triangular A U H F)
    (hx : x ∈ F) (k : ℕ) (i : I) :
    (M ^ k) i i x - (H i ^ k) x ∈ drop A U F k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply,LinearMap.sum_apply,pow_succ',End.mul_apply,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_sub_assoc]
    apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro j hj
      exact h.off i j (Finset.mem_erase.mp hj).1.symm k _ (h.powers hx _ _ _)
    have he := ht.increase i k _ ih
    rw [map_sub] at he
    have hm := (drop A U F (k+1)).add_mem (h.diag i k _ (h.powers hx k i i)) he
    rw [sub_add_sub_cancel] at hm
    exact hm

lemma Principal.powerSum (h : Principal A U H F M) (ht : Triangular A U H F)
    (x : V) (hx : x ∈ F) (k : ℕ) : ∑ i, (H i ^ (k+1)) x ∈ drop A U F (k+1) := by
  obtain ⟨c,hc⟩ := h.scalar (k+1)
  have hm : ∑ i, ((M ^ (k+1)) i i x - (H i ^ (k+1)) x) ∈ drop A U F (k+1) :=
    Submodule.sum_mem _ (fun i _ => h.leading ht hx _ i)
  rw [Finset.sum_sub_distrib,← LinearMap.sum_apply] at hm
  change (M ^ (k+1)).trace x - _ ∈ _ at hm
  rw [hc] at hm
  have he := (drop A U F (k+1)).sub_mem
    (drop.base A U F k (stage.base A F k (F.smul_mem c hx))) hm
  rwa [sub_sub_cancel] at he

theorem Principal.reduce [CharZero C] (h : Principal A U H F M)
    (ht : Triangular A U H F) (j : J) (x : V)
    (hx : x ∈ stage A F (Fintype.card I * Fintype.card I)) :
    A j x ∈ step U (stage A F (Fintype.card I * Fintype.card I)) :=
  ht.reduce (h.powerSum ht) j x hx


end BUFM.Jacquet.Whittaker.HarishChandra
end

end


-- RedIHCLift
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.HarishChandra

open Module
open scoped Classical
universe u v w
variable {C : Type u} [Field C] {V : Type v} [AddCommGroup V] [Module C V]
    {I : Type w} {H : I → End C V} {x : V}


variable [Fintype I]

def assemble (H : I → End C V) (F : Submodule C V) : (F × (I → F)) →ₗ[C] V where
  toFun y := y.1.val + ∑ i, H i (y.2 i).val
  map_add' := by
    intro y z
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add,
      Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' := by
    intro c v
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,SetLike.val_smul,map_smul,
      Finset.smul_sum,smul_add,RingHom.id_apply]

lemma step_range (H : I → End C V) (F : Submodule C V) :
    step H F ≤ LinearMap.range (assemble H F) := by
  apply step.le
  · intro x hx
    exact ⟨(⟨x,hx⟩,0),by simp [assemble]⟩
  intro i x hx
  refine ⟨(0,fun j => if i = j then ⟨x,hx⟩ else 0),?_⟩
  change (0 : V) + (∑ j, H j (if i = j then (⟨x,hx⟩ : F) else 0).val) = _
  rw [zero_add,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  simp

lemma step_linear {F : Submodule C V} {T : End C V} (h : ∀ x ∈ F, T x ∈ step H F) :
    ∃ A : End C F, ∃ B : I → End C F, ∀ x : F,
      T x.val = (A x).val + ∑ i, H i (B i x).val := by
  let P := assemble H F
  obtain ⟨R,hR⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  let L := (T.comp F.subtype).codRestrict (LinearMap.range P)
    (fun y => step_range H F (h y.val y.prop))
  let Q := R.comp L
  refine ⟨(LinearMap.fst _ _ _).comp Q,fun i => ((LinearMap.proj i).comp
    (LinearMap.snd C F (I → F))).comp Q,fun x => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hR.symm (L x))


end BUFM.Jacquet.Whittaker.HarishChandra
end

end
