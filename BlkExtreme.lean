import BlkLine



/-! # The extreme weight line is in each orbit closure -/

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
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

variable {i j : ι} {w : ι → ℤ}

theorem codeMono (hi : ∀ b, i ≤ b) : Monotone (code i) := by
  intro a b h
  by_cases e : b = i
  · subst b; rw [h.antisymm (hi a)]
  by_cases ha : a = i <;> simp [code,ha,e]

theorem first (h : ∀ b, i ≤ b) (w : ι → ℤ)
    (A : GL ι k) {b : GL ι (FF k)} (hb : Upper b) (l : ι) :
    (ray w (unif k) * base (FF k) A * b).val l i =
      (unif k ^ w l).val * algebraMap k (FF k) (A.val l i) * b.val i i := by
  have hs : Clear (ray w (unif k) * base (FF k) A) i :=
    fun a ha ↦ (not_le_of_gt ha (h a)).elim
  rw [hs.scale hb (h _),Units.val_mul,ray,dia_val,diagonal_mul]
  rfl

theorem firstReduce (hi : ∀ b, i ≤ b) (hw : ∀ r, r ≠ j → w j < w r)
    (hj : A.val j i ≠ 0) {b : GL ι (FF k)} (hb : Upper b)
    {Q : GL ι (PS k)} (e : gl (emb k) Q = ray w (unif k) * base (FF k) A * b) :
    Carries (gl (zeroAt k).toRingHom Q) i j := by
  intro r hr
  by_cases he : A.val r i = 0
  · apply reduceZero
    rw [e,first hi w A hb,he,map_zero,mul_zero,zero_mul]
  let c := A.val j i / A.val r i

  apply pole (a:=Q.val j i) (b:=Q.val r i) (sub_neg.mpr (hw r hr)) (div_ne_zero hj he) 0
  change (gl (emb k) Q).val j i = _ * (gl (emb k) Q).val r i
  rw [e,first hi w A hb,first hi w A hb,map_zero,add_zero,map_div₀]
  have hz : algebraMap k (FF k) (A.val r i) ≠ 0 := (map_ne_zero _).mpr he
  have h : (unif k ^ (w j - w r)).val * (unif k ^ w r).val = (unif k ^ w j).val := by
    rw [← Units.val_mul,← zpow_add,sub_add_cancel]
  rw [← h]
  field_simp
  <;> ring

theorem nearExtreme [IsAlgClosed k] (hc : hull H = H) (hs : Simple H)
    (hi : ∀ b, i ≤ b) (hw : ∀ r, r ≠ j → w j < w r)
    (h : Supported H w) (x : GL ι k) :
    ∃ Q, Near H (line k i) x Q ∧ Carries Q i j := by
  obtain ⟨g,hg,he⟩ := regularColumn hs x i j
  have hn : Near H (line k i) x (g*x) := by
    simpa using (nearSelf H (line k i) x).move hg (line k i).one_mem
  obtain ⟨P,b,hb,e,hP⟩ := hn.limit hc (codeMono hi) (h.over (unif k)) (zeroAt k)
  exact ⟨_,hP,firstReduce hi hw he hb e⟩


end BUFM.SingleBlock.Direct
end
