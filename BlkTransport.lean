import BlkExtreme



/-! # Conjugacy of the extreme coordinate lines -/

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

variable {i j : ι} {w : ι → ℤ} [IsAlgClosed k]

theorem extremeClosure (hc : hull H = H) (hs : Simple H)
    (hi : ∀ b, i ≤ b) (hw : ∀ r, r ≠ j → w j < w r)
    (h : Supported H w) (x : GL ι k) (he : Carries B i j) :
    Near H (line k i) x B := by
  obtain ⟨Q,hQ,hj⟩ := nearExtreme hc hs hi hw h x
  simpa using hQ.move H.one_mem (hj.same he)

theorem extremes (hc : hull H = H) (hs : Simple H) (h : Supported H w)
    (hi : ∀ r, r ≠ i → w i < w r) (hj : ∀ r, r ≠ j → w r < w j) :
    ∃ a ∈ H, Carries a i j := by
  haveI : Nonempty ι := ⟨i⟩
  obtain ⟨s,_,hs'⟩ := Finset.univ.exists_min_image (fun i : ι ↦ i) Finset.univ_nonempty
  have hm (r : ι) : s ≤ r := hs' r (Finset.mem_univ _)
  have hj' (r : ι) (e : r ≠ j) : - w j < - w r := neg_lt_neg (hj r e)
  obtain ⟨X,_,hX⟩ := nearExtreme hc hs hm hi h 1
  obtain ⟨Y,_,hY⟩ := nearExtreme hc hs hm hj' h.neg 1
  obtain ⟨a,ha,b,hb,eq⟩ := meet hc (par_closed k (code s))
    (extremeClosure hc hs hm hj' h.neg X hY) (extremeClosure hc hs hm hi h Y hX)
  have h₀ : Carries b s s := (inLine s).mp hb
  have ht := (hY.mul h₀).mul hX.inv
  rw [← eq,mul_inv_cancel_right] at ht
  exact ⟨a,ha,ht⟩


end BUFM.SingleBlock.Direct
end
