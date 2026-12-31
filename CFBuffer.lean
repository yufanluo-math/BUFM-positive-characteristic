import CoreBatch10566
import DPeriodValue



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.DivisionTower
variable {k : Type v} {E : Type w} {D S : Type u} [Field k] [Field E] [Algebra k E]
    [Field D] [AddCommGroup S] [Module k S] {e : E →+* D} {H : Subring D} {t : D}

theorem residue_unique (he : ∀ a, e a ∈ H) (ht : t ∈ H) (hn : ¬Clean H t)
    {a b : E} {u : D} (hu : u∈H) (h : e a - e b = t*u) : a = b := by
  by_contra h'
  have hc := Clean.of_field e he (sub_ne_zero.mpr h')
  rw [map_sub,h] at hc
  exact hn (hc.left ht hu)

theorem finite_remainder (he : ∀ a, e a ∈ H) (ht : t ∈ H) (hn : ¬Clean H t)
    [FiniteDimensional k S] (z : S →+ D)
    (hsc : ∀ (c : k) x, z (c • x) = e (algebraMap k E c) * z x)
    (hs : ∀ a, ∃ (x : S) (u : D), u∈H ∧ z x - e a = t*u) : FiniteDimensional k E := by
  let b := Basis.ofVectorSpace k E
  choose y u hu h using fun i ↦ hs (b i)
  let f := b.constr k y
  have hv (a : E) : ∃ u, u∈H ∧ z (f a) - e a = t*u := by
    induction b.mem_span a using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨u i,hu i,by rw [show f (b i) = y i from b.constr_basis _ _ _,h]⟩
    | zero => exact ⟨0,H.zero_mem,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨r,hr,h'⟩ := ha
      obtain ⟨s,hs,h''⟩ := hb
      refine ⟨r+s,H.add_mem hr hs,?_⟩
      rw [map_add,map_add,map_add,mul_add,←h',←h'']
      ring
    | smul c a _ ha =>
      obtain ⟨r,hr,h'⟩ := ha
      refine ⟨e (algebraMap k E c)*r,H.mul_mem (he _) hr,?_⟩
      rw [map_smul,hsc,Algebra.smul_def,map_mul,←mul_sub,h',mul_left_comm]
  apply Module.Finite.of_injective f
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro a ha
  obtain ⟨r,hr,h'⟩ := hv a
  rw [LinearMap.mem_ker] at ha
  rw [ha,map_zero] at h'
  exact Eq.symm (residue_unique he ht hn (a:=0) hr (by rw [map_zero];exact h'))

#print axioms finite_remainder
end BUFM.Periods.FilteredDescent
end
