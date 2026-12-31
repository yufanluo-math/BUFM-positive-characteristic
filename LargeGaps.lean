import ContractRectangle
import CoreBatch00118




/-! # Vanishing of compact coinvariants across a large gap -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module Matrix Control Control.Panel
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}
open Parabolic

def Cuspidal (P : Panel.Place.{u}) (r : GL ι P.F →* End F V) : Prop :=
  ∀ C : Cut ι, Nontrivial C.I → Subsingleton (V ⧸ coinvKer r (C.d.unipotentPart P))

theorem Cuspidal.gap (hr : Cuspidal P r) (T : PositiveBG.PlaceRing.PanelTopology P)
    (d : P.Valuation) (K : Subgroup (GL ι P.F)) (ho : letI := T.top
                                                   IsOpen (K : Set (GL ι P.F)))
    (k : GL ι P.F) (x : V) (S : Set ι) (hS : ProperSet S) :
    ∃ n : ℕ, ∀ a : ι → ℤ, Gap a S n →
      r (k * diagPower P a) x ∈ coinvKer r K := by
  letI := T.top
  letI := T.ring
  obtain ⟨C,hC,g,hg⟩ := permute_unipotent P hS
  have hc : Continuous (MulAut.conj k).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  let U : OpenSubgroup (GL ι P.F) := (⟨K,ho⟩ : OpenSubgroup _).comap (MulAut.conj k).toMonoidHom hc
  obtain ⟨m,hm⟩ := T.cofinal d U
  let N := C.d.unipotentPart P
  let L := coinvKer r K
  have step (y : V) (hy : y ∈ coinvKer r N) :
      ∃ n, ∀ a : ι → ℤ, Gap a S n → r (k * diagPower P a * g) y ∈ L := by
    induction hy using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨u,w,rfl⟩ := he
      obtain ⟨n,hn⟩ := contracts d (hg u) m
      refine ⟨n,fun a ha ↦ ?_⟩
      let t := diagPower P a
      let v := k * (t * (g*u.val*g⁻¹) * t⁻¹) * k⁻¹
      let b := k * t * g
      have hv : v ∈ K := hm _ (hn a ha)
      have eq : b * u.val = v * b := by unfold v b; group
      change r b (r u.val w - w) ∈ L
      rw [map_sub,← End.mul_apply,← map_mul,eq,map_mul,End.mul_apply]
      exact Submodule.subset_span ⟨⟨v,hv⟩,r b w,rfl⟩
    | zero => exact ⟨0,fun a _ ↦ by rw [map_zero]; exact L.zero_mem⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨s,hs⟩ := hu
      obtain ⟨t,ht⟩ := hv
      refine ⟨max s t,fun a ha ↦ ?_⟩
      rw [map_add]
      exact L.add_mem (hs _ (ha.weaken (le_max_left ..))) (ht _ (ha.weaken (le_max_right ..)))
    | smul c _ _ hu =>
      obtain ⟨s,hs⟩ := hu
      refine ⟨s,fun a ha ↦ ?_⟩
      rw [map_smul]
      exact L.smul_mem c (hs _ ha)
  have h : r g⁻¹ x ∈ coinvKer r N := (Submodule.Quotient.mk_eq_zero _).mp ((hr C hC).elim _ _)
  obtain ⟨s,hs⟩ := step _ h
  refine ⟨s,fun a ha ↦ ?_⟩
  have he := hs a ha
  rwa [← End.mul_apply,← map_mul,mul_inv_cancel_right] at he

end BUFM.Jacquet.Factors
end
