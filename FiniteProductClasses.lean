import CoreBatch00615
import CoreBatch00604




/-! # Bounding the compact invariants by finite lists for individual factors -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}
variable {I : Type u} [DecidableEq I] {G : I → Type u} [∀ i, Group (G i)]
    {R : (∀ i, G i) →* End F V}

variable {K : ∀ i, Subgroup (G i)}

theorem FiniteClasses.product [Fintype I] (h : ∀ i, FiniteClasses (slot R i) (K i) x) :
    FiniteClasses R (rectangle K) x := by
  unfold FiniteClasses at h
  choose S hs he using h
  let q := (coinvKer R (rectangle K)).mkQ
  let T := {a : ∀ i, G i | ∀ i, a i ∈ S i}
  have go (s : Finset I) (g : ∀ i, G i) (hg : ∀ i ∉ s, g i ∈ S i) :
      ∃ a ∈ T, ∃ c : F, q (R g x) = c • q (R a x) := by
    induction s using Finset.induction_on generalizing g with
    | empty => exact ⟨g,fun i ↦ hg i (by simp),1,(one_smul _ _).symm⟩
    | @insert i s hi ih =>
      obtain ⟨b,hb,c,hc⟩ := he i (g i)
      let u := rest i g * Pi.mulSingle i b
      have hu : ∀ j ∉ s, u j ∈ S j := by
        intro j hj
        by_cases e : j = i
        · subst j; simpa [u] using hb
        simpa only [u,Pi.mul_apply,Pi.mulSingle_eq_of_ne e,mul_one,
          rest,Function.update_of_ne e] using hg j (by simp [e,hj])
      obtain ⟨a,ha,d,hd⟩ := ih u hu
      have hm := maps_differences (r:=(slot R i).comp (K i).subtype)
        (s:=(slot R i).comp (K i).subtype) (R (rest i g))
        (fun k ↦ other R (rest_self i g) k.val) hc
      have ht : R (rest i g) (slot R i b x) = R u x :=
        by rw [show R u = R (rest i g) * slot R i b from map_mul R _ _]; rfl
      rw [map_sub,map_smul,decompose_apply,ht] at hm
      have heq : q (R g x) = q (c • R u x) :=
        (Submodule.Quotient.eq _).mpr (slot_differences (R:=R) (K:=K) i hm)
      refine ⟨a,ha,c*d,?_⟩
      rw [heq,map_smul,hd,smul_smul]
  refine ⟨T,Set.Finite.pi' hs,fun g ↦ ?_⟩
  obtain ⟨a,ha,c,hc⟩ := go Finset.univ g (by simp)
  refine ⟨a,ha,c,(Submodule.Quotient.eq _).mp ?_⟩
  change q _ = q _
  rw [map_smul,hc]

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

theorem finite_fixed [Fintype I] [CharZero F] (hr : LocallyFixed R)
    (hs : Simple R) (hn : x ≠ 0) (hk : ∀ i, IsCompact (K i : Set (G i)))
    (hc : ∀ i, FiniteClasses (slot R i) (K i) x) :
    FiniteDimensional F (fixed R K) := by
  have ht : IsCompact (rectangle K : Set (∀ i, G i)) := isCompact_univ_pi hk
  exact (FiniteClasses.product hc).bound hs hn (hr.compact _ ht)
    (fun _ hy ↦ fix_rectangle hy)

end BUFM.Jacquet.Factors
end
