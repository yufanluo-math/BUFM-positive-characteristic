import LargeGaps
import CompactEnds




/-! # A finite list of representatives for each compact projection of a cuspidal orbit -/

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

open Parabolic.Blocks
variable [Nonempty ι]

theorem Cuspidal.support (hr : Cuspidal P r) (T : PositiveBG.PlaceRing.PanelTopology P)
    (d : P.Valuation) (K : Subgroup (GL ι P.F))
    (ho : letI := T.top
          IsOpen (K : Set (GL ι P.F)))
    (k : GL ι P.F) (x : V) :
    ∃ S : Set (ι → ℤ), S.Finite ∧ ∀ a : ι → ℤ,
      Torus.image r K (r (k * diagPower P a) x) = 0 ∨
        ∃ b ∈ S, ∃ c : ℤ, ∀ i, a i = b i + c := by
  choose n hn using fun S : {S : Set ι // ProperSet S} ↦ hr.gap T d K ho k x S.val S.prop
  let m := Finset.univ.sup n
  obtain ⟨S,hS,hs⟩ := boxes (ι:=ι) m
  refine ⟨S,hS,fun a ↦ ?_⟩
  by_cases h : ∃ A : Set ι, ProperSet A ∧ Gap a A m
  · obtain ⟨A,hA,he⟩ := h
    left
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hn ⟨A,hA⟩ a
      (he.weaken (Finset.le_sup (f:=n) (Finset.mem_univ _))))
  exact .inr (hs a (fun A hA he ↦ h ⟨A,hA,he⟩))

theorem Cuspidal.finite (hr : Cuspidal P r) (T : PositiveBG.PlaceRing.PanelTopology P)
    (d : P.Valuation) (K : Subgroup (GL ι P.F))
    (ho : letI := T.top
          IsOpen (K : Set (GL ι P.F)))
    (hs : letI := T.top
          letI := T.ring
          LocallyFixed r)
    (hz : ∀ z, ∃ c : F, ∀ y, r (scalarElement ι P.F z) y = c • y)
    (x : V) : FiniteClasses r K x := by
  letI := T.top
  letI := T.ring
  apply finite_classes_of_decomposition (t:=diagPower (ι:=ι) P)
    (P.hyp ι : Set (GL ι P.F)) (T.compact_gl _) hs ho
  · intro g
    obtain ⟨k,l,a,he⟩ := cartan d g
    exact ⟨k.val,k.prop,l.val,l.prop,a,he⟩
  intro k l
  obtain ⟨S,hS,hg⟩ := hr.support T d K ho k (r l x)
  let f (a : ι → ℤ) := k * diagPower P a * l
  refine ⟨insert 1 (f '' S),(hS.image f).insert _,fun a ↦ ?_⟩
  rcases hg a with h|⟨b,hb,c,hc⟩
  · exact ⟨1,Set.mem_insert _ _,0,by rw [h,zero_smul]⟩
  obtain ⟨z,he⟩ := hz (P.uniformizer^c)
  refine ⟨f b,Set.mem_insert_of_mem _ ⟨_,hb,rfl⟩,z,?_⟩
  unfold f
  rw [diagPower_shift hc,← mul_assoc,map_mul r (k * diagPower P b) _,
    End.mul_apply,he,map_smul,map_smul,map_mul r (k * diagPower P b) l,End.mul_apply]

end BUFM.Jacquet.Factors
end
