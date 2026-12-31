import CoreBatch10905
import CoreBatch10466
import RedIKDual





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
open BUFM PositiveBG PlaceRing Module Reduction Matrix Primes
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual
open SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Infinity
open MeasureTheory
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 570000
/-- Inverse-transpose realizes the smooth dual for every irreducible local
representation needed by the transfer and finite multiplicity theorems. -/
theorem place_duality : GelfandKazhdan.{u} := by
  intro N _ _ b ι _ _ _ V h
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := (placeTopology b).sep
  letI : HasContinuousInv₀ (panel b).F :=
    inferInstanceAs (HasContinuousInv₀ (FractionRing (O b)))
  letI := (placeTopology b).nonarch_gl ι
  letI : Nontrivial V.space := h.nonzero
  letI : IsAlgClosed (ULift.{u} ℂ) := LocalWD.copyClosed
  letI : Uncountable (ULift.{u} ℂ) := CountableSchur.complex_uncountable
  letI : CharZero (ULift.{u} ℂ) := LocalWD.copyChar
  let L : CompactLevel (GL ι (panel b).F) :=
    ⟨(panel b).hyp ι,(placeTopology b).compact_gl ι,((placeTopology b).open_gl ι).isOpen_range⟩
  letI : LocallyCompactSpace (GL ι (panel b).F) :=
    L.compact.locallyCompactSpace_of_mem_nhds_of_group (L.opened.mem_nhds L.sub.one_mem)
  letI := borel (GL ι (panel b).F)
  letI : BorelSpace (GL ι (panel b).F) := ⟨rfl⟩
  have hs : smooth V.r := by
    intro x
    obtain ⟨K,hK⟩ := h.smooth x
    filter_upwards [K.isOpen.mem_nhds K.one_mem] with g hg using hK g hg
  have ha : admissible V.r :=
    fun K ↦ BUFM.LLC.local_admissible (r:=V.r) (U:=K.sub) (placeTopology b) (panelVal b) h K.opened
  obtain ⟨e,he⟩ := generic_gk (Measure.haar (G:=GL ι (panel b).F)) LocalWD.std
    transpose_ranked L hs ha h.simple
  refine ⟨1,e,fun g x ↦ ?_⟩
  rw [inv_one, one_mul, mul_one]
  exact he g x
#print axioms place_duality

end BUFM.Jacquet.Transpose
end
