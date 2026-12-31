import KDGlobalScore
import CoreBatch18135




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open Primes.Catalogue Sites

theorem globalLaw (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] :
    GlobalLaw.{u} p := by
  constructor
  intro K _ _ G _ _ _ _ S π hs hp q R
  exact ⟨Pulses.marked (pulses d) hs hp q R,generic q hp hs d R⟩

theorem euler (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] : Sites.ArchEuler K p :=
  (globalLaw d p).euler

theorem three (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] : RealLocalization K p :=
  (globalLaw d p).three




end Earth
end BUFM.PositiveBG.Signed
end
