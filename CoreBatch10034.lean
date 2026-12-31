import CoreBatch10026
import CoreBatch10024
import CoreBatch00756


-- Positive.AComparisonOnThePermutationSetsOfTheIndividualCovers
section



/-! # The local parameter and the separate finite comparisons -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

def AtPermutationFibres (w : RootIdeal K) (t : K) (sectionMap : GK K →* H) (loop : H) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (f : AlgebraicClosure K →+* L) (B : Type u) (_ : Group B) (_ : TopologicalSpace B)
    (_ : CompactSpace B) (X : RootFibres B (localConstants f) (localParameter L) w t),
    ∀ U, SingleCover.permutations X.special (sectionMap.comp (inertia w).subtype) X.generic loop U

theorem AtPermutationFibres.disc [CharZero K] (h : AtPermutationFibres w t sectionMap loop)
    (hw : w.IsPrime) (ht : t ≠ 0) : AtThePuncturedDisc w t sectionMap loop := by
  obtain ⟨L,hL,hc,hac,f,B,hB,top,hcomp,X,hX⟩ := h
  haveI : CharZero (PowerSeries L) := (PowerSeries.constantCoeff L).charZero
  haveI : CharZero (punctured L) := IsFractionRing.charZero _
  have hn : localParameter L ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries L) (punctured L))).mpr
      PowerSeries.X_irreducible.ne_zero
  exact ⟨L,hL,hc,hac,f,X.glue hw hn ht (z:=PowerSeries.X (R:=L))
    PowerSeries.X_irreducible rfl (fun U ↦ SingleCover.realizes (hX U))⟩
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.FromTheFiniteRootTestsToTheFullActionOnBothFibres
section




/-! # Reconstructing all the geometric and arithmetic actions from root tests -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000



omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem at_fibres_of_levels [NumberField K] (hw : Above w v) (ht : Small v 1 t)
    (h : ∀ U, DeckTest w t sectionMap loop U) : AtPermutationFibres w t sectionMap loop := by
  let L := AlgebraicClosure K
  let F := punctured L
  let f := RingHom.id L
  let j₀ := localConstants f
  let a := localParameter L
  haveI : CharZero (PowerSeries L) := (PowerSeries.constantCoeff L).charZero
  haveI : CharZero (punctured L) := IsFractionRing.charZero _
  have ha : a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries L) (punctured L))).mpr
      PowerSeries.X_irreducible.ne_zero
  have hz := PowerSeries.X_irreducible (R:=L)
  obtain ⟨s,hs⟩ := by_radicals ha j₀ hw ht hz rfl
  haveI := compact j₀ ha w
  refine ⟨L,inferInstance,inferInstance,inferInstance,f,GroupAt j₀ ha w,inferInstance,
    inferInstance,inferInstance,actualFibres j₀ ha ht.1 hz rfl s hs,?_⟩
  exact fun U ↦ (h U).extend hs (fun i ↦ kummer_surjective j₀ hz rfl i)

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheActualFiniteGroupsAndTheCommonNormalCoverTest
section



/-! # Testing the finite images of the representation at positive precisions -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair
open Matrix PadicInt
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
namespace Monodromy
variable {G W : Type u} [Group G] [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]
    (r : G →* Matrix W W ℤ_[p])

instance finite (n : ℕ) : Finite (finiteImage r n) := by
  let f := QuotientGroup.lift (reduced r n).ker (reduced r n) le_rfl
  refine Finite.of_injective f ((MonoidHom.ker_eq_bot_iff f).mp ?_)
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact (QuotientGroup.eq_one_iff g).mpr hx

open Reduction Primes Specialization Specialization.RadicalCover.Generic
variable [TopologicalSpace G] [CompactSpace G]
    {K : Type u} [Field K] {w : RootIdeal K} {t : K}

theorem finite_tests (hc : ∀ i j, Continuous (fun g ↦ r g i j))
    (s : GK K →* G) (a : G)
    (h : ∀ n : ℕ, 0 < n →
      FiniteTest w t (((project r n).comp s).comp (inertia w).subtype) (project r n a))
    (U : OpenNormalSubgroup (image r)) :
    DeckTest w t ((integral r).comp s) (integral r a) U := by
  obtain ⟨n,hn⟩ := cofinal r hc U
  have hn' := (antitone r (Nat.le_succ n)).trans hn
  exact (h (n+1) (Nat.succ_pos _)).map
    (QuotientGroup.map _ U.toSubgroup (integral r) hn')

end Monodromy
end BUFM.PositiveBG.CharacterPair

end
end
