import KDTameLocal
import CoreBatch10239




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
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois Slice
namespace Complete
attribute [local instance] local_top
open Tunnel Dvr
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
variable {p : ℕ} [Fact p.Prime]
variable {E : Type u} [Group E] [Finite E] [Finite M]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
set_option maxHeartbeats 2000000
lemma subgroup_tame (d : FiniteReciprocity.{u}) {H : Subgroup G₀} (ho : IsOpen (H:Set G₀))
    (π : H →* E) (hc : IsLocallyConstant π) (hp : p.Coprime (Nat.card E))
    (A : Action E M) (hm : Killed p M) :
    Bounded (A.comp π) ∧ ratio (A.comp π) = 1 / (Nat.card M:ℚ)^(degree R p * H.index) := by
  obtain ⟨B,hB,hD⟩ := degree_model ho p
  obtain ⟨e,_⟩ := homeo B hB
  obtain ⟨h,t⟩ := tame d (π.comp e.toMonoidHom) (hc.comp_continuous e.continuous) hp A hm
  obtain ⟨h',t'⟩ := along (A:=A.comp π) e (hc.comp A : IsLocallyConstant (A.comp π)) h
  rw [hD] at t
  exact ⟨h',t'.trans t⟩

lemma subgroup_trivial (d : FiniteReciprocity.{u}) {H : Subgroup G₀} (ho : IsOpen (H:Set G₀))
    (hm : Killed p M) : Bounded (LocalRank.trivial H M) ∧
    ratio (LocalRank.trivial H M) = 1 / (Nat.card M:ℚ)^(degree R p * H.index) := by
  let π : H →* PUnit.{u+1} := 1
  have h : p.Coprime (Nat.card PUnit.{u+1}) := by rw [Nat.card_unique];exact Nat.coprime_one_right _
  exact subgroup_tame d ho π (IsLocallyConstant.const 1) h (LocalRank.trivial _ M) hm

lemma family (d : FiniteReciprocity.{u}) {H : Subgroup G₀} (ho : IsOpen (H:Set G₀)) :
    Family (marks H (degree R p * H.index)) p 1 := by
  refine ⟨marked _ _ _ _,?_,?_⟩
  · intro Y _ _ hY
    obtain ⟨h,e⟩ := subgroup_trivial d ho (Mirror.scalar_k hY)
    exact ⟨h,e.trans (score _ _).symm⟩
  intro J _ hJ hfin Y _ _ hY
  haveI : T2Space G₀ := inferInstanceAs
    (T2Space (AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀))
  haveI : CompactSpace G₀ := compact_galois (K:=F₀)
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen ho).isCompact
  haveI : CompactSpace J := isCompact_iff_compactSpace.mp (J.isClosed_of_isOpen hJ).isCompact
  have hx : IsOpen ((J.map H.subtype):Set G₀) := ho.isOpenMap_subtype_val _ hJ
  obtain ⟨h,r⟩ := subgroup_trivial d hx (show Killed p Y by simpa using hY)
  have hc : IsLocallyConstant (LocalRank.trivial J Y) := IsLocallyConstant.const 1
  obtain ⟨h',r'⟩ := along (nesting H J).symm hc h
  rw [Subgroup.index_map_subtype,mul_comm J.index,← mul_assoc] at r
  exact induce hJ hc h' (r'.trans r)

lemma local_euler (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] {b : ℕ} (hb : 0 < b) :
    All (marks G₀ (degree R p)) p b := by
  haveI : CompactSpace G₀ := compact_galois (K:=F₀)
  let W := marks G₀ (degree R p)
  have ht : TameAt W p := by
    intro H _ ho Q _ _ π hc _ hp T _ _ D hm
    obtain ⟨h,r⟩ := subgroup_tame d ho π hc hp D hm
    exact induce ho (hc.comp D) h r
  let s : G₀ →* PUnit.{1} := 1
  have hs : Subfields W p 1 s := by
    refine ⟨IsLocallyConstant.const 1,by rw [Nat.card_unique];exact Nat.coprime_one_right _,?_⟩
    intro H ho _
    exact ⟨marks H (degree R p * H.index),(fun y => nomatch y),family d ho⟩
  exact (hs.euler (marked _ _ _ _) ht hb).1

end Complete
end BUFM.PositiveBG.Signed
end
