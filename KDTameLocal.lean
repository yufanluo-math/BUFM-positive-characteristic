import KDOpenField
import CoreBatch18101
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
variable [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]
variable {E : Type u} [Group E] [Finite E] [Finite M]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
set_option maxHeartbeats 1600000

lemma cyclotomic_lc (K : Type u) [Field K] (n : ℕ) [Finite (tors n (Scalars K))] :
    IsLocallyConstant (tor n (Sc K)) := by
  let Y := tors n (Scalars K)
  refine IsLocallyConstant.desc _ (fun f : AddMonoid.End Y => (f : Y → Y))
    (Vector.lc_pi (fun x => ?_)) DFunLike.coe_injective
  exact IsLocallyConstant.desc _ Subtype.val (smoothSc x.val) Subtype.val_injective

lemma tame_root (d : FiniteReciprocity.{u}) (π : G₀ →* E) (hc : IsLocallyConstant π)
    (hs : Function.Surjective π) (hp : p.Coprime (Nat.card E))
    (W : Action E (tors p (Scalars F₀))) (hw : W.comp π = tor p (Sc F₀))
    (A : Action E M) (hm : Killed p M) :
    Bounded (A.comp π) ∧ ratio (A.comp π) = 1 / (Nat.card M:ℚ)^degree R p := by
  haveI : CharZero F₀ := IsFractionRing.charZero R
  have hn := roots_card F₀ p
  haveI ht : Finite (tors p (Scalars F₀)) := Nat.finite_of_card_ne_zero
    (hn.symm ▸ (Fact.out : p.Prime).ne_zero)
  have ho : IsOpen (π.ker : Set G₀) := hc.isOpen_fiber 1
  obtain ⟨hf,he⟩ := split_mass π hc hs hp A W hm hn
  obtain ⟨hb,hy⟩ := local_rate π (Sc F₀) hs hc hp hw (open_kummer p ho) hn hf
    (local_two R d p) (open_two ho d p) (Dvr.digit_card.{u} p) A hm
  refine ⟨hb,(hy ht).trans ?_⟩
  let F := charge hp A W
  have hf' := F.pos (LocalRank.trivial E (digit.{u} p)) (Mirror.scalar_k (digit_card p))
  rw [he,mul_comm,div_mul_eq_div_div,div_self hf'.ne']

lemma tame (d : FiniteReciprocity.{u}) (π : G₀ →* E) (hc : IsLocallyConstant π)
    (hp : p.Coprime (Nat.card E)) (A : Action E M) (hm : Killed p M) :
    Bounded (A.comp π) ∧ ratio (A.comp π) = 1 / (Nat.card M:ℚ)^degree R p := by
  haveI : CharZero F₀ := IsFractionRing.charZero R
  have hn := roots_card F₀ p
  haveI ht : Finite (tors p (Scalars F₀)) := Nat.finite_of_card_ne_zero
    (hn.symm ▸ (Fact.out : p.Prime).ne_zero)
  obtain ⟨Q,i,j,r,k,W,hl,hs,hq,hk,hw⟩ := enlarge hn _ (cyclotomic_lc F₀ p) π hc hp
  rw [← hk]
  exact tame_root d r hl hs hq W hw (A.comp k) hm
end Complete
end BUFM.PositiveBG.Signed
end
