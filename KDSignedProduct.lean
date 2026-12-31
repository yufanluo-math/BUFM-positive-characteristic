import KDReflect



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
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {r : G →* E} {ρ : E ≃* (F ≃ₐ[K] F)}
variable (t : Tower π r V ρ) {W : Action E (Mu F p 1)}
open Fibres NumberField.InfinitePlace
open scoped NumberField
variable [Finite E] [Finite M] [Finite N]
open Mirror

lemma reflected_product (hm : Killed p M) (hn : Nat.card N = p)
    (h : p.Coprime (Nat.card E)) (A : Action E M) (B : Action E N) (j : GK K →* E)
    (R : System K) (hb : ∀ v : InfinitePlace K, v.IsReal → ∀ n, B (j (R.t v)) n = -n) :
    (∏ v : InfinitePlace K, Nat.card (Mirror.stable A (j (R.t v)))) *
      (∏ v : InfinitePlace K, Nat.card (Mirror.stable (opposite A B) (j (R.t v)))) =
    Nat.card M ^ Nat.card (RealSites K p) * Nat.card M ^ finrank ℚ K := by
  rw [← Finset.prod_mul_distrib,real_sites_card]
  by_cases hp : p = 2
  · haveI := finite_maps (M:=N) (T:=M)
    haveI := finite_maps (M:=N) (T:=M →+ N)
    have he (v : InfinitePlace K) : j (R.t v) = 1 :=
      no_complex h hp (by rw [← map_mul,R.sq,map_one])
    simp only [he,Mirror.identity,Mirror.card hm hn,Finset.prod_const,Finset.card_univ,
      if_pos hp,← pow_two,← pow_mul,← pow_add]
    apply congrArg (Nat.card M ^ ·)
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,← card_add_two_mul_card_eq_rank]
    omega
  rw [if_neg hp,pow_zero,one_mul]
  rw [Finset.prod_congr rfl (fun v _ => split_odd hm hn hp A B j R v (hb v)),
    Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

lemma signed_polynomial (A : Action E M) (R : System K) :
    (∏ y, Nat.card ((R.marks π).plus (A.comp r) y)) =
      ∏ v : InfinitePlace K, Nat.card (Mirror.stable A (r (π (R.t v)))) := by
  apply Finset.prod_congr rfl
  intro v _
  exact Nat.card_congr (Equiv.subtypeEquivRight ((R.marks π).plus_iff (A.comp r) v))
end Earth
end BUFM.PositiveBG.Signed
end
