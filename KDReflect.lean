import CoreBatch19198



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
lemma Rooted.invert (e : Rooted π r V W) {φ : K →+* ℂ} {g : GK K}
    (hg : RealLift φ g) (z : Mu F p 1) : W (r (π g)) z = -z := by
  obtain ⟨i,_,hi⟩ := hg.lift
  apply eq_neg_iff_add_eq_zero.mpr
  apply Subtype.ext
  apply sc_injective
  change valSc ((W (r (π g)) z).val + z.val) = 1
  rw [valSc_add,e g z]
  let a := V.e.symm (valSc z.val)
  have ha : V.e a = valSc z.val := V.e.apply_symm_apply _
  have hz : (valSc z.val)^p = 1 := by rw [← val_n,mu_zero];rfl
  have hu : i a ^ p = 1 := by rw [← map_pow,show a^p = 1 by
    unfold a; rw [← map_pow,hz,map_one],map_one]
  have h : actOn g a * a = 1 := i.injective (by
    rw [map_mul,map_one]
    exact
      (congrArg (· * i a) (hi a)).trans (RealLift.circle (NeZero.ne p) _ hu))
  rw [← ha,shifted_eq,← map_mul,h,map_one]

open Mirror
variable [Finite M] [Finite N]

lemma split_odd (hm : Killed p M) (hn : Nat.card N = p) (hp : p ≠ 2)
    (A : Action E M) (B : Action E N) (j : GK K →* E)
    (R : System K) (v : InfinitePlace K)
    (hb : v.IsReal → ∀ n, B (j (R.t v)) n = -n) :
    Nat.card (Mirror.stable A (j (R.t v))) *
      Nat.card (Mirror.stable (opposite A B) (j (R.t v))) = Nat.card M ^ v.mult := by
  by_cases hv : v.IsReal
  · have he : j (R.t v) * j (R.t v) = 1 := by rw [← map_mul,R.sq,map_one]
    rw [reflected hm hn A B he (hb hv),split_card hm hp A he,InfinitePlace.mult,if_pos hv,pow_one]
  haveI := finite_maps (M:=N) (T:=M)
  haveI := finite_maps (M:=N) (T:=M →+ N)
  rw [R.complex (not_isReal_iff_isComplex.mp hv),map_one,Mirror.identity,Mirror.identity,
    Mirror.card hm hn,InfinitePlace.mult,if_neg hv,pow_two]
end Earth
end BUFM.PositiveBG.Signed
end
