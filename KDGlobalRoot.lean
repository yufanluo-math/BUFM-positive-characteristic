import KDGlobalMass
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
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
def muAct (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Action (GK K) (Mu K p 1) := subAct (A:=Sc K)
  (fun g t ht => show p^1 • Sc K g t = 0 by
    rw [← map_nsmul,show p^1 • t = 0 from ht,map_zero])

lemma mu_finite (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Finite (Mu K p 1) := Nat.finite_of_card_ne_zero ((mu_card K p).symm ▸ NeZero.ne p)

lemma root_over (q : Restricted S π) (hp : ContainsP S p) :
    ∃ W : Action G (Mu K p 1), IsLocallyConstant W ∧ Compatible π W := by
  have h : Factors π (muAct K p) := by
    intro g hg
    apply AddMonoidHom.ext
    intro t
    have ht : t.val ∈ KRam.fixed π.ker := by
      apply (KRam.fixed_iff q).mpr
      intro v hv w hw
      exact fix_unity hw (primepow_ne p 1) (pow_away hw (mt (hp v) hv) _) t.prop
    exact Subtype.ext (ht g hg)
  obtain ⟨W,hW⟩ := h.model q.quotient.surjective
  refine ⟨W,?_,fun g t => congrArg (fun f : Action (GK K) (Mu K p 1) =>
    (f g t).val) hW⟩
  haveI := mu_finite K p
  have hs : IsLocallyConstant (muAct K p) :=
    IsLocallyConstant.desc _ (fun f : AddMonoid.End (Mu K p 1) => (f : _ → _))
      (Vector.lc_pi (fun x => IsLocallyConstant.desc _ Subtype.val (smoothSc x.val)
        Subtype.val_injective)) DFunLike.coe_injective
  intro U
  apply q.quotient.isOpen_preimage.mp
  change IsOpen ((W.comp π) ⁻¹' U)
  rw [hW]
  exact hs U

lemma upper_stable (S : Set (Place K)) (ρ : E ≃* (F ≃ₐ[K] F)) :
    Stable (upper F S) (Dvr.fieldAut ρ) := by
  intro g v t hv
  have e : Reduction.below K v = Reduction.below K t := by
    apply Subtype.ext
    apply Ideal.ext
    intro x
    have he : RingOfIntegers.mapRingHom (rational (Dvr.fieldAut ρ g))
        (algebraMap (𝓞 K) (𝓞 F) x) = algebraMap (𝓞 K) (𝓞 F) x :=
      Subtype.ext ((ρ g).commutes x.val)
    exact (hv (algebraMap (𝓞 K) (𝓞 F) x)).trans (by rw [he];rfl)
  exact show Reduction.below K v ∈ S ↔ Reduction.below K t ∈ S by rw [e]
end Earth
end BUFM.PositiveBG.Signed
end
