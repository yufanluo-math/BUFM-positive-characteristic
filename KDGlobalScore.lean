import KDSignedProduct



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
variable [Finite E] [Finite M] [IsGalois K F]
open Mirror

include t in
lemma Tower.polarity [Finite (Mu F p 1)] (hm : Killed p M)
    (h : p.Coprime (Nat.card E)) (A : Action E M)
    (R : System K) (e : Rooted π r V W) :
    letI := Archimedean.arch (Dvr.fieldAut ρ)
    letI := siteAction (Dvr.fieldAut ρ) p
    (charge h A W).norm (Orbit.plain E (RealSites F p)) /
      (charge h A W).norm (Orbit.plain E (InfinitePlace F)) =
      (R.marks π).score (A.comp r) := by
  letI := Archimedean.arch (Dvr.fieldAut ρ)
  letI := siteAction (Dvr.fieldAut ρ) p
  let N := ↥(Mu F p 1)
  haveI := finite_maps (M:=N) (T:=M)
  haveI := finite_maps (M:=N) (T:=M →+ N)
  have ha := (charge h A W).norm_pos (Orbit.plain E (InfinitePlace F))
    (Orbit.integer_parts _ p)
  rw [Marks.score,div_eq_div_iff ha.ne' (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _).ne',
    signed_polynomial,Mirror.reverse h A W (mu_card F p),Mirror.reverse h A W (mu_card F p),
    t.real_count h,Mirror.card hm (mu_card F p),t.arch_count _ R]
  have he := reflected_product hm (mu_card F p) h A W (r.comp π) R
    (fun v hv => e.invert (R.real hv))
  symm
  rw [← Nat.cast_mul,← Nat.cast_pow,← Nat.cast_mul]
  exact congrArg Nat.cast he

include t in
lemma Tower.correct (q : Restricted S π) (hp : ContainsP S p) (hs : S.Finite)
    (d : FiniteReciprocity.{u}) (hc : IsLocallyConstant r) (hr : Function.Surjective r)
    (hm : p.Coprime (Nat.card E)) (B : Action E (Mu K p 1))
    (hB : Compatible π (B.comp r)) (A : Action E M) (hk : Killed p M) (R : System K) :
    (R.marks π).Correct (A.comp r) := by
  obtain ⟨W,hW⟩ := t.rooted B hB
  haveI := mu_finite F p
  obtain ⟨b,j⟩ := t.tame q hp hs d hc hr hm hW A hk
  exact ⟨b,j.trans (t.polarity hk hm A R hW)⟩

lemma generic (q : Restricted S π) (hp : ContainsP S p) (hs : S.Finite)
    (d : FiniteReciprocity.{u}) (R : System K) : Generic (R.marks π) p := by
  intro E _ _ r hc _ hm M _ _ A hk
  obtain ⟨B,hB,he⟩ := root_over q hp
  haveI := mu_finite K p
  obtain ⟨Q,i,j,r',k,W,hl,hr,hq,ha,hw⟩ := enlarge (mu_card K p) B hB r hc hm
  obtain ⟨F,f,n,a,gal,V,ρ,t⟩ := tower q hl hr
  rw [← ha]
  exact t.correct q hp hs d hl hr hq W (by rw [hw];exact he) (A.comp k) hk R


end Earth
end BUFM.PositiveBG.Signed
end
