import CoreBatch18210
import CoreBatch18200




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
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
variable (o : OrbitData π σ W) (s : Stable S σ) (d : FiniteReciprocity.{u})
private lemma mass_balance {u c s z i j a r t : ℚ}
    (hi : 0 < i) (ha : 0 < a) (ht : 0 < t) (hs : 0 < s)
    (e : i = (u*z)*c) (f : j*t = c*(s*r)) (g : u*t = s*a) :
    z*j/i = r/a := by
  rw [div_eq_div_iff hi.ne' ha.ne',e]
  apply mul_right_cancel₀ (mul_pos ht hs).ne'
  calc
    _ = (j*t) * (s*a) * z := by ac_rfl
    _ = c*(s*r)*(u*t)*z := by rw [f,g]
    _ = _ := by ac_rfl

include q hp h s d in
theorem OrbitData.mass [Finite S] [Finite E] (F : Mass E p) (t : W = 1) :
    letI := Archimedean.arch σ
    letI := siteAction σ p
    Bounded W ∧ F.value o.zero * F.value o.second / F.value o.first =
      F.norm (Orbit.plain E (RealSites K p)) / F.norm (Orbit.plain E (InfinitePlace K)) := by
  letI := Archimedean.arch σ
  letI := siteAction σ p
  letI := s.within
  haveI : Finite (Mu K p 1) := Nat.finite_of_card_ne_zero ((mu_card K p).symm ▸ NeZero.ne p)
  haveI := class_finite S
  obtain ⟨fin₁,h₁⟩ := OrbitData.first_mass q hp h o s F
  obtain ⟨fin₂,h₂⟩ := OrbitData.second_mass q hp h o s d F
  obtain ⟨hu,he⟩ := s.unit_rate F
  haveI := hu.left
  have hc : F.value (rem p s.classes) = F.value (tor p s.classes) := by
    exact (div_eq_one_iff_eq (F.pos _ (tors_k p)).ne').mp (F.norm_finite s.classes)
  have hv : F.value (rem p s.units) = F.norm s.units * F.value o.zero := by
    rw [Mass.norm,← OrbitData.mass_zero h o s F t,div_mul_cancel₀ _ (F.pos _ (tors_k p)).ne']
  rw [hv] at h₁
  rw [hc] at h₂
  exact ⟨⟨first_bound (A:=W) (by rw [t];exact IsLocallyConstant.const 1),fin₂⟩,
    mass_balance (F.pos o.first (Tunnel.one_killed W (mu_killed K p)))
      (F.norm_pos _ (Orbit.integer_parts _ p)) (F.norm_pos _ (Orbit.integer_parts _ p))
      (F.norm_pos _ (Orbit.integer_parts _ p)) h₁ h₂ he⟩


end Earth
end BUFM.PositiveBG.Signed
end
