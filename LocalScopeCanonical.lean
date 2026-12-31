import LocalScopeCriterion
import CoreBatch10551
import BUFM.PlaceData





/-! # The unique obstruction character of the arithmetic lifting problem -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.Polar
open CompactSupport Matrix Pattern Dual Conormal
open Characters

universe u
variable {ι Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    {R S B : Type u} [CommRing B] [CommRing R] [CommRing S]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ}
variable {μ : Z →* Sˣ} (e : Conormal.Small B R S)
variable [IsNoetherianRing R] [IsNoetherianRing S] (h : ∀ z, e.pr (ν z).val = (μ z).val)
variable [IsNoetherianRing B] {κ : Z →* Bˣ}
    (h₀ : ∀ z, e.point (μ z).val = (κ z).val)
    {G : Type u} [Group G] (r : G →* Point d μ)
variable [TopologicalSpace G] {T J W : Type u} {Ω : Places G (T ⊕ J ⊕ W)} {ρ : G →* Point d κ}
open Polynomial
variable {a : T} {j : J} {v : W}
variable {s : Markers Ω} {A : Prescribed Ω d ν}
    {Y₀ : T → Point d μ} {f : J → S[X]} {w : Family e Ω d h r}
open Induction IsLocalRing Determinants PadicInt
variable {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {C : Type u} [Field C] {tr : Trace (W := Tors p b (Additive Cˣ)) Ω}
    [Finite S] [Finite R] [Finite Z] [IsLocalRing R] [IsLocalRing S] [Finite B]
    [IsTopologicalGroup G] [Fintype T] [Fintype J] [Fintype W]

local notation "Ad" => MonoidHom.comp (restricted d κ) (fiber e h₀ r)
local notation "Tw" => CompactSupport.cyclo (Additive Cˣ) ε b
local notation "Loc" => atPoint e h₀ r s f

/-- At every sufficiently deep arithmetic level, without a spanning assumption,
all compatible systems of local lifts give one and the same character of the
dual Selmer group. Its vanishing is equivalent to a lift of the framed equations. -/
theorem arithmetic_obstruction
    (eq : Equations s r (projected e h A) Y₀ f) (ha : Y₀ a = 1)
    (hA : ∀ i, IsLocallyConstant (A i)) (hm : ∀ j i, (f j).coeff i ∈ maximalIdeal S)
    (hb : Bound p (5*b) ι R) (hn : ∀ x : B, p^b • x = 0)
    (m : ∀ j, Auxiliary s r ε tr j) (i : ∀ v, Real Ω d r ν ε v)
    (hc : IsLocallyConstant (red ε b)) (gw : DualityData ε tr) :
    ∃! χ : dualGroup Ad Tw Ω tr Loc →+ CompactSupport.Circle,
      (∀ w : Family e Ω d h r, Compatible e h r s w Y₀ f A →
        ∀ y, ∀ hy : Selmer Ad Tw Ω tr Loc y,
        χ ⟨_,y,hy,rfl⟩ = CompactSupport.pairing Ad Tw Ω tr
          (initial e h h₀ r w eq.continuous rfl).error y) ∧
        (Solves e h r s a Y₀ f A ↔ χ = 0) := by
  obtain ⟨w,hw⟩ := reference_lifts e h r eq hA hm hb m i
  have hl : IsLocallyConstant (fiber e h₀ r) := eq.continuous.comp (Point.map d e.point h₀)
  have hAd : IsLocallyConstant Ad := hl.comp (restricted d κ)
  have hTw : IsLocallyConstant Tw := scale_lc hc
  have pt := (gw.specialize hl hn).1
  let D := initial e h h₀ r w eq.continuous rfl
  let χ := obstruction gw.boundary hAd hTw Loc D.cycle
  refine ⟨χ,⟨?_,?_⟩,?_⟩
  · intro u hu y hy
    let F := initial e h h₀ r u eq.continuous rfl
    have hh : χ = obstruction gw.boundary hAd hTw Loc F.cycle :=
      D.same_obstruction F gw.boundary hAd hTw rfl (hw.local_difference e h h₀ r hu eq.continuous)
    exact DFunLike.congr_fun hh ⟨_,y,hy,rfl⟩
  · exact (solves_iff_orthogonal e h h₀ r hw ha eq.continuous pt gw.boundary hTw).trans
      (obstruction_zero_iff (L := Loc) gw.boundary hAd hTw D.cycle).symm
  · intro ψ hψ
    apply AddMonoidHom.ext
    rintro ⟨_,y,hy,rfl⟩
    exact hψ.1 w hw y hy

end BUFM.Polar
#print axioms BUFM.Polar.arithmetic_obstruction

