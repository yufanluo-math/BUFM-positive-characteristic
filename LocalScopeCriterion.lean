import CoreBatch10551




/-! # The obstruction criterion in both directions for arbitrary compatible local lifts -/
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
theorem Compatible.local_difference (hw : Compatible e h r s w Y₀ f A)
    {t : Family e Ω d h r} (ht : Compatible e h r s t Y₀ f A) (hc : IsLocallyConstant r) :
    ∀ v, ∃ x : Space P B, ∃ z ∈ atPoint e h₀ r s f v,
      ∀ g, t.atPlace v g = infinitesimal e d ν x *
        (infinitesimal e d ν (z g) * w.atPlace v g) * (infinitesimal e d ν x)⁻¹ := by
  let ρ := fiber e h₀ r
  let u := initial e h h₀ r w hc rfl
  have zero : infinitesimal e d ν (0 : Space P B) = 1 := (sequence e d h).zero
  have dif (v : T ⊕ J ⊕ W) : ∃ z : Ω.D v → Space P B,
      Z₁ (((restricted d κ).comp ρ).comp (Ω.i v)) z ∧
        ∀ g, t.atPlace v g = infinitesimal e d ν (z g) * w.atPlace v g :=
    u.difference_at v (t.lc v) (t.lift v)
  rintro (i|j|v)
  · obtain ⟨U,hU,_,hu⟩ := hw.fixed i
    obtain ⟨Y,hy,_,hy'⟩ := ht.fixed i
    let X := (sequence e d h).log (Y * U⁻¹)
    have hx : infinitesimal e d ν X * U = Y :=
      (sequence e d h).diff (hy.trans hU.symm)
    refine ⟨X,0,(atPoint e h₀ r s f (old i)).zero_mem,?_⟩
    intro g
    change t.atPlace (old i) g = infinitesimal e d ν X *
      (infinitesimal e d ν 0 * w.atPlace (old i) g) * (infinitesimal e d ν X)⁻¹
    rw [hy',zero,one_mul,hu,← hx,_root_.mul_inv_rev]
    simp only [mul_assoc]
  · obtain ⟨z,hz,hd⟩ := dif (aux j)
    obtain ⟨g,hg,hm⟩ := hw.marked j
    obtain ⟨b,hb,hq⟩ := ht.marked j
    rw [hd,hd] at hq
    obtain ⟨k,hk,hk'⟩ := hm.differentiate e (V := z (s.φ j)) (W := z (s.τ j)) hq
      (hb.trans hg.symm)
    rw [at_aux e h h₀ r w j,at_aux e h h₀ r w j,at_poly e hg] at hk'
    refine ⟨0,z,?_,fun x ↦ ?_⟩
    · change z ∈ directions (((restricted d κ).comp ρ).comp (Ω.i (aux j))) (s.φ j) (s.τ j)
        (ρ (Ω.i (aux j) (s.φ j))).mat.val (ρ (Ω.i (aux j) (s.τ j))).mat.val
        ((f j).map e.point)
      exact (direction_iff _).mpr ⟨hz,k,hk,hk'⟩
    · rw [zero,one_mul,inv_one,mul_one]
      exact hd x
  · obtain ⟨z,hz,hd⟩ := dif (infinity v)
    refine ⟨0,z,hz,fun x ↦ ?_⟩
    rw [zero,one_mul,inv_one,mul_one]
    exact hd x

theorem Solves.realized (hw : Compatible e h r s w Y₀ f A)
    (hs : Solves e h r s a Y₀ f A) :
    Realized e h r w (atPoint e h₀ r s f) := by
  obtain ⟨t,Y,b,he,_,ht,hy,hb⟩ := hs
  let w' : Family e Ω d h r :=
    ⟨fun v ↦ t.comp (Ω.i v),fun v g ↦ ht _,fun v ↦ he.continuous.comp_continuous (Ω.cont v)⟩
  have hw' : Compatible e h r s w' Y₀ f A :=
    ⟨fun i ↦ ⟨Y i,hy i,he.tag i,he.at_old i⟩,fun j ↦ ⟨b j,hb j,he.at_aux j⟩⟩
  have hc : IsLocallyConstant r := by
    have eq : (r : G → Point d μ) = (Point.map d e.pr h) ∘ t := funext fun g ↦ (ht g).symm
    rw [eq]
    exact he.continuous.comp _
  exact ⟨t,he.continuous,ht,hw.local_difference e h h₀ r hw' hc⟩

variable [IsTopologicalGroup G] [Fintype T] [Fintype J] [Fintype W]
    {D : Type u} [AddCommGroup D] {δ : Action G D} {tr : Trace (W := D) Ω}

theorem solves_iff_orthogonal (hw : Compatible e h r s w Y₀ f A) (ha : Y₀ a = 1)
    (hc : IsLocallyConstant r)
    (pt : Perfect ((restricted d κ).comp (fiber e h₀ r)) δ Ω tr)
    (ht : KillsBounds δ Ω tr) (hd : IsLocallyConstant δ) :
    Solves e h r s a Y₀ f A ↔
      ∀ y, Selmer ((restricted d κ).comp (fiber e h₀ r)) δ Ω tr (atPoint e h₀ r s f) y →
        CompactSupport.pairing ((restricted d κ).comp (fiber e h₀ r)) δ Ω tr
          (initial e h h₀ r w hc rfl).error y = 0 := by
  have hA : IsLocallyConstant ((restricted d κ).comp (fiber e h₀ r)) :=
    hc.comp (fun x ↦ restricted d κ (Point.map d e.point h₀ x))
  have hw₀ : Solves e h r s a Y₀ f A ↔ Realized e h r w (atPoint e h₀ r s f) :=
    ⟨Solves.realized e h h₀ r hw,realize e h h₀ r hw ha⟩
  exact hw₀.trans (lift_by_duality (initial e h h₀ r w hc rfl) pt ht
    (allowed s (fiber e h₀ r) (fun j ↦ (f j).map e.point)) hA hd)

end BUFM.Polar
#print axioms BUFM.Polar.solves_iff_orthogonal

