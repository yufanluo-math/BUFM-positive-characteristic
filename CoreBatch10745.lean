import CoreBatch10404
import Packed743.B0030
import CoreBatch10438
import CoreBatch10358
import CoreBatch10419


-- Extended755.E109
section



/-! # Conjugation between the decomposition groups of two prolongations. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 440000
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w l : RootIdeal K} {n : ℕ} {a b : GK K} {z : Frobenius K}
namespace Change
variable (m : Change l w)
omit [NumberField K]

/-- The decomposition homomorphism uses the same conjugating element
as the change on the local Weil group. -/
def onD : decomp w →* decomp l :=
  MonoidHom.mk' (fun g ↦ ⟨m.s⁻¹ * g.val * m.s,by
    intro x
    rw [apply_mul,apply_mul]
    exact (m.inv.prime _).trans ((g.property _).trans (m.prime x))⟩) (by
    intro x y
    apply Subtype.ext
    change m.s⁻¹ * (x.val*y.val) * m.s =
      (m.s⁻¹ * x.val * m.s) * (m.s⁻¹ * y.val * m.s)
    group)

theorem onD_formula (g : decomp w) : g.val * m.s = m.s * (m.onD g).val := by
  change _ = m.s * (m.s⁻¹ * g.val * m.s)
  rw [← mul_assoc, mul_inv_cancel_left]

theorem onD_continuous : Continuous m.onD :=
  (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _

theorem onD_inertia (i : inertia w) :
    m.onD (AtCoefficient.incl w i) = AtCoefficient.incl l (m.onI i) :=
  rfl

theorem difference (c : Change l w) : m.s * c.s⁻¹ ∈ decomp w := by
  intro x
  rw [apply_mul,m.prime]
  exact c.inv.prime x

end Change
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

end
end


-- Extended755.E110
section



/-! # Changing prolongations in the two completion charts. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 470000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {l w : RootIdeal K}
namespace AlgebraicUnits.Chart
variable (C : Chart v l) (D₁ : Chart v w)

theorem comparison_element :
    ∃ m : Change l w, ∀ z : AlgebraicClosure K, C.i z = D₁.i (actOn m.s z) := by
  obtain ⟨g,hg⟩ := Tower.compare C.i D₁.i (RingHom.id (Ω v))
    (fun x ↦ (C.onK x).trans (D₁.onK x).symm)
  have hp (x : AInt K) : applyInt g x ∈ w ↔ x ∈ l := by
    rw [← D₁.place,← C.place]
    have he : onInt D₁.i (applyInt g x) = onInt C.i x := Subtype.ext (hg x.val).symm
    rw [he]
  exact ⟨⟨g,hp⟩,hg⟩

theorem align_with_change (m : Change l w) (hw : Above w v) :
    ∃ α : Loc v, ∀ x, α (C.i x) = D₁.i (actOn m.s x) := by
  obtain ⟨d,hd⟩ := C.comparison_element D₁
  let t : decomp w := ⟨_,m.difference d⟩
  refine ⟨(D₁.onto hw).symm t,fun x ↦ ?_⟩
  rw [hd,D₁.compatibility hw,ContinuousMulEquiv.apply_symm_apply]
  exact congrArg (fun g : GK K ↦ D₁.i (actOn g x)) (show t.val * d.s = m.s by
    change m.s*d.s⁻¹*d.s = m.s
    rw [inv_mul_cancel_right])

end AlgebraicUnits.Chart
end BUFM.PositiveBG.PlaceRing.DirectArtin

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 470000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {l w : RootIdeal K}
namespace AlgebraicUnits.Chart
variable (C : Chart v l) (D₁ : Chart v w)

theorem determined_on_global (hl : Above l v) {α β : Loc v}
    (h : ∀ x, α (C.i x) = β (C.i x)) : α = β := by
  apply (C.onto hl).injective
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply C.i.injective
  exact (C.compatibility hl α x).symm.trans ((h x).trans (C.compatibility hl β x))

theorem alignment_conjugates (m : Change l w) (hl : Above l v) (hw : Above w v)
    (α : Loc v) (h : ∀ x, α (C.i x) = D₁.i (actOn m.s x)) (g : decomp w) :
    (D₁.onto hw).symm g * α = α * (C.onto hl).symm (m.onD g) := by
  apply C.determined_on_global hl
  intro x
  change (D₁.onto hw).symm g (α (C.i x)) = α ((C.onto hl).symm (m.onD g) (C.i x))
  rw [h,D₁.compatibility hw,C.compatibility hl,ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply,h]
  exact congrArg (fun t : GK K ↦ D₁.i (actOn t x)) (m.onD_formula g)

end AlgebraicUnits.Chart
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Extended755.E111
section




/-! # A single conjugating element in the local absolute Galois group. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 520000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : Place K} {l w : RootIdeal K} {e₀ : Primes.below v = p}
    {hl : Above l v} {hw : Above w v}
open PlaceRing.DirectArtin.AlgebraicUnits.Chart
namespace Position
variable (d : Position (p:=p) (K:=K) ⟨v,l,e₀,hl⟩) (b : Position (p:=p) (K:=K) ⟨v,w,e₀,hw⟩)

/-- Any isomorphism of the completed local closures over the local field
gives a rational Galois automorphism between the two labelled copies. -/
theorem align_local (α : Loc v) :
    ∃ δ : G p, ∀ z, δ (d.i.e z) = b.i.e (α z) := by
  let e : A p ≃+* A p := (d.i.e.symm.trans α.toRingEquiv).trans b.i.e
  have he (z : Ω v) : e (d.i.e z) = b.i.e (α z) := by
    change b.i.e (α (d.i.e.symm (d.i.e z))) = _
    rw [RingEquiv.symm_apply_apply]
  have hi (x : ℤ_[p]) : e (base p x) = base p x := by
    conv_lhs => rw [← d.i.scalar_map x,he,α.commutes]
    exact b.i.scalar_map x
  have hq : e.toRingHom.comp (algebraMap ℚ_[p] (A p)) = algebraMap ℚ_[p] (A p) := by
    apply IsFractionRing.ringHom_ext (A:=ℤ_[p])
    exact hi
  exact ⟨AlgEquiv.ofRingEquiv (f:=e) (DFunLike.congr_fun hq),he⟩

end Position
end BUFM.PositiveBG.Crystalline.Rational

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 520000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : Place K} {l w : RootIdeal K} {e₀ : Primes.below v = p}
    {hl : Above l v} {hw : Above w v}
open PlaceRing.DirectArtin.AlgebraicUnits.Chart
namespace Position
variable (d : Position (p:=p) (K:=K) ⟨v,l,e₀,hl⟩) (b : Position (p:=p) (K:=K) ⟨v,w,e₀,hw⟩)

theorem compatible_change (m : Change l w) :
    ∃ δ : G p, (∀ x, δ (d.globalMap x) = b.globalMap (actOn m.s x)) ∧
      ∀ g : decomp w, b.lift g * δ = δ * d.lift (m.onD g) := by
  obtain ⟨α,h⟩ := d.C.align_with_change b.C m hw
  obtain ⟨δ,hδ⟩ := d.align_local b α
  refine ⟨δ,fun x ↦ (hδ _).trans (congrArg b.i.e (h x)),?_⟩
  intro g
  apply AlgEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := d.i.e.surjective y
  change b.i.push ((b.C.onto hw).symm g) (δ (d.i.e x)) =
    δ (d.i.push ((d.C.onto hl).symm (m.onD g)) (d.i.e x))
  rw [hδ,b.i.push_apply,d.i.push_apply,hδ]
  exact congrArg (fun t : Loc v ↦ b.i.e (t x)) (d.C.alignment_conjugates b.C m hl hw α h g)

end Position
end BUFM.PositiveBG.Crystalline.Rational

end
end
