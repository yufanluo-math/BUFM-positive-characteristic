import CoreBatch00113
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import BUFM.JacquetExhaustion
import CoreBatch00744
import CoreBatch00599
import CoreBatch00606


-- RedIKAverage
section


/-! # Averages of a single vector with open stabilizer -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

/-- Consequence of being in the affine span of an orbit. -/
def Mix (r : G →* Module.End F V) (v w : V) :=
  ∀ (f : V →ₗ[F] F) (a : F), (∀ g, f (r g v) = a) → f w = a

/-- Normality of the stabilizing subgroup gives a two-sided averaging operator. -/
structure Average (r : G →* Module.End F V) (v w : V) : Prop where
  fixed : ∀ g, r g w = w
  data : ∃ P : Module.End F V, (∀ z, Mix r z (P z)) ∧ ∀ g, P (r g v) = w

theorem Average.mix (a : Average r v w) : Mix r v w := by
  obtain ⟨P,hp,hv⟩ := a.data
  simpa only [map_one,Module.End.one_apply] using (hv 1 ▸ hp (r 1 v) : Mix r (r 1 v) w)

theorem Average.pull (a : Average r v w) {z : V} (h : Mix r v z) :
    Mix r z w := by
  obtain ⟨P,hp,hv⟩ := a.data
  intro f c hf
  exact ((h (f.comp P) (f w) (fun g ↦ congrArg f (hv g))).symm.trans (hp z f c hf))

theorem average_exists (r : G →* Module.End F V) (v : V)
    (hs : ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ a ∈ H, r a v = v) :
    ∃ w, Average r v w := by
  obtain ⟨H,hf,hh⟩ := hs
  let N := H.normalCore
  letI := Fintype.ofFinite (G ⧸ N)
  let c := (Fintype.card (G ⧸ N) : F)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let P := c⁻¹ • total r N
  refine ⟨P v,?_,P,?_,?_⟩
  · intro g
    exact (FixSpace r).smul_mem c⁻¹ (average_fixed N (fun t ht ↦ hh t (H.normalCore_le ht))) g
  · intro z f b hb
    change f (c⁻¹ • total r N z) = b
    rw [map_smul, total, LinearMap.sum_apply, map_sum]
    simp only [hb, Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul F,
       ]
    exact inv_smul_smul₀ hc b
  · intro g
    exact congrArg (c⁻¹ • ·) (total_translate N g (fun t ht ↦ hh t (H.normalCore_le ht)))


end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKTest
section


/-! # The Gelfand–Kazhdan test on a compact segment of the unipotent group -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

/-- The ambient extension of the character need only be multiplicative
on the unipotent subgroup. The involution reverses multiplication. -/
structure Flip (τ : G → G) : Prop where
  rev : ∀ x y, τ (x*y) = τ y * τ x
  inv : Function.Involutive τ

structure Segment (τ : G → G) (ψ : G → F) (U : Subgroup G) : Prop extends Flip τ where
  stable : ∀ x ∈ U, τ x ∈ U
  mul : ∀ x ∈ U, ∀ y ∈ U, ψ (x*y) = ψ x * ψ y
  one : ψ 1 = 1
  same : ∀ x ∈ U, ψ (τ x) = ψ x

namespace Segment
variable (h : Segment τ ψ H₀)

def twist (h : Segment τ ψ H₀) : H₀ × H₀ →* Module.End F (G → F) where
  toFun a := {
    toFun f := fun x ↦ (ψ (a.1.val)⁻¹ * ψ a.2.val) * f ((a.1.val)⁻¹*x*a.2.val)
    map_add' f g := funext fun x ↦ mul_add _ _ _
    map_smul' c f := funext fun x ↦ mul_left_comm _ _ _ }
  map_one' := by
    ext f x
    change (ψ (1:G)⁻¹ * ψ 1) * f ((1:G)⁻¹ * x * 1) = f x
    rw [inv_one,h.one,one_mul,one_mul,mul_one,one_mul]
  map_mul' a b := by
    ext f x
    change (ψ (a.1.val*b.1.val)⁻¹ * ψ (a.2.val*b.2.val)) *
      f ((a.1.val*b.1.val)⁻¹*x*(a.2.val*b.2.val)) =
      (ψ (a.1.val)⁻¹ * ψ a.2.val) * ((ψ (b.1.val)⁻¹ * ψ b.2.val) *
        f ((b.1.val)⁻¹*((a.1.val)⁻¹*x*a.2.val)*b.2.val))
    rw [mul_inv_rev, h.mul _ (H₀.inv_mem b.1.prop) _ (H₀.inv_mem a.1.prop),
      h.mul _ a.2.prop _ b.2.prop]
    simp only [mul_assoc]
    ac_rfl

def reflect (τ : G → G) : Module.End F (G → F) where
  toFun f := fun x ↦ -f (τ x)
  map_add' _ _ := funext fun _ ↦ neg_add _ _
  map_smul' c f := funext fun x ↦ (mul_neg c (f (τ x))).symm

theorem reflect_twice (hf : Flip τ) (f : G → F) : reflect τ (reflect τ f) = f := by
  funext x
  change - -f (τ (τ x)) = f x
  rw [neg_neg,hf.inv]

theorem conjugate (a : H₀ × H₀) :
    ∃ b, ∀ f, reflect τ (h.twist a f) = h.twist b (reflect τ f) := by
  let l := τ a.2.val
  let r := τ (a.1.val)⁻¹
  have hl : l ∈ H₀ := h.stable _ a.2.prop
  have hr : r ∈ H₀ := h.stable _ (H₀.inv_mem a.1.prop)
  refine ⟨(⟨l⁻¹,H₀.inv_mem hl⟩,⟨r,hr⟩),fun f ↦ funext fun x ↦ ?_⟩
  change -((ψ (a.1.val)⁻¹ * ψ a.2.val) * f ((a.1.val)⁻¹*τ x*a.2.val)) =
    (ψ (l⁻¹)⁻¹ * ψ r) * -f (τ ((l⁻¹)⁻¹*x*r))
  rw [inv_inv, h.rev, h.rev, mul_neg]
  unfold l r
  rw [h.inv, h.inv, h.same _ a.2.prop, h.same _ (H₀.inv_mem a.1.prop),
    mul_comm (ψ a.2.val),mul_assoc (a.1.val)⁻¹]

theorem reflect_average {f w : G → F} (a : Average h.twist f w)
    (ha : ∀ x, f (τ x) = -f x) : ∀ x, w (τ x) = -w x := by
  have hf : reflect τ f = f := funext fun z ↦ neg_eq_iff_eq_neg.mpr (ha z)
  have hm : Mix h.twist f (reflect τ w) := by
    intro p c hp
    apply a.mix (p.comp (reflect τ)) c
    intro g
    obtain ⟨b,hb⟩ := h.conjugate g
    rw [LinearMap.comp_apply,hb,hf]
    exact hp b
  have hw : ∀ g, h.twist g (reflect τ w) = reflect τ w := by
    intro g
    obtain ⟨b,hb⟩ := h.conjugate g
    have he : reflect τ (h.twist g (reflect τ w)) = w := by
      rw [hb,show reflect τ (reflect τ w) = w from funext fun x ↦ by
        change - -w (τ (τ x)) = w x
        rw [neg_neg,h.inv],a.fixed]
    calc
      _ = reflect τ (reflect τ (h.twist g (reflect τ w))) := by
        exact (reflect_twice h.toFlip _).symm
      _ = _ := congrArg (reflect τ) he
  intro x
  have he := a.pull hm (LinearMap.proj x) (reflect τ w x) (fun g ↦ by rw [hw];rfl)
  change w x = -w (τ x) at he
  rw [he,neg_neg]

end Segment

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKCover
section


/-! # Descent through a finite chain of unipotent averages -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

namespace Segment

/-- Either the stabilizer is incompatible with the character, or the
orbit meets its reflection with matching character. -/
def Good (τ : G → G) (ψ : G → F) (U : Subgroup G) (x : G) : Prop :=
  ∃ a ∈ U, ∃ b ∈ U, (a*x*b = x ∧ ψ a * ψ b ≠ 1) ∨ (a*x*b = τ x ∧ ψ a * ψ b = 1)

variable {h : Segment τ ψ H₀} {k : Segment τ ψ H₁} {f w z : G → F}

theorem vanish (havg : Average h.twist f w) (ha : ∀ x, f (τ x) = -f x)
    (x : G) (hg : Good τ ψ H₀ x) : w x = 0 := by
  obtain ⟨a,ua,b,ub,hor⟩ := hg
  have he := congrFun (havg.fixed (⟨a⁻¹,H₀.inv_mem ua⟩,⟨b,ub⟩)) x
  change ψ a⁻¹⁻¹ * ψ b * w (a⁻¹⁻¹*x*b) = w x at he
  rw [inv_inv] at he
  rcases hor with ⟨heq,hn⟩ | ⟨heq,hh⟩
  · rw [heq] at he
    by_contra hz
    exact hn (mul_right_cancel₀ hz (he.trans (one_mul _).symm))
  · rw [heq,hh,one_mul, h.reflect_average havg ha] at he
    have h0 : 2 * w x = 0 := by rw [two_mul]; exact (neg_eq_iff_add_eq_zero.mp he)
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

theorem move_back (havg : Average h.twist f w) {x : G} (hx : w x ≠ 0)
    (hsm : Mix h.twist f z) :
    ∃ a ∈ H₀, ∃ b ∈ H₀, z (a*x*b) ≠ 0 := by
  by_contra! hc
  apply hx
  apply havg.pull hsm (LinearMap.proj x) 0
  intro g
  change ψ _ * ψ _ * z _ = 0
  rw [hc _ (H₀.inv_mem g.1.prop) _ g.2.prop,mul_zero]

theorem move_down (hle : H₁ ≤ H₀) (havg : Average h.twist f w)
    (kavg : Average k.twist f z) {x : G} (hx : w x ≠ 0) :
    ∃ a ∈ H₀, ∃ b ∈ H₀, z (a*x*b) ≠ 0 := by
  refine move_back havg hx ?_
  intro p c hp
  apply kavg.mix p c
  intro g
  exact hp (⟨g.1.val,hle g.1.prop⟩,⟨g.2.val,hle g.2.prop⟩)

theorem keep (havg : Average h.twist f w) {x : G} (hx : w x ≠ 0)
    {a b : G} (ha : a ∈ H₀) (hb : b ∈ H₀) : w (a*x*b) ≠ 0 := by
  have he := congrFun (havg.fixed (⟨a⁻¹,H₀.inv_mem ha⟩,⟨b,hb⟩)) x
  change ψ a⁻¹⁻¹ * ψ b * w (a⁻¹⁻¹*x*b) = w x at he
  rw [inv_inv] at he
  intro h0
  exact hx (he.symm.trans (by rw [h0,mul_zero]))

/-- A nonzero last average gives one point of the original support where
every earlier average is nonzero simultaneously. -/
theorem descend {U : ℕ → Subgroup G} (hs : Monotone U) {h : ∀ n, Segment τ ψ (U n)}
    {w : ℕ → G → F} (a : ∀ n, Average (h n).twist f (w n)) (m : ℕ) :
    ∀ n ≤ m, ∀ x, (∀ j, n ≤ j → j ≤ m → w j x ≠ 0) →
      ∃ y, f y ≠ 0 ∧ ∀ j ≤ m, w j y ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro _ x hx
    obtain ⟨b,hb,c,hc,hy⟩ := move_back (a 0) (hx 0 le_rfl (Nat.zero_le _))
      (z:=f) (fun p d hd ↦ by simpa using hd 1)
    exact ⟨_,hy,fun j hj ↦ keep (a j) (hx j (Nat.zero_le _) hj)
      (hs (Nat.zero_le _) hb) (hs (Nat.zero_le _) hc)⟩
  | succ n ih =>
    intro hn x hx
    obtain ⟨b,hb,c,hc,hy⟩ := move_down (hs (Nat.le_succ n))
      (a (n+1)) (a n) (hx _ le_rfl hn)
    refine ih ((Nat.le_succ n).trans hn) (b*x*c) ?_
    intro j hj hm
    rcases hj.eq_or_lt with rfl | hj
    · exact hy
    exact keep (a j) (hx j hj hm) (hs hj hb) (hs hj hc)

end Segment

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKUniform
section




/-! # Compactness makes unipotent averaging uniform on the support -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

theorem tube {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (hs : IsCompact S) {f : X × Y → Z} (hf : IsLocallyConstant f) (x : X) :
    ∀ᶠ t in 𝓝 x, ∀ y ∈ S, f (t,y) = f (x,y) := by
  have ht : IsOpen {p : X × Y | f p = f (x,p.2)} :=
    (hf.prodMk (hf.comp_continuous (continuous_const.prodMk continuous_snd)))
      {q | q.1 = q.2}
  have he : ({x} : Set X) ×ˢ S ⊆ {p : X × Y | f p = f (x,p.2)} := by
    rintro ⟨z,y⟩ ⟨hz,_⟩
    rw [show z = x from hz]
    exact rfl
  obtain ⟨U,W,hu,_,hx,hw,hh⟩ := generalized_tube_lemma isCompact_singleton hs ht he
  filter_upwards [hu.mem_nhds (hx (Set.mem_singleton x))] with t ht
  exact fun y hy ↦ hh ⟨ht,hw hy⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem smooth_vector [CompactSpace G]
    (r : G →* Module.End F V) (x : V) (h : ∀ᶠ g in 𝓝 (1:G), r g x = x) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ a ∈ H, r a x = x := by
  let U : Subgroup G := {
    carrier := {g | r g x = x}
    one_mem' := by rw [Set.mem_setOf_eq,map_one]; rfl
    mul_mem' := fun {a b} ha hb ↦ by
      change r (a*b) x = x
      rw [map_mul,Module.End.mul_apply,show r b x = x from hb]
      exact ha
    inv_mem' := fun {a} ha ↦ by
      change r a⁻¹ x = x
      calc
        _ = r a⁻¹ (r a x) := congrArg (r a⁻¹) (show r a x = x from ha).symm
        _ = _ := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl }
  haveI := Subgroup.quotient_finite_of_isOpen U (U.isOpen_of_mem_nhds (g:=1) h)
  exact ⟨U,Subgroup.finiteIndex_of_finite_quotient,fun _ ha ↦ ha⟩

namespace Segment
variable (h : Segment τ ψ H₀) {f w : G → F}

theorem stab (hf : IsLocallyConstant f) (hs : IsCompact (Function.support f))
    (hp : IsLocallyConstant (fun a : H₀ ↦ ψ a.val)) :
    ∀ᶠ a in 𝓝 (1:H₀ × H₀), h.twist a f = f := by
  let q (a : H₀ × H₀) (x : G) := a.1.val⁻¹*x*a.2.val
  have hq : Continuous (fun p : (H₀ × H₀) × G ↦ q p.1 p.2) :=
    (((continuous_fst.fst.subtype_val).inv).mul continuous_snd).mul
      continuous_fst.snd.subtype_val
  have he : ∀ᶠ a in 𝓝 (1:H₀ × H₀), ∀ x ∈ Function.support f, f (q a x) = f x := by
    simpa [q, Function.comp_def] using tube hs (hf.comp_continuous hq) (1:H₀ × H₀)
  have hv := (continuous_inv.tendsto (1:H₀ × H₀))
  rw [inv_one] at hv
  have h₁ := (IsLocallyConstant.iff_eventually_eq _).mp hp 1
  have h₂ := (continuous_fst.inv).tendsto (1:H₀ × H₀)
  rw [show ((1:H₀ × H₀).1)⁻¹ = 1 from inv_one] at h₂
  have h₃ := continuous_snd.tendsto (1:H₀ × H₀)
  filter_upwards [he,hv.eventually he,h₂.eventually h₁,
    h₃.eventually h₁] with a ha hb h1 h2
  funext x
  have hw : f (q a x) = f x := by
    by_cases hx : x ∈ Function.support f
    · exact ha x hx
    by_cases hy : q a x ∈ Function.support f
    · have e := hb _ hy
      have hz : q a⁻¹ (q a x) = x := by simp [q,mul_assoc]
      rw [hz] at e
      exact e.symm
    exact (not_not.mp hy).trans (not_not.mp hx).symm
  change ψ a.1.val⁻¹ * ψ a.2.val * f (q a x) = f x
  change ψ a.1.val⁻¹ = ψ 1 at h1
  change ψ a.2.val = ψ 1 at h2
  rw [h1,h2,h.one,one_mul,one_mul]
  exact hw

theorem constancy (hc : IsCompact (H₀ : Set G)) (hf : IsLocallyConstant f)
    (a : Average h.twist f w) : IsLocallyConstant w := by
  letI : CompactSpace H₀ := isCompact_iff_compactSpace.mp hc
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hq : Continuous (fun p : G × (H₀ × H₀) ↦ p.2.1.val⁻¹ * p.1 * p.2.2.val) :=
    (continuous_snd.fst.subtype_val.inv.mul continuous_fst).mul continuous_snd.snd.subtype_val
  filter_upwards [tube isCompact_univ (hf.comp_continuous hq) x] with y hy
  apply sub_eq_zero.mp
  refine a.mix ((LinearMap.proj y : (G → F) →ₗ[F] F) - (LinearMap.proj x : (G → F) →ₗ[F] F)) 0 ?_
  intro b
  exact sub_eq_zero.mpr (congrArg (ψ b.1.val⁻¹ * ψ b.2.val * ·) (hy b trivial))

/-- An antisymmetric compactly supported test has zero average at a single
finite stage. This does not require a locally closed orbit stratification. -/
theorem kill {U : ℕ → Subgroup G} (hs : Monotone U)
    (k : ∀ n, Segment τ ψ (U n)) (hc : ∀ n, IsCompact (U n : Set G))
    (hp : ∀ n, IsLocallyConstant (fun a : U n ↦ ψ a.val))
    (hg : ∀ x : G, ∃ n, Good τ ψ (U n) x)
    (hf : IsLocallyConstant f) (ht : IsCompact (Function.support f)) (ha : ∀ x, f (τ x) = -f x) :
    ∃ n, Average (k n).twist f 0 := by
  have hm (n : ℕ) : ∃ w, Average (k n).twist f w := by
    letI : CompactSpace (U n) := isCompact_iff_compactSpace.mp (hc n)
    exact average_exists _ _ (smooth_vector _ _ ((k n).stab hf ht (hp n)))
  choose w hw using hm
  let O (n : ℕ) := {x | w n x = 0}
  have ho (n) : IsOpen (O n) := ((k n).constancy (hc n) hf (hw n)).isOpen_fiber 0
  have hu : Function.support f ⊆ ⋃ n, O n := by
    intro x _
    obtain ⟨n,hn⟩ := hg x
    exact Set.mem_iUnion.mpr ⟨n,vanish (hw n) ha x hn⟩
  obtain ⟨s,he⟩ := ht.elim_finite_subcover O ho hu
  let m := s.sup id
  have hz : w m = 0 := by
    funext x
    by_contra hx
    obtain ⟨y,hy,hh⟩ := descend hs hw m m le_rfl x
      (fun j hj hj' ↦ (le_antisymm hj' hj).symm ▸ hx)
    obtain ⟨j,hj,h0⟩ := Set.mem_iUnion₂.mp (he hy)
    exact hh j (Finset.le_sup (f:=id) hj) h0
  exact ⟨m,hz ▸ hw m⟩

end Segment

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKSchur
section



/-! # Consequences of transpose duality for matrix coefficients -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Algebraic content of inverse-transpose duality after conjugation by
the longest Weyl element. -/
structure Pairing (r : G →* Module.End F V) (τ : G → G) where
  form : V →ₗ[F] V →ₗ[F] F
  inj : Function.Injective form
  trans : ∀ g x y, form (r g x) y = form x (r (τ g) y)
  onto : ∀ f : V →ₗ[F] F, (∀ᶠ g in 𝓝 (1:G), ∀ z, f (r g z) = f z) →
    ∃ x, form x = f

structure Irreducible (r : G →* Module.End F V) : Prop where
  simple : ∀ M : Submodule F V, (∀ g, ∀ z ∈ M, r g z ∈ M) → M = ⊥ ∨ M = ⊤
  scalar : ∀ T : Module.End F V, (∀ g z, T (r g z) = r g (T z)) → ∃ c : F, ∀ z, T z = c • z
  smooth : ∀ x, ∀ᶠ g in 𝓝 (1:G), r g x = x

namespace Pairing
variable (B : Pairing r τ)

theorem symmetry (h : Irreducible r) (ht : Flip τ) (hτ : Tendsto τ (𝓝 1) (𝓝 1)) :
    ∃ c : F, ∀ x y, B.form x y = c * B.form y x := by
  have lift (x : V) : ∃ z, B.form z = B.form.flip x := by
    apply B.onto
    filter_upwards [hτ.eventually (h.smooth x)] with g hg y
    change B.form (r g y) x = B.form y x
    rw [B.trans]
    exact congrArg (B.form y) (by exact hg)
  choose T he using lift
  let D : Module.End F V := {
    toFun := T
    map_add' x y := B.inj (by rw [map_add,he,he,he,map_add])
    map_smul' a x := B.inj (by rw [map_smul,he,he,map_smul];rfl) }
  have hd (g : G) (x : V) : D (r g x) = r g (D x) := by
    apply B.inj
    ext y
    change B.form (T _) y = B.form (r g (T x)) y
    rw [B.trans,he,he,LinearMap.flip_apply,LinearMap.flip_apply,B.trans,ht.inv]
  obtain ⟨c,hc⟩ := h.scalar D hd
  refine ⟨c,fun x y ↦ ?_⟩
  change B.form.flip y x = _
  rw [← he,show T y = c • y from hc y,map_smul,LinearMap.smul_apply,smul_eq_mul]

def algebraSpan (r : G →* Module.End F V) : Submodule F (Module.End F V) :=
  Submodule.span F (Set.range r)

theorem closed_left (g : G) {T : Module.End F V} (hT : T ∈ algebraSpan r) :
    r g * T ∈ algebraSpan r := by
  induction hT using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨k,rfl⟩ := ha
    exact Submodule.subset_span ⟨_,map_mul r g k⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

def evaluate (r : G →* Module.End F V) (x : V) : algebraSpan r →ₗ[F] V :=
  (LinearMap.applyₗ (R:=F) x).comp (algebraSpan r).subtype

theorem cyclic (h : Irreducible r) {x : V} (hx : x ≠ 0) :
    LinearMap.range (evaluate r x) = ⊤ := by
  refine (h.simple _ ?_).resolve_left ?_
  · rintro g _ ⟨T,rfl⟩
    exact ⟨⟨_,closed_left g T.prop⟩,rfl⟩
  intro he
  apply hx
  have hm : x ∈ LinearMap.range (evaluate r x) := by
    refine ⟨⟨r 1,Submodule.subset_span ⟨1,rfl⟩⟩,?_⟩
    change r 1 x = x
    rw [map_one];rfl
  rwa [he,Submodule.mem_bot] at hm

theorem proportional (h : Irreducible r) (ht : Flip τ) {x y : V} (hx : x ≠ 0)
    (he : ∀ g, B.form y (r g x) = B.form (r g y) x) :
    ∃ c : F, y = c • x := by
  have hd (T : Module.End F V) (hT : T ∈ algebraSpan r) :
      B.form y (T x) = B.form (T y) x := by
    induction hT using Submodule.span_induction with
    | mem a ha => obtain ⟨g,rfl⟩ := ha; exact he g
    | zero => simp
    | add a b _ _ ha hb => simp only [add_apply,map_add,ha,hb]
    | smul c a _ ha => simp only [smul_apply,map_smul,ha]
  have ker (T : Module.End F V) (hT : T ∈ algebraSpan r) (hz : T x = 0) : T y = 0 := by
    have h0 (g : G) : B.form (T y) (r g x) = 0 := by
      have e := hd _ (closed_left (τ g) hT)
      rw [Module.End.mul_apply,hz,map_zero,map_zero,Module.End.mul_apply,B.trans,ht.inv] at e
      exact e.symm
    apply B.inj
    rw [map_zero]
    ext z
    obtain ⟨⟨A,hA⟩,rfl⟩ := LinearMap.range_eq_top.mp (cyclic h hx) z
    change B.form (T y) (A x) = 0
    induction hA using Submodule.span_induction with
    | mem a ha => obtain ⟨g,rfl⟩ := ha; exact h0 g
    | zero => simp
    | add a b _ _ ha hb => simp only [add_apply,map_add,ha,hb,add_zero]
    | smul c a _ ha => simp only [smul_apply,map_smul,ha,smul_zero]
  obtain ⟨P,hP⟩ := LinearMap.exists_rightInverse_of_surjective _ (cyclic h hx)
  let D := (evaluate r y).comp P
  have eq (T : Module.End F V) (hT : T ∈ algebraSpan r) : D (T x) = T y := by
    have hz : ((P (T x)).val - T) x = 0 := sub_eq_zero.mpr (DFunLike.congr_fun hP _)
    exact sub_eq_zero.mp (ker _ ((algebraSpan r).sub_mem (P _).prop hT) hz)
  have hi (g : G) (z : V) : D (r g z) = r g (D z) := by
    obtain ⟨⟨T,hT⟩,rfl⟩ := LinearMap.range_eq_top.mp (cyclic h hx) z
    change D ((r g * T) x) = r g (D (T x))
    rw [eq T hT,eq _ (closed_left _ hT)]
    rfl
  obtain ⟨c,hc⟩ := h.scalar D hi
  have hv : D x = y := by
    have e := eq (r 1) (Submodule.subset_span ⟨1,rfl⟩)
    rwa [map_one,Module.End.one_apply,Module.End.one_apply] at e
  exact ⟨c,hv.symm.trans (hc x)⟩
end Pairing

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKProjection
section


/-! # Smooth projectors and their transpose representatives -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

variable [TopologicalSpace G] [IsTopologicalGroup G]

structure Level (K : Subgroup G) (τ : G → G) : Prop where
  compact : IsCompact (K : Set G)
  opened : IsOpen (K : Set G)
  stable : ∀ x ∈ K, τ x ∈ K

structure Projector (r : G →* Module.End F V) (K : Subgroup G) (P : Module.End F V) : Prop where
  fixed : ∀ x, ∀ g ∈ K, r g (P x) = P x
  modif : ∀ x, x - P x ∈ differences (r.comp K.subtype)
  smooth : Smooth (r.comp K.subtype)

namespace Projector
variable {P Q : Module.End F V} {K L : Subgroup G}

theorem unique (hr : Smooth (r.comp K.subtype)) {x y : V}
    (hx : ∀ g ∈ K, r g x = x) (hy : ∀ g ∈ K, r g y = y)
    (h : x - y ∈ differences (r.comp K.subtype)) : x = y :=
  sub_eq_zero.mp <| fixed_injective hr h fun g ↦ by
    change r g.val (x-y) = _
    rw [map_sub,hx g.val g.prop,hy g.val g.prop]

theorem exists_proj (hr : Irreducible r) (hK : Level K τ) :
    ∃ P, Projector r K P := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.compact
  have hs : Smooth (r.comp K.subtype) := fun x ↦ smooth_vector _ _
    ((continuous_subtype_val.tendsto (1:K)).eventually (hr.smooth x))
  choose P hf hm using average_mod hs
  have hp (x : V) (g) (hg : g ∈ K) : r g (P x) = P x := hf x ⟨g,hg⟩
  let Q : Module.End F V := {
    toFun := P
    map_add' x y := by
      refine unique hs (hp _) (fun g hg ↦ by rw [map_add,hp _ g hg,hp _ g hg]) ?_
      have h := (differences _).sub_mem ((differences _).add_mem (hm x) (hm y)) (hm (x+y))
      rw [show P (x+y) - (P x + P y) = x - P x + (y - P y) - (x+y-P (x+y)) by abel]
      exact h
    map_smul' a x := by
      refine unique hs (hp _) (fun g hg ↦ by rw [map_smul,hp _ g hg]) ?_
      have h := (differences _).sub_mem ((differences _).smul_mem a (hm x)) (hm (a • x))
      rw [smul_sub] at h
      change P (a • x) - a • P x ∈ _
      rwa [show P (a • x) - a • P x = a • x - a • P x - (a • x - P (a • x)) by abel] }
  exact ⟨Q,hp,hm,hs⟩

theorem preserve (p : Projector r K P) {x : V} (hx : ∀ g ∈ K, r g x = x) :
    P x = x := (unique p.smooth hx (p.fixed x) (p.modif x)).symm

theorem left (p : Projector r K P) {g} (hg : g ∈ K) (x : V) : P (r g x) = P x := by
  refine unique p.smooth (p.fixed _) (p.fixed _) ?_
  have hm : r g x - x ∈ differences (r.comp K.subtype) :=
    Submodule.subset_span ⟨⟨g,hg⟩,x,rfl⟩
  have h := (differences _).sub_mem ((differences _).add_mem hm (p.modif x)) (p.modif (r g x))
  rwa [show P (r g x) - P x = r g x - x + (x-P x) - (r g x-P (r g x)) by abel]

theorem normalized (p : Projector r K P) (g : G)
    (hn : ∀ a : G, g*a*g⁻¹ ∈ K ↔ a ∈ K) (x : V) :
    r g (P x) = P (r g x) := by
  have h₀ : ∀ t ∈ K, r t (r g (P x)) = r g (P x) := by
    intro t ht
    have h : g⁻¹*t*g ∈ K := (hn _).mp (by simpa [mul_assoc])
    rw [← Module.End.mul_apply,← map_mul,show t*g = g*(g⁻¹*t*g) by group,
      map_mul,Module.End.mul_apply,p.fixed _ _ h]
  have h₁ : ∀ z ∈ differences (r.comp K.subtype), r g z ∈ differences (r.comp K.subtype) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t,w,rfl⟩ := hz
      refine Submodule.subset_span ⟨⟨_,(hn _).mpr t.prop⟩,r g w,?_⟩
      change r g (r t.val w - w) = r (g*t.val*g⁻¹) (r g w) - r g w
      rw [map_sub,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right]
    | zero => rw [map_zero];exact Submodule.zero_mem _
    | add z t _ _ hz ht => rw [map_add];exact Submodule.add_mem _ hz ht
    | smul a z _ hz => rw [map_smul];exact Submodule.smul_mem _ _ hz
  refine unique p.smooth h₀ (p.fixed _) ?_
  have he := (differences _).sub_mem (p.modif (r g x)) (h₁ _ (p.modif x))
  rwa [map_sub,sub_sub_sub_cancel_left] at he

theorem evaluate {f : V →ₗ[F] F} (p : Projector r K P)
    (hf : ∀ g ∈ K, ∀ x, f (r g x) = f x) (x : V) : f x = f (P x) := by
  have h : differences (r.comp K.subtype) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,v,rfl⟩
    change f (r g.val v - v) = 0
    rw [map_sub,hf _ g.prop,sub_self]
  exact sub_eq_zero.mp ((map_sub f _ _).symm.trans (h (p.modif x)))

theorem adjoint (B : Pairing r τ) (ht : Flip τ) (hK : Level K τ) (p : Projector r K P)
    (x y : V) : B.form (P x) y = B.form x (P y) := by
  have h1 : B.form (P x) y = B.form (P x) (P y) := by
    apply p.evaluate
    intro g hg z
    rw [← ht.inv g,← B.trans,p.fixed _ _ (hK.stable _ hg)]
  have h2 : B.form x (P y) = B.form (P x) (P y) := by
    refine p.evaluate (f:=B.form.flip (P y)) ?_ x
    intro g hg z
    rw [LinearMap.flip_apply,B.trans,p.fixed _ _ (hK.stable _ hg)]
    rfl
  exact h1.trans h2.symm
end Projector

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKCounting
section


/-! # Finite coset sums in the proof of local multiplicity one -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {K L : Subgroup G} {C : Set G} {s : Finset (G ⧸ L)} {a b : G}

/-- A point set which is invariant under right L-translations, recorded by
a finite set of right cosets. -/
def Cut (L : Subgroup G) (C : Set G) (s : Finset (G ⧸ L)) :=
  ∀ x : G, (x : G ⧸ L) ∈ s ↔ x ∈ C

theorem cut_of_compact [TopologicalSpace G] [IsTopologicalGroup G]
    (hL : IsOpen (L : Set G)) (hc : IsCompact C)
    (hr : ∀ x ∈ C, ∀ l ∈ L, x*l ∈ C) :
    ∃ s, Cut L C s := by
  let O (x : G) := {y : G | (x : G ⧸ L) = y}
  have ho (x : G) : O x ∈ 𝓝 x := by
    have he : O x = (fun y ↦ x⁻¹*y) ⁻¹' (L:Set G) := Set.ext fun _ ↦ QuotientGroup.eq
    exact (he ▸ (hL.preimage (continuous_const.mul continuous_id)).mem_nhds
      (show x⁻¹*x ∈ L by rw [inv_mul_cancel]; exact L.one_mem) : O x ∈ 𝓝 x)
  obtain ⟨t,ht,hh⟩ := hc.elim_nhds_subcover O (fun x _ ↦ ho x)
  refine ⟨t.image (QuotientGroup.mk (s:=L)), fun x ↦ ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hx
    simpa using hr y (ht y hy) _ (QuotientGroup.eq.mp e)
  · intro hx
    obtain ⟨y,hy,e⟩ := Set.mem_iUnion₂.mp (hh hx)
    exact Finset.mem_image.mpr ⟨y,hy,e⟩

theorem lift_value {E : Type*} {f : G → E} (h : ∀ x, ∀ l ∈ L, f (x*l) = f x)
    (x : G) : f (QuotientGroup.mk (s:=L) x).out = f x := by
  have he := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (s:=L) x)).symm
  simpa using h x _ he

theorem Cut.out (h : Cut L C s) (q : G ⧸ L) : q ∈ s ↔ q.out ∈ C := by
  simpa only [QuotientGroup.out_eq'] using h q.out

theorem permute {E : Type*} [AddCommMonoid E] (f : G → E)
    (hf : ∀ x, ∀ l ∈ L, f (x*l) = f x)
    (hs : ∀ x : G, ((a*x*b : G) : G ⧸ L) ∈ s ↔ (x : G ⧸ L) ∈ s)
    (hb : ∀ l, b⁻¹*l*b ∈ L ↔ l ∈ L) :
    (∑ q ∈ s, f (a*q.out*b)) = ∑ q ∈ s, f q.out := by
  let p (q : G ⧸ L) : G ⧸ L := QuotientGroup.mk (a*q.out*b)
  have hp (x : G) : p x = QuotientGroup.mk (a*x*b) := by
    apply QuotientGroup.eq.mpr
    have e := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (s:=L) x))
    convert (hb _).mpr e using 1
    group
  have hin : ∀ q ∈ s, p q ∈ s := fun q hq ↦ (hs q.out).mpr (by rwa [QuotientGroup.out_eq'])
  apply Finset.sum_bij (fun q _ ↦ p q) hin
  · intro q _ r _ he
    have hi := QuotientGroup.eq.mp he
    change (a*q.out*b)⁻¹*(a*r.out*b) ∈ L at hi
    rw [← QuotientGroup.out_eq' q,← QuotientGroup.out_eq' r]
    apply QuotientGroup.eq.mpr
    exact (hb _).mp (by convert hi using 1;group)
  · intro q hq
    let x := a⁻¹*q.out*b⁻¹
    have e : a*x*b = q.out := by unfold x;group
    have hm : (x:G ⧸ L) ∈ s := (hs x).mp (by rwa [e,QuotientGroup.out_eq'])
    exact ⟨x,hm,(hp x).trans (by rw [e,QuotientGroup.out_eq'])⟩
  exact fun q _ ↦ (lift_value hf (a*q.out*b)).symm

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKDouble
section


/-! # Computing a double-coset sum by two compact projections -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {K L : Subgroup G} {s : Finset (G ⧸ L)} {g : G}

/-- The two sides of the compact double orbit are kept explicit. -/
def cell (K : Subgroup G) (g : G) := {x : G | ∃ a ∈ K, ∃ b ∈ K, a*g*b=x}

theorem base_cell (K : Subgroup G) (g : G) : g ∈ cell K g :=
  ⟨1,K.one_mem,1,K.one_mem,by simp⟩

theorem move_cell {a b : G} (ha : a ∈ K) (hb : b ∈ K) {x : G} (hx : x ∈ cell K g) :
    a*x*b ∈ cell K g := by
  obtain ⟨c,hc,d,hd,rfl⟩ := hx
  exact ⟨_,K.mul_mem ha hc,_,K.mul_mem hd hb,by group⟩

theorem cell_left {a : G} (ha : a ∈ K) (x : G) :
    a*x ∈ cell K g ↔ x ∈ cell K g := by
  constructor
  · intro hx
    simpa using move_cell (K.inv_mem ha) K.one_mem hx
  · intro hx
    simpa using move_cell ha K.one_mem hx

theorem sum_fixed (hv : ∀ l ∈ L, r l v = v) {a : G}
    (hs : ∀ x : G, ((a*x : G) : G ⧸ L) ∈ s ↔ (x:G ⧸ L) ∈ s) :
    r a (∑ q ∈ s, r q.out v) = ∑ q ∈ s, r q.out v := by
  have he := permute (s:=s) (a:=a) (b:=1) (fun x ↦ r x v)
    (fun x l hl ↦ by dsimp; rw [map_mul,Module.End.mul_apply,hv _ hl]) (by simpa using hs)
    (fun l ↦ by simp)
  simp only [mul_one,map_mul,Module.End.mul_apply] at he
  rw [map_sum]
  exact he

variable [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Module.End F V}

theorem cell_fixed (p : Projector r K P) (hv : ∀ l ∈ L, r l v = v)
    (hs : Cut L (cell K g) s) :
    P (∑ q ∈ s, r q.out v) = ∑ q ∈ s, r q.out v := by
  apply p.preserve
  intro a ha
  exact sum_fixed hv (fun x ↦ by rw [hs _,hs _]; exact cell_left ha x)

theorem fiber_value (p : Projector r K P) (hl : L ≤ K) (hv : ∀ l ∈ L, r l v = v)
    (hs : Cut L (cell K g) s) (y : G) (hy : y ∈ cell K g) :
    let M := s.filter fun q ↦ (q.out : G ⧸ K) = y
    ∑ q ∈ M, P (r q.out v) = M.card • P (r g (P v)) := by
  intro M
  let t := ∑ q ∈ M, r q.out v
  have hm (x : G) : (x:G ⧸ L) ∈ M ↔ (x:G ⧸ K) = y := by
    have hf : ((QuotientGroup.mk (s:=L) x).out : G ⧸ K) = x :=
      QuotientGroup.eq.mpr (hl (QuotientGroup.eq.mp
        (QuotientGroup.out_eq' (QuotientGroup.mk (s:=L) x))))
    rw [show M = _ from rfl, Finset.mem_filter,hf, hs _]
    apply and_iff_right_of_imp
    intro hx
    have he := QuotientGroup.eq.mp hx.symm
    simpa using move_cell K.one_mem he hy
  have ht (k : G) (hk : k ∈ K) : r k (r y⁻¹ t) = r y⁻¹ t := by
    have he : r (y*k*y⁻¹) t = t := by
      refine sum_fixed hv (fun x ↦ ?_)
      rw [hm,hm]
      have hj : ((y*k*y⁻¹*x : G) : G ⧸ K) = y ↔ (x:G ⧸ K) = y := by
        rw [QuotientGroup.eq,QuotientGroup.eq,show (y*k*y⁻¹*x)⁻¹*y = x⁻¹*y*k⁻¹ by group]
        exact K.mul_mem_cancel_right (K.inv_mem hk)
      exact hj
    rw [← Module.End.mul_apply, ← map_mul,show k*y⁻¹ = y⁻¹*(y*k*y⁻¹) by group,
      map_mul, Module.End.mul_apply,he]
  have hu : r y⁻¹ t = M.card • P v := by
    rw [← p.preserve ht]
    unfold t
    rw [map_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl (g:=fun _ ↦ P v) ?_) (Finset.sum_const _)
    intro q hq
    rw [← Module.End.mul_apply (r y⁻¹), ← map_mul]
    apply p.left
    exact QuotientGroup.eq.mp (Finset.mem_filter.mp hq).2.symm
  have he : P (r y (P v)) = P (r g (P v)) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := hy
    rw [map_mul,map_mul,Module.End.mul_apply,p.fixed _ _ hb,Module.End.mul_apply,p.left ha]
  have hv' : t = M.card • r y (P v) := by
    have hh := congrArg (r y) hu
    rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,map_nsmul] at hh
  rw [← map_sum]
  change P t = _
  rw [hv',map_nsmul,he]

theorem count_cell (p : Projector r K P) (hl : L ≤ K) (hv : ∀ l ∈ L, r l v = v)
    (hs : Cut L (cell K g) s) (f : V →ₗ[F] F) :
    ∑ q ∈ s, f (r q.out v) = s.card • f (P (r g (P v))) := by
  let w (q : G ⧸ L) : G ⧸ K := q.out
  have hq (q) (hq : q ∈ s.image w) : q.out ∈ cell K g := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    have he := QuotientGroup.eq.mp (QuotientGroup.out_eq' (w z)).symm
    simpa [w] using move_cell K.one_mem he ((hs.out z).mp hz)
  have hmaps (q) (hq : q ∈ s) : w q ∈ s.image w := Finset.mem_image_of_mem w hq
  rw [← map_sum,← cell_fixed p hv hs,map_sum]
  have he : (∑ q ∈ s, P (r q.out v)) = ∑ _ ∈ s, P (r g (P v)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun _ ↦ P (r g (P v)))]
    apply Finset.sum_congr rfl
    intro q hq'
    have e := fiber_value p hl hv hs _ (hq _ hq')
    dsimp only at e
    rw [QuotientGroup.out_eq'] at e
    rw [Finset.sum_const]
    exact e
  rw [he,Finset.sum_const,map_nsmul]

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKSupport
section


/-! # Compact double-coset tests and finite counting after averaging -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

variable {K L U : Subgroup G} {g : G} {C : Set G} {s : Finset (G ⧸ L)}

def expand (U : Subgroup G) (C : Set G) : Set G :=
  {x | ∃ a ∈ U, ∃ y ∈ C, ∃ b ∈ U, a*y*b = x}

theorem expand_mem {x : G} (hx : x ∈ C) : x ∈ expand U C :=
  ⟨1,U.one_mem,x,hx,1,U.one_mem,by simp⟩

theorem expand_move {a b : G} (ha : a ∈ U) (hb : b ∈ U) (x : G) :
    a*x*b ∈ expand U C ↔ x ∈ expand U C := by
  have h {p q z : G} (hp : p ∈ U) (hq : q ∈ U) (hz : z ∈ expand U C) :
      p*z*q ∈ expand U C := by
    obtain ⟨c,hc,y,hy,d,hd,rfl⟩ := hz
    exact ⟨_,U.mul_mem hp hc,y,hy,_,U.mul_mem hd hq,by group⟩
  exact ⟨fun he ↦ by simpa [mul_assoc] using h (U.inv_mem ha) (U.inv_mem hb) he, h ha hb⟩

def mark (F : Type u) [Field F] (K : Subgroup G) (g x : G) : F :=
  if x ∈ cell K g then 1 else 0

def oddTest (F : Type u) [Field F] (τ : G → G) (K : Subgroup G) (g : G) : G → F :=
  mark F K g - mark F K (τ g)

theorem mark_right {l : G} (hl : l ∈ K) (x : G) : mark F K g (x*l) = mark F K g x := by
  have he : x*l ∈ cell K g ↔ x ∈ cell K g := by
    constructor
    · intro hx
      simpa using move_cell K.one_mem (K.inv_mem hl) hx
    · intro hx
      simpa using move_cell K.one_mem hl hx
  simp only [mark,he]

theorem cell_flip (ht : Flip τ) (hs : ∀ a ∈ K, τ a ∈ K) (x : G) :
    x ∈ cell K g ↔ τ x ∈ cell K (τ g) := by
  have h {z t : G} (hz : z ∈ cell K t) : τ z ∈ cell K (τ t) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := hz
    exact ⟨_,hs _ hb,_,hs _ ha,by rw [ht.rev,ht.rev,mul_assoc]⟩
  exact ⟨h,fun he ↦ by simpa only [ht.inv _] using h he⟩

theorem odd_flip (ht : Flip τ) (hs : ∀ a ∈ K, τ a ∈ K) (x : G) :
    oddTest F τ K g (τ x) = -oddTest F τ K g x := by
  have he : τ x ∈ cell K g ↔ x ∈ cell K (τ g) := by
    simpa only [ht.inv _] using cell_flip (g:=g) ht hs (τ x)
  simp only [oddTest, Pi.sub_apply,mark,he,← cell_flip (g:=g) ht hs x,neg_sub]

def Normalizes (U L : Subgroup G) : Prop :=
  ∀ u ∈ U, ∀ t, u*t*u⁻¹ ∈ L ↔ t ∈ L

section Topology
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem cell_compact (hc : IsCompact (K : Set G)) (g : G) : IsCompact (cell K g) := by
  have he : cell K g = (fun x : G × G ↦ x.1*g*x.2) '' ((K:Set G) ×ˢ (K:Set G)) := by
    ext x
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨(a,b),⟨ha,hb⟩,rfl⟩
    rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  rw [he]
  exact (hc.prod hc).image ((continuous_fst.mul continuous_const).mul continuous_snd)

theorem cell_open (ho : IsOpen (K : Set G)) (g : G) : IsOpen (cell K g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, y*x⁻¹ ∈ K :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (ho.mem_nhds (show x*x⁻¹ ∈ K by rw [mul_inv_cancel];exact K.one_mem))
  filter_upwards [h] with y hy
  simpa using (cell_left hy x).mpr hx

theorem mark_lc (hK : Level K τ) (g : G) : IsLocallyConstant (mark F K g) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  by_cases h : x ∈ cell K g
  · filter_upwards [(cell_open hK.opened g).mem_nhds h] with y hy
    simp only [mark,h,hy,if_true]
  filter_upwards [(cell_compact hK.compact g).isClosed.isOpen_compl.mem_nhds h] with y hy
  simp only [mark,h,show y ∉ cell K g from hy,if_false]

theorem odd_lc (hK : Level K τ) (g : G) : IsLocallyConstant (oddTest F τ K g) :=
  (mark_lc hK g).sub (mark_lc hK _)

theorem odd_compact (hK : Level K τ) (g : G) :
    IsCompact (Function.support (oddTest F τ K g)) := by
  apply IsCompact.of_isClosed_subset
    ((cell_compact hK.compact g).union (cell_compact hK.compact (τ g)))
  · exact ((odd_lc hK g).isOpen_fiber (0:F)).isClosed_compl
  intro x hx
  by_contra he
  exact hx (by simp [oddTest,mark,show x ∉ cell K g from fun h ↦ he (Or.inl h),
    show x ∉ cell K (τ g) from fun h ↦ he (Or.inr h)])

theorem expand_compact (hu : IsCompact (U : Set G)) (hc : IsCompact C) :
    IsCompact (expand U C) := by
  have he : expand U C = (fun p : G × G × G ↦ p.1*p.2.1*p.2.2) ''
      ((U:Set G) ×ˢ C ×ˢ (U:Set G)) := by
    ext x
    constructor
    · rintro ⟨a,ha,y,hy,b,hb,rfl⟩
      exact ⟨(a,y,b),⟨ha,hy,hb⟩,rfl⟩
    rintro ⟨⟨a,y,b⟩,⟨ha,hy,hb⟩,rfl⟩
    exact ⟨a,ha,y,hy,b,hb,rfl⟩
  rw [he]
  exact (hu.prod (hc.prod hu)).image ((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd)

theorem expanded_cut (hu : IsCompact (U : Set G)) (hK : Level K τ) (hl : L ≤ K)
    (ho : IsOpen (L:Set G)) (hn : Normalizes U L) (g : G) :
    ∃ s, Cut L (expand U (cell K g ∪ cell K (τ g))) s := by
  apply cut_of_compact ho (expand_compact hu
    ((cell_compact hK.compact _).union (cell_compact hK.compact _)))
  rintro _ ⟨a,ha,y,hy,b,hb,rfl⟩ l hL
  have hbl : b*l*b⁻¹ ∈ K := hl ((hn b hb l).mpr hL)
  refine ⟨a,ha,y*(b*l*b⁻¹),?_,b,hb,by group⟩
  rcases hy with hy | hy
  · exact Or.inl (by simpa using move_cell K.one_mem hbl hy)
  · exact Or.inr (by simpa using move_cell K.one_mem hbl hy)
end Topology

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKMatrix
section


/-! # Reflection of a Whittaker matrix coefficient at finite level -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

variable {K L U : Subgroup G} {g : G} {s : Finset (G ⧸ L)}

def weighted (s : Finset (G ⧸ L)) (m : G → F) : (G → F) →ₗ[F] F where
  toFun f := ∑ q ∈ s, f q.out * m q.out
  map_add' f h := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

theorem weighted_twist (h : Segment τ ψ U) (hn : Normalizes U L)
    {C : Set G} (hs : Cut L (expand U C) s) (f m : G → F)
    (hf : ∀ x, ∀ l ∈ L, f (x*l) = f x) (hm : ∀ x, ∀ l ∈ L, m (x*l) = m x)
    (he : ∀ a ∈ U, ∀ b ∈ U, ∀ x, m (a*x*b) = ψ a * ψ b * m x)
    (z : U × U) : weighted s m (h.twist z f) = weighted s m f := by
  let a := z.1.val⁻¹
  let b := z.2.val
  have ha : a ∈ U := U.inv_mem z.1.prop
  have hb : b ∈ U := z.2.prop
  have hi : ∀ l, b⁻¹*l*b ∈ L ↔ l ∈ L := by simpa using hn _ (U.inv_mem hb)
  have hw := permute (s:=s) (a:=a) (b:=b) (fun x ↦ f x * m x)
    (fun x l hl ↦ by dsimp;rw [hf _ _ hl,hm _ _ hl])
    (fun x ↦ by rw [hs _,hs _];exact expand_move ha hb x) hi
  refine Eq.trans (Finset.sum_congr rfl ?_) hw
  intro q _
  change ψ a * ψ b * f (a*q.out*b) * m q.out = f (a*q.out*b) * m (a*q.out*b)
  rw [he _ ha _ hb]
  ac_rfl

theorem weighted_mark (hs : Cut L (cell K g) s) {t : Finset (G ⧸ L)} (hst : s ⊆ t)
    (m : G → F) : weighted t m (mark F K g) = ∑ q ∈ s, m q.out := by
  change ∑ q ∈ t, mark F K g q.out * m q.out = _
  rw [← Finset.sum_subset hst (f:=fun q ↦ mark F K g q.out * m q.out)]
  · exact Finset.sum_congr rfl fun q hq ↦ by simp [mark,(hs.out q).mp hq]
  intro q _ hq
  simp [mark,mt (hs.out q).mpr hq]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {P Q : Module.End F V}

theorem restrict_count (p : Projector r K P) (hK : Level K τ) (hL : Level L τ) (hl : L ≤ K)
    (h : Segment τ ψ U) (hu : IsCompact (U:Set G)) (hn : Normalizes U L)
    (ha : Average h.twist (oddTest F τ K g) 0)
    {s t : Finset (G ⧸ L)} (hs : Cut L (cell K g) s) (ht : Cut L (cell K (τ g)) t)
    (f : V →ₗ[F] F) (hf : ∀ a ∈ U, ∀ z, f (r a z) = ψ a * f z)
    (hv : ∀ l ∈ L, r l v = v) (hv' : ∀ b ∈ U, r b v = ψ b • v) :
    (s.card:F) * f (P (r g (P v))) = (t.card:F) * f (P (r (τ g) (P v))) := by
  obtain ⟨d,hd⟩ := expanded_cut hu hK hl hL.opened hn g
  let m (x : G) := f (r x v)
  let a := oddTest F τ K g
  have hm (x : G) (l) (he : l ∈ L) : m (x*l) = m x := by
    unfold m
    rw [map_mul,Module.End.mul_apply,hv l he]
  have ht' (x : G) (l) (he : l ∈ L) : a (x*l) = a x := by
    unfold a oddTest
    rw [Pi.sub_apply,mark_right (hl he),mark_right (hl he),Pi.sub_apply]
  have he (u) (hu : u ∈ U) (b) (hb : b ∈ U) (x : G) : m (u*x*b) = ψ u * ψ b * m x := by
    unfold m
    rw [map_mul,map_mul,Module.End.mul_apply,hv' b hb,map_smul,map_smul,
      Module.End.mul_apply,hf u hu,smul_eq_mul,mul_comm (ψ u) (ψ b),mul_assoc]
  have h0 := ha.mix (weighted d m) (weighted d m a) (weighted_twist h hn hd a m ht' hm he)
  have h₁ : s ⊆ d := fun q hq ↦ (hd.out q).mpr (expand_mem (Or.inl ((hs.out q).mp hq)))
  have h₂ : t ⊆ d := fun q hq ↦ (hd.out q).mpr (expand_mem (Or.inr ((ht.out q).mp hq)))
  unfold a oddTest at h0
  rw [map_zero,map_sub,weighted_mark hs h₁,weighted_mark ht h₂] at h0
  unfold m at h0
  rw [count_cell p hl hv hs f,count_cell p hl hv ht f] at h0
  simpa only [← Nat.cast_smul_eq_nsmul F,smul_eq_mul] using sub_eq_zero.mp h0.symm

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKRefine
section


/-! # Choosing an open level invariant under a compact unipotent subgroup -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

variable {K L U : Subgroup G}

theorem Flip.one (h : Flip τ) : τ 1 = 1 :=
  mul_left_cancel (a:=τ 1) (by rw [← h.rev,one_mul,mul_one])

theorem Flip.inverse (h : Flip τ) (a : G) : τ a⁻¹ = (τ a)⁻¹ := by
  apply mul_left_cancel (a:=τ a)
  rw [← h.rev,inv_mul_cancel,h.one,mul_inv_cancel]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem refine_level (hK : Level K τ) (h : Segment τ ψ U) (hc : IsCompact (U:Set G)) :
    ∃ L ≤ K, Level L τ ∧ Normalizes U L := by
  let L : Subgroup G := {
    carrier := {x | ∀ u ∈ U, u*x*u⁻¹ ∈ K}
    one_mem' := by
      intro u hu
      rw [mul_one,mul_inv_cancel]
      exact K.one_mem
    mul_mem' := by
      intro x y hx hy u hu
      convert K.mul_mem (hx u hu) (hy u hu) using 1
      group
    inv_mem' := by
      intro x hx u hu
      convert K.inv_mem (hx u hu) using 1
      group }
  have hle : L ≤ K := fun x hx ↦ by simpa using hx 1 U.one_mem
  have ho : IsOpen (L : Set G) := by
    have he : IsOpen {p : G × G | p.2*p.1*p.2⁻¹ ∈ K} :=
      hK.opened.preimage ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
    have hs : ({1} : Set G) ×ˢ (U:Set G) ⊆ {p : G × G | p.2*p.1*p.2⁻¹ ∈ K} := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      change y*x*y⁻¹ ∈ K
      rw [show x = 1 from hx,mul_one,mul_inv_cancel]
      exact K.one_mem
    obtain ⟨V,W,hv,-,h₁,hw,hc⟩ := generalized_tube_lemma isCompact_singleton hc he hs
    exact L.isOpen_of_mem_nhds (g:=1) (Filter.mem_of_superset
      (hv.mem_nhds (h₁ (Set.mem_singleton _))) (fun x hx u hu ↦ @hc (x,u) ⟨hx,hw hu⟩))
  have hl : IsCompact (L : Set G) := hK.compact.of_isClosed_subset
    (show IsClosed (L : Set G) from OpenSubgroup.isClosed ⟨L,ho⟩) hle
  have ht : ∀ x ∈ L, τ x ∈ L := by
    intro x hx u hu
    have e := hK.stable _ (hx _ (U.inv_mem (h.stable _ hu)))
    rwa [inv_inv,h.rev,h.rev,h.toFlip.inverse,h.inv,← mul_assoc] at e
  refine ⟨L,hle,⟨hl,ho,ht⟩,?_⟩
  have hm (a : G) (ha : a ∈ U) (x : G) (hx : x ∈ L) : a*x*a⁻¹ ∈ L := by
    intro u hu
    convert hx (u*a) (U.mul_mem hu ha) using 1
    group
  intro u hu x
  exact ⟨fun h₀ ↦ by simpa [mul_assoc] using hm _ (U.inv_mem hu) _ h₀,hm u hu x⟩

theorem cell_cut (hk : Level K τ) (hl : Level L τ) (he : L ≤ K) (g : G) :
    ∃ s : Finset (G ⧸ L), Cut L (cell K g) s ∧ 0 < s.card := by
  obtain ⟨s,hs⟩ := cut_of_compact hl.opened (cell_compact hk.compact g)
    (fun x hx l h ↦ by simpa using move_cell K.one_mem (he h) hx)
  exact ⟨s,hs,Finset.card_pos.mpr ⟨g,(hs g).mpr (base_cell _ _)⟩⟩

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKRepresentatives
section


/-! # Smooth representatives of Whittaker functionals -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {P Q : Module.End F V} {K L U : Subgroup G} {f m : V →ₗ[F] F}

namespace Pairing
variable (B : Pairing r τ)

theorem representative (p : Projector r K P) (hK : Level K τ) (f : V →ₗ[F] F) :
    ∃ x, B.form x = f.comp P := by
  apply B.onto
  filter_upwards [hK.opened.mem_nhds K.one_mem] with g hg z
  exact congrArg f (p.left hg z)

theorem fixed (p : Projector r K P) (hK : Level K τ) (he : B.form v = f.comp P)
    (l : G) (hl : l ∈ K) : r l v = v := by
  apply B.inj
  ext x
  rw [B.trans,he,comp_apply,comp_apply,p.left (hK.stable _ hl)]

theorem transforms (q : Projector r L Q) (h : Segment τ ψ U) (hn : Normalizes U L)
    (he : B.form v = f.comp Q)
    (hf : ∀ a ∈ U, ∀ z, f (r a z) = ψ a * f z)
    (b : G) (hb : b ∈ U) : r b v = ψ b • v := by
  apply B.inj
  ext x
  rw [B.trans,map_smul,he,smul_apply,comp_apply,comp_apply,
    ← q.normalized _ (hn _ (h.stable _ hb)),hf _ (h.stable _ hb),h.same b hb,smul_eq_mul]

theorem compatible (ht : Flip τ) (p : Projector r K P) (hK : Level K τ)
    (q : Projector r L Q) (hl : L ≤ K) (he : B.form v = f.comp P)
    (he' : B.form w = f.comp Q) : P w = v := by
  apply B.inj
  ext x
  rw [p.adjoint B ht hK,he,he',comp_apply,comp_apply,
    q.preserve (fun g hg ↦ p.fixed x g (hl hg))]

theorem first_count (p : Projector r K P) (hK : Level K τ)
    (q : Projector r L Q) (hL : Level L τ) (hl : L ≤ K)
    (h : Segment τ ψ U) (hu : IsCompact (U:Set G)) (hn : Normalizes U L)
    {g : G} (ha : Average h.twist (oddTest F τ K g) 0)
    {s t : Finset (G ⧸ L)} (hs : Cut L (cell K g) s) (ht : Cut L (cell K (τ g)) t)
    (hf : ∀ a ∈ U, ∀ z, f (r a z) = ψ a * f z)
    (hm : ∀ a ∈ U, ∀ z, m (r a z) = ψ a * m z)
    (hv : B.form v = f.comp P) (hw : B.form w = m.comp P) :
    (s.card:F) * B.form w (r g v) = (t.card:F) * B.form (r g w) v := by
  obtain ⟨u,he⟩ := B.representative q hL f
  have h₀ := restrict_count p hK hL hl h hu hn ha hs ht m hm
    (B.fixed q hL he) (B.transforms q h hn he hf)
  rw [B.compatible h.toFlip p hK q hl hv he] at h₀
  rw [B.trans,hw]
  exact h₀

theorem counted (hi : Irreducible r) (hc : Tendsto τ (𝓝 1) (𝓝 1))
    (p : Projector r K P) (hK : Level K τ)
    (h : Segment τ ψ U) (hu : IsCompact (U:Set G))
    {g : G} (ha : Average h.twist (oddTest F τ K g) 0)
    (hf : ∀ a ∈ U, ∀ z, f (r a z) = ψ a * f z)
    (hm : ∀ a ∈ U, ∀ z, m (r a z) = ψ a * m z)
    (hv : B.form v = f.comp P) (hw : B.form w = m.comp P) :
    B.form w (r g v) = B.form (r g w) v := by
  obtain ⟨L,hl,hL,hn⟩ := refine_level hK h hu
  obtain ⟨Q,q⟩ := Projector.exists_proj hi hL
  obtain ⟨s,hs,hs₀⟩ := cell_cut hK hL hl g
  obtain ⟨t,ht,ht₀⟩ := cell_cut hK hL hl (τ g)
  have e := B.first_count p hK q hL hl h hu hn ha hs ht hf hm hv hw
  have d := B.first_count p hK q hL hl h hu hn ha hs ht hm hf hw hv
  obtain ⟨c,hc'⟩ := B.symmetry hi h.toFlip hc
  have d' : (s.card:F) * B.form (r g w) v = (t.card:F) * B.form w (r g v) := by
    rw [hc' (r g w) v,hc' w (r g v), mul_left_comm, d,mul_left_comm]
  have hn' : (s.card:F) + t.card ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.add_pos_left hs₀ t.card).ne'
  exact mul_left_cancel₀ hn' (by rw [add_mul,add_mul,e,← d',add_comm])
end Pairing

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKCriterion
section


/-! # A transpose-duality criterion for local Whittaker uniqueness -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable {τ : G → G} {H₀ H₁ : Subgroup G} {ψ : G → F}

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

structure Criterion (τ : G → G) (ψ : G → F) (U : ℕ → Subgroup G) : Prop where
  tend : Tendsto τ (𝓝 1) (𝓝 1)
  basis : ∀ S ∈ 𝓝 (1:G), ∃ K : Subgroup G, (K:Set G) ⊆ S ∧ Level K τ
  parts : ∀ n, Segment τ ψ (U n)
  mono : Monotone U
  compact : ∀ n, IsCompact (U n : Set G)
  localChar : ∀ n, IsLocallyConstant (fun x : U n ↦ ψ x.val)
  compatible : ∀ x : G, ∃ n, Segment.Good τ ψ (U n) x

theorem Pairing.uniqueness (B : Pairing r τ) (hi : Irreducible r) {U : ℕ → Subgroup G}
    (h : Criterion τ ψ U) {f m : V →ₗ[F] F}
    (hf : ∀ n, ∀ a ∈ U n, ∀ z, f (r a z) = ψ a * f z)
    (hm : ∀ n, ∀ a ∈ U n, ∀ z, m (r a z) = ψ a * m z)
    (hm₀ : m ≠ 0) : ∃ c : F, f = c • m := by
  obtain ⟨x,hx⟩ : ∃ x, m x ≠ 0 := by
    by_contra! hn
    exact hm₀ (LinearMap.ext hn)
  refine ⟨f x / m x,LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨K,hk,hK⟩ := h.basis _ ((hi.smooth x).and (hi.smooth y))
  obtain ⟨P,p⟩ := Projector.exists_proj hi hK
  have hp : P x = x := p.preserve (fun _ hg ↦ (hk hg).1)
  have hp' : P y = y := p.preserve (fun _ hg ↦ (hk hg).2)
  obtain ⟨v,hv⟩ := B.representative p hK m
  obtain ⟨w,hw⟩ := B.representative p hK f
  have hv₀ : v ≠ 0 := by
    intro hz
    have he := DFunLike.congr_fun hv x
    rw [hz,map_zero,zero_apply,comp_apply,hp] at he
    exact hx he.symm
  have e (g : G) : B.form w (r g v) = B.form (r g w) v := by
    obtain ⟨n,hn⟩ := Segment.kill h.mono h.parts h.compact h.localChar h.compatible
      (odd_lc hK g) (odd_compact hK g) (odd_flip (h.parts 0).toFlip hK.stable)
    exact B.counted hi h.tend p hK (h.parts n) (h.compact n) hn (hm n) (hf n) hv hw
  obtain ⟨c,hc⟩ := B.proportional hi (h.parts 0).toFlip hv₀ e
  have he (z) (hz : P z = z) : f z = c * m z := by
    have t := DFunLike.congr_fun hw z
    rw [hc,map_smul,smul_apply,hv,comp_apply,comp_apply,hz,smul_eq_mul] at t
    exact t.symm
  rw [he x hp,mul_div_cancel_right₀ _ hx,smul_apply,smul_eq_mul]
  exact he y hp'

end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKCut
section




/-! # Symmetric compact approximations in the locally profinite group -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {K H₀ : Subgroup G} {τ : G → G} {s : G}

def Flip.cut (p : Flip τ) (K : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ K ∧ τ x ∈ K}
  one_mem' := ⟨K.one_mem,by rw [p.one];exact K.one_mem⟩
  mul_mem' {_ _} a b := ⟨K.mul_mem a.1 b.1,by rw [p.rev];exact K.mul_mem b.2 a.2⟩
  inv_mem' {_} a := ⟨K.inv_mem a.1,by rw [p.inverse];exact K.inv_mem a.2⟩

theorem Flip.cut_stable (p : Flip τ) {x : G} (hx : x ∈ p.cut K) : τ x ∈ p.cut K :=
  ⟨hx.2,by rw [p.inv];exact hx.1⟩

theorem Flip.cut_compact (p : Flip τ) (hc : Continuous τ) (hK : IsCompact (K : Set G)) :
    IsCompact (p.cut K : Set G) := hK.inter_right (hK.isClosed.preimage hc)

theorem Flip.basis [NonarchimedeanGroup G] (p : Flip τ) (hc : Continuous τ)
    (hK : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) (S : Set G) (hS : S ∈ 𝓝 (1:G)) :
    ∃ L : Subgroup G, (L : Set G) ⊆ S ∧ Level L τ := by
  obtain ⟨U,hu⟩ := NonarchimedeanGroup.is_nonarchimedean _ hS
  let L := K ⊓ U.toSubgroup
  have hl : IsOpen (L : Set G) := ho.inter U.isOpen
  exact ⟨p.cut L,fun _ hx ↦ hu hx.1.2,p.cut_compact hc (hK.inter_right U.isClosed),
    hl.inter (hl.preimage hc),fun _ hx ↦ p.cut_stable hx⟩

def dilate (K : Subgroup G) (s : G) (m : ℕ) : Subgroup G :=
  K.comap (MulAut.conj (s^m)).toMonoidHom

theorem dilate_compact (hK : IsCompact (K : Set G)) (s : G) (m : ℕ) :
    IsCompact (dilate K s m : Set G) := by
  have e : (dilate K s m : Set G) = (MulAut.conj (s^m)).symm '' (K:Set G) := by
    ext x
    change MulAut.conj (s^m) x ∈ K ↔ _
    constructor
    · exact fun hx ↦ ⟨_,hx,(MulAut.conj (s^m)).symm_apply_apply _⟩
    rintro ⟨y,hy,rfl⟩
    rwa [MulEquiv.apply_symm_apply]
  rw [e]
  exact hK.image ((continuous_const.mul continuous_id).mul continuous_const)

theorem dilate_mono (h : ∀ x ∈ K, s*x*s⁻¹ ∈ K) : Monotone (dilate K s) := by
  apply monotone_nat_of_le_succ
  intro m x hx
  change s^(m+1)*x*(s^(m+1))⁻¹ ∈ K
  rw [pow_succ']
  have h' := h (s^m*x*(s^m)⁻¹) hx
  simpa only [_root_.mul_inv_rev,mul_assoc] using h'

theorem cut_mono (p : Flip τ) (h : ∀ x ∈ K, s*x*s⁻¹ ∈ K) :
    Monotone (fun m ↦ p.cut (dilate K s m)) :=
  fun _ _ he _ hx ↦ ⟨dilate_mono h he hx.1,dilate_mono h he hx.2⟩

theorem cut_exhaust (p : Flip τ) (h : Exhausts K H₀ s) {x : G} (hx : x ∈ H₀) (hx' : τ x ∈ H₀) :
    ∃ m, x ∈ p.cut (dilate K s m) := by
  obtain ⟨m,hm⟩ := h x hx
  obtain ⟨n,hn⟩ := h _ hx'
  exact ⟨max m n,hm _ (le_max_left ..),hn _ (le_max_right ..)⟩


end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIDetection
section



/-! # Comparing cusp functions in two different spaces through the same measure -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 420000
variable {A K : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Field K] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
open Topology MeasureTheory

namespace Data
variable {D : Data K A}

theorem Flow.apply_sub_scale {I G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {P : D.Flow I G} {f h : G → ℂ} (hf : P.Allowed f) (hh : P.Allowed h) (c : ℂ) (g : G) :
    P.apply (fun z ↦ f z - c * h z) g = P.apply f g - c * P.apply h g := by
  have cf : Continuous (fun x ↦ f (P.u x * g) * P.θ x) :=
    (hf.1.comp (P.cont.mul continuous_const)).mul P.cθ
  have ch : Continuous (fun x ↦ h (P.u x * g) * P.θ x) :=
    (hh.1.comp (P.cont.mul continuous_const)).mul P.cθ
  have af := ((hf.period g).descend cf).integrable_of_hasCompactSupport
    (μ:=D.mass I) (HasCompactSupport.of_compactSpace _)
  have ah := ((hh.period g).descend ch).integrable_of_hasCompactSupport
    (μ:=D.mass I) (HasCompactSupport.of_compactSpace _)
  unfold Flow.apply avg
  simp only [sub_mul,mul_assoc]
  rw [integral_sub af (ah.const_mul c), integral_const_mul]

theorem Cusp.sub_scale {f h : Mat A n → ℂ} (hf : D.Cusp n f) (hh : D.Cusp n h)
    (sf : D.Stable n f) (sh : D.Stable n h) (cf : Continuous f) (ch : Continuous h)
    (c : ℂ) : D.Cusp n (fun z ↦ f z - c * h z) := by
  intro s h₀ hs
  funext g
  rw [Flow.apply_sub_scale (sf.cut cf hs.le) (sh.cut ch hs.le), hf s h₀ hs, hh s h₀ hs]
  simp

end Data

open BUFM.PositiveBG.FormTests.SplitPhase
namespace Paired
variable {R S : Type u} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]
    {p : SplitPhase K R S} [CompactSpace (p.unipotent n).Domain]
    {μ : Measure (p.unipotent n).Domain} [IsProbabilityMeasure μ] {D : Data K (R × S)}
    {V W : Submodule BUFM.PositiveBG.FormTests.C.{u} (Fn (Mat R n) (Mat S n))}

/-- Both functions are cuspidal, but their difference need not lie in either
representation. Apply the Fourier zero-test directly to that difference. -/
theorem compare (h : D.ι = p.left.prod p.right) (he : D.χ = p.phase)
    (hμ : (p.unipotent n).Invariant μ) (B : (p.unipotent n).Forms V)
    (C : (p.unipotent n).Forms W) (x : V) (y : W) (c : ℂ)
    (g : Mat R n × Mat S n)
    (hn : 0 < n) (ht : ∃ a, D.χ a ≠ 1)
    (cx : Continuous (translate x g)) (cy : Continuous (translate y g))
    (sx : D.Stable n (translate x g)) (sy : D.Stable n (translate y g))
    (hx : D.Cusp n (translate x g)) (hy : D.Cusp n (translate y g))
    (hz : ∀ r : Mat K n, (∫ z, B.descend x (p.diagonal r * g) z ∂μ) =
      c * ∫ z, C.descend y (p.diagonal r * g) z ∂μ) :
    eval x.val g = c * eval y.val g := by
  let f := fun z ↦ translate x g z - c * translate y g z
  have hs : D.Stable n f := fun r hr z ↦ by unfold f; rw [sx r hr,sy r hr]
  have hf : f 1 = 0 := by
    refine Data.detection (M:=model p hμ) hn ht (cx.sub (continuous_const.mul cy)) hs
      (hx.sub_scale hy sx sy cx cy c) ?_
    intro r
    let a := p.diagonal r * g
    refine ⟨fun z ↦ B.descend x a z - c * C.descend y a z,
      (B.continuous_descend _ _).sub (continuous_const.mul (C.continuous_descend _ _)),?_,?_⟩
    · rw [integral_sub (B.integrable x a) ((C.integrable y a).const_mul c),
        integral_const_mul,sub_eq_zero]
      exact hz r
    intro u
    change ((p.unipotent n).χ (parts R S n u.val))⁻¹ *
        eval x.val (parts R S n u.val * (p.diagonal r * g)) -
      c * (((p.unipotent n).χ (parts R S n u.val))⁻¹ *
        eval y.val (parts R S n u.val * (p.diagonal r * g))) =
      (D.χ (simpleSum u.val))⁻¹ *
        (eval x.val (parts R S n (u.val * D.rational r) * g) -
          c * eval y.val (parts R S n (u.val * D.rational r) * g))
    rw [character,map_mul,compare_rat h,he,mul_assoc (parts R S n u.val),mul_sub,mul_left_comm c]
  unfold f translate at hf
  rw [map_one,one_mul,sub_eq_zero] at hf
  exact hf

end Paired
end BUFM.Fourier
end


end
