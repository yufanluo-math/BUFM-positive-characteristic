import CARealize
import CCClass

/- Source CFMinimal.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
namespace Scalar
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
   {x y z a b c : A} {V W : Submodule k A}

/-- The trace functional after quotienting out its radical. -/
structure Character (k A : Type u) [Field k] [Ring A] [Algebra k A] where
  t : A →ₗ[k] k
  cyclic : ∀ x y, t (x*y) = t (y*x)
  detect : ∀ x, (∀ y, t (x*y) = 0) → x = 0
  square : ∀ x, x*x = 0 → t x = 0
  integral : ∀ x, x*x = x → ∃ m : ℕ, t x = (m:k)

def left (V : Submodule k A) : Prop := ∀ a x, x ∈ V → a*x ∈ V

structure Simple (V : Submodule k A) : Prop where
  invariant : left V
  proper : V ≠ ⊥
  generated : ∀ x ∈ V, x ≠ 0 → ∀ y ∈ V, ∃ a : A, a*x = y

def principal (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A] (a : A) :
    Submodule k A := LinearMap.range (LinearMap.mulRight k a)

omit [FiniteDimensional k A] in
theorem mem_principal : x ∈ principal k a ↔ ∃ b : A, b*a = x := Iff.rfl

theorem self_principal (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A] (a : A) :
    a ∈ principal k a := ⟨1,one_mul a⟩

theorem left_principal (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A] (a : A) :
    left (principal k a) := by
  intro b x hx
  obtain ⟨y,rfl⟩ := mem_principal.mp hx
  exact ⟨b*y,mul_assoc ..⟩

theorem simple_inside (h : left V) (hne : V ≠ ⊥) :
    ∃ W : Submodule k A, W ≤ V ∧ Simple W := by
  let S : Set (Submodule k A) := {U | U ≤ V ∧ left U ∧ U ≠ ⊥}
  obtain ⟨W,⟨hle,hw,hn⟩,hm⟩ := wellFounded_lt.has_min S ⟨V,le_rfl,h,hne⟩
  refine ⟨W,hle,hw,hn,?_⟩
  intro x hx hx' y hy
  have hl : principal k x ≤ W := by
    intro w h
    obtain ⟨u,rfl⟩ := mem_principal.mp h
    exact hw u x hx
  have h₁ : principal k x ≠ ⊥ := by
    intro he
    have hz := self_principal k x
    rw [he,Submodule.mem_bot] at hz
    exact hx' hz
  have h₂ := hl.eq_or_lt.resolve_right (hm _ ⟨hl.trans hle,left_principal _ _,h₁⟩)
  exact mem_principal.mp (h₂.symm ▸ hy)

namespace Simple
variable (H : Simple V)
include H

theorem idempotent (T : Character k A) :
    ∃ e ∈ V, e ≠ (0:A) ∧ ∀ x ∈ V, x*e = x := by
  obtain ⟨u,hu,hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot H.proper
  obtain ⟨a,ha⟩ : ∃ a, T.t (u*a) ≠ 0 := by
    by_contra! he
    exact hu' (T.detect u he)
  let v := a*u
  have hv : v ∈ V := H.invariant _ _ hu
  have hv' : v*v ≠ 0 := fun h ↦ ha ((T.cyclic u a).trans (T.square v h))
  have h₂ := H.invariant v v hv
  obtain ⟨b,hb⟩ := H.generated _ h₂ hv' v hv
  let e := b*v
  have he : e ∈ V := H.invariant _ _ hv
  have hev : e*v = v := (mul_assoc _ _ _).trans hb
  have hv₀ : v ≠ 0 := by intro h; exact hv' (by rw [h,zero_mul])
  refine ⟨e,he,fun h ↦ hv₀ (hev.symm.trans (by rw [h,zero_mul])),?_⟩
  intro x hx
  by_contra h
  have hx' := V.sub_mem (H.invariant x e he) hx
  obtain ⟨d,hd⟩ := H.generated _ hx' (sub_ne_zero.mpr h) v hv
  apply hv'
  conv_lhs => lhs; rw [← hd]
  rw [mul_assoc,sub_mul,mul_assoc,hev,sub_self,mul_zero]

theorem scalar [IsAlgClosed k] (hx : x ∈ V) : ∃ r : k, ∀ y ∈ V, y*x = r • y := by
  letI : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr H.proper
  let f : End k V := (LinearMap.mulRight k x).restrict (fun y _ ↦ H.invariant _ _ hx)
  obtain ⟨a,ha⟩ := f.exists_eigenvalue
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have he : v.val*x = a • v.val := congrArg Subtype.val hv.apply_eq_smul
  refine ⟨a,fun y hy ↦ ?_⟩
  obtain ⟨b,rfl⟩ := H.generated _ v.2 (fun h ↦ hv.2 (Subtype.ext h)) y hy
  rw [mul_assoc,he,mul_smul_comm]

end Simple

end Scalar
end Attach
end BUFM.LLC
end


/- Source CFRank.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
namespace Scalar
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
   {x y z a b c : A} {V W : Submodule k A}

namespace Simple
variable (H : Simple V)

noncomputable def act (H : Simple V) : A →ₐ[k] End k V where
  toFun a := (LinearMap.mulLeft k a).restrict (H.invariant a)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (one_mul x.val)
  map_mul' a b := LinearMap.ext fun x ↦ Subtype.ext (mul_assoc a b x.val)
  map_zero' := LinearMap.ext fun x ↦ Subtype.ext (zero_mul x.val)
  map_add' a b := LinearMap.ext fun x ↦ Subtype.ext (add_mul a b x.val)
  commutes' r := LinearMap.ext fun x ↦ Subtype.ext ((Algebra.smul_def r x.val).symm)

@[simp] theorem act_apply (x : V) (a : A) : (H.act a x).val = a*x.val := rfl

theorem trace_tensor (f : V →ₗ[k] k) (x : V) :
    LinearMap.trace k V (LinearMap.toSpanSingleton k V x ∘ₗ f) = f x := by
  have he : f ∘ₗ LinearMap.toSpanSingleton k V x = f x • (1 : End k k) := by
    apply LinearMap.ext
    intro a
    simp [mul_comm]
  rw [LinearMap.trace_comp_comm',he,map_smul,LinearMap.trace_one]
  simp

include H
variable [IsAlgClosed k] {e : A}

theorem trace_rank (T : Character k A) (he : e ∈ V) (hne : e ≠ 0)
    (hid : ∀ x ∈ V, x*e = x) (hx : x ∈ V) (b : A) :
    T.t (x*b) = T.t e * LinearMap.trace k V (H.act (x*b)) := by
  obtain ⟨f,hf⟩ := (LinearMap.toSpanSingleton k A e).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton k A hne)
  have hs (z) (hz : z ∈ V) : e*z = f (e*z) • e := by
    obtain ⟨a,ha⟩ := H.scalar hz
    have he' : f (a • e) = a := LinearMap.congr_fun hf a
    rw [ha _ he,he']
  let φ := f ∘ₗ (LinearMap.mulLeft k e) ∘ₗ (LinearMap.mulLeft k b) ∘ₗ V.subtype
  have hr : H.act (x*b) = (LinearMap.toSpanSingleton k V ⟨x,hx⟩) ∘ₗ φ := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change x*b*z.val = f (e*(b*z.val)) • x
    have ht := congrArg (x * ·) (hs (b*z.val) (H.invariant _ _ z.2))
    dsimp only at ht
    rw [← mul_assoc,hid x hx,mul_smul_comm,hid x hx] at ht
    rw [mul_assoc]
    exact ht
  rw [hr,trace_tensor]
  have hc : T.t (e*(b*x)) = T.t (x*b) := by
    rw [T.cyclic e _,mul_assoc,hid x hx,T.cyclic b x]
  rw [← hc,hs _ (H.invariant b x hx),map_smul,smul_eq_mul,mul_comm]
  rfl

end Simple

end Scalar
end Attach
end BUFM.LLC
end


/- Source CFHull.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
namespace Scalar
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
   {x y z a b c : A} {V W : Submodule k A}

noncomputable def hull (V : Submodule k A) : Submodule k A :=
  Submodule.span k {z | ∃ x ∈ V, ∃ y, x*y = z}

theorem mem_hull (hx : x ∈ V) (y : A) : x*y ∈ hull V :=
  Submodule.subset_span ⟨x,hx,y,rfl⟩

theorem hull_left (hv : left V) : left (hull V) := by
  intro a z hz
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨x,hx,y,rfl⟩ := h
    rw [← mul_assoc]
    exact mem_hull (hv a x hx) y
  | zero => rw [mul_zero];exact (hull V).zero_mem
  | add _ _ _ _ hx hy => rw [mul_add];exact (hull V).add_mem hx hy
  | smul t _ _ hx => rw [mul_smul_comm];exact (hull V).smul_mem _ hx

theorem hull_right (hx : x ∈ hull V) (a : A) : x*a ∈ hull V := by
  induction hx using Submodule.span_induction with
  | mem z h =>
    obtain ⟨x,hx,y,rfl⟩ := h
    rw [mul_assoc]
    exact mem_hull hx _
  | zero => rw [zero_mul];exact (hull V).zero_mem
  | add _ _ _ _ hx hy => rw [add_mul];exact (hull V).add_mem hx hy
  | smul t _ _ hx => rw [smul_mul_assoc];exact (hull V).smul_mem _ hx

theorem hull_one (hq : ∀ x ∈ V, z*x = x) : ∀ x ∈ hull V, z*x = x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨x,hx,y,rfl⟩ := h
    rw [← mul_assoc,hq _ hx]
  | zero => rw [mul_zero]
  | add _ _ _ _ hx hy => rw [mul_add,hx,hy]
  | smul t _ _ hx => rw [mul_smul_comm,hx]

namespace Simple
variable (H : Simple V) (T : Character k A)
include H T

theorem point (hx : x ∈ V) : ∃ q ∈ hull V, q*x = x := by
  by_cases hz : x = 0
  · exact ⟨0,(hull V).zero_mem,by rw [zero_mul,hz]⟩
  obtain ⟨a,ha⟩ : ∃ a, T.t (x*a) ≠ 0 := by
    by_contra! he
    exact hz (T.detect x he)
  have hn : x*a*x ≠ 0 := by
    intro h
    exact ha (T.square _ (by rw [← mul_assoc,h,zero_mul]))
  obtain ⟨b,hb⟩ := H.generated _ (H.invariant (x*a) x hx) hn _ hx
  exact ⟨b*(x*a),hull_left H.invariant _ _ (mem_hull hx a),by rw [mul_assoc,hb]⟩

theorem unit : ∃ q ∈ hull V, ∀ x ∈ V, q*x = x := by
  let f : A → End k A := fun a ↦ LinearMap.mulLeft k (1-a)
  have hs : ∃ q ∈ hull V, ∀ x ∈ V, f q x = 0 := by
    apply maximize f (hull V : Set A) ⟨0,(hull V).zero_mem⟩
    intro a ha x hx
    obtain ⟨b,hb,he⟩ := H.point T (H.invariant (1-a) x hx)
    refine ⟨a+b*(1-a),(hull V).add_mem ha (hull_right hb _),?_,?_⟩
    · intro y hy
      have hy' : (1-a)*y = 0 := hy
      change (1-(a+b*(1-a)))*y = 0
      rw [← sub_sub,sub_mul,mul_assoc,hy',mul_zero,sub_self]
    change (1-(a+b*(1-a)))*x = 0
    rw [← sub_sub,sub_mul,mul_assoc,he,sub_self]
  obtain ⟨q,hq,he⟩ := hs
  refine ⟨q,hq,fun x hx ↦ ?_⟩
  have hh : (1-q)*x = 0 := he x hx
  rw [sub_mul,one_mul,sub_eq_zero] at hh
  exact hh.symm

theorem central : ∃ q ∈ hull V, (∀ x ∈ V, q*x = x) ∧ q*q = q ∧ ∀ x, q*x = x*q := by
  obtain ⟨q,hq,hh⟩ := H.unit T
  have hl := hull_one hh
  have hr (x) (hx : x ∈ hull V) : x*q = x := by
    apply sub_eq_zero.mp
    apply T.detect
    intro y
    rw [sub_mul,map_sub,T.cyclic _ y,T.cyclic x y,← mul_assoc,T.cyclic _ q,
      hl _ (hull_left H.invariant _ _ hx),sub_self]
  refine ⟨q,hq,hh,hl _ hq,fun x ↦ ?_⟩
  conv_lhs => rw [← hr _ (hull_right hq x),mul_assoc]
  exact hl _ (hull_left H.invariant _ _ hq)

theorem trace_hull [IsAlgClosed k] :
    ∃ m : ℕ, ∀ x ∈ hull V, T.t x = (m:k) * LinearMap.trace k V (H.act x) := by
  obtain ⟨e,he,hn,hid⟩ := H.idempotent T
  obtain ⟨m,hm⟩ := T.integral e (hid e he)
  refine ⟨m,?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨y,hy,b,rfl⟩ := h
    rw [← hm,H.trace_rank T he hn hid hy]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,map_add,hx,hy,mul_add]
  | smul t _ _ hx =>
    rw [map_smul,map_smul,map_smul,hx,mul_smul_comm]

end Simple

end Scalar
end Attach
end BUFM.LLC
end


/- Source CFAlgebra.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
namespace Scalar
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
   {x y z a b c : A} {V W : Submodule k A}

def Realizable (t : A → k) : Prop :=
  ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module k E) (_ : FiniteDimensional k E)
    (r : A →* End k E), ∀ a, LinearMap.trace k E (r a) = t a

theorem realizable_zero : Realizable (fun _ : A ↦ (0:k)) := by
  let E := Fin 0 → k
  refine ⟨E,inferInstance,inferInstance,inferInstance,1,fun a ↦ ?_⟩
  change LinearMap.trace k E 1 = 0
  rw [LinearMap.trace_one]
  simp [E]

theorem Realizable.add {t u : A → k} (ht : Realizable t) (hu : Realizable u) :
    Realizable (fun a ↦ t a + u a) := by
  obtain ⟨E,_,_,_,r,hr⟩ := ht
  obtain ⟨F,_,_,_,s,hs⟩ := hu
  let h : A →* End k (E × F) := {
    toFun a := (r a).prodMap (s a)
    map_one' := by
      rw [map_one,map_one]
      exact LinearMap.ext fun _ ↦ rfl
    map_mul' a b := by
      rw [map_mul,map_mul]
      exact LinearMap.ext fun _ ↦ rfl }
  refine ⟨E × F,inferInstance,inferInstance,inferInstance,h,fun a ↦ ?_⟩
  exact (LinearMap.trace_prodMap' _ _).trans (congrArg₂ (·+·) (hr a) (hs a))

theorem Realizable.repeat {t : A → k} (ht : Realizable t) (m : ℕ) :
    Realizable (fun a ↦ (m:k)*t a) := by
  induction m with
  | zero => simpa only [Nat.cast_zero,zero_mul] using (realizable_zero (A:=A) (k:=k))
  | succ m ih =>
    simp only [Nat.cast_succ,add_mul,one_mul]
    exact ih.add ht

structure Central (c : A) : Prop where
  idem : c*c = c
  center : ∀ x, c*x = x*c

variable (T : Character k A)

theorem smaller (hc : Central c) (hv : V ≤ principal k c) (H : Simple V)
    (hq : x ∈ hull V) (he : ∀ z ∈ V, x*z = z) (hx : Central x) :
    Central (c-x) ∧ principal k (c-x) < principal k c := by
  have hcv (y) (hy : y ∈ V) : c*y = y := by
    obtain ⟨b,rfl⟩ := mem_principal.mp (hv hy)
    rw [hc.center,mul_assoc,hc.idem]
  have hcx : c*x = x := hull_one hcv _ hq
  have hxc := (hc.center x).symm.trans hcx
  have hcc : (c-x)*c = c-x := by rw [sub_mul,hxc,hc.idem]
  have h₀ : (c-x)*x = 0 := by rw [sub_mul,hcx,hx.idem,sub_self]
  refine ⟨⟨by rw [mul_sub,hcc,h₀,sub_zero],fun a ↦ by rw [sub_mul,mul_sub,hc.center,hx.center]⟩,?_,?_⟩
  · intro y hy
    obtain ⟨b,rfl⟩ := mem_principal.mp hy
    exact mem_principal.mpr ⟨_,show b*(c-x)*c = b*(c-x) by rw [mul_assoc,hcc]⟩
  · intro h
    obtain ⟨b,hb⟩ := mem_principal.mp (h (self_principal k c))
    have hz : x = 0 := by rw [← hcx,← hb,mul_assoc,h₀,mul_zero]
    obtain ⟨w,hw,hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot H.proper
    exact hw' ((he w hw).symm.trans (by rw [hz,zero_mul]))

theorem realize_central [IsAlgClosed k] (hc : Central c) :
    Realizable (fun a ↦ T.t (c*a)) := by
  suffices h : ∀ W : Submodule k A, ∀ d : A, Central d → W = principal k d →
      Realizable (fun a ↦ T.t (d*a)) from h _ c hc rfl
  intro W
  induction W using (wellFounded_lt (α:=Submodule k A)).induction with
  | h W ih =>
    intro d hd hw
    by_cases hz : d = 0
    · simp only [hz,zero_mul,map_zero]
      exact realizable_zero
    have hn : principal k d ≠ ⊥ := by
      intro e
      have hm := self_principal k d
      rw [e,Submodule.mem_bot] at hm
      exact hz hm
    obtain ⟨V,hv,H⟩ := simple_inside (left_principal k d) hn
    obtain ⟨q,hq,he,h₁,h₂⟩ := H.central T
    obtain ⟨hD,hlt⟩ := smaller hd hv H hq he ⟨h₁,h₂⟩
    obtain ⟨m,hm⟩ := H.trace_hull T
    have ht : Realizable (fun a ↦ LinearMap.trace k V (H.act a)) :=
      ⟨V,inferInstance,inferInstance,inferInstance,H.act.toMonoidHom,fun _ ↦ rfl⟩
    have hs := ih _ (hw.symm ▸ hlt) (d-q) hD rfl
    have eq : (fun a ↦ T.t (d*a)) =
        (fun a ↦ T.t ((d-q)*a) + (m:k)*LinearMap.trace k V (H.act a)) := by
      funext a
      have hw : H.act (q*a) = H.act a :=
        LinearMap.ext fun y ↦ Subtype.ext (by
          rw [Simple.act_apply,Simple.act_apply,mul_assoc,he _ (H.invariant _ _ y.2)])
      rw [sub_mul,map_sub,← hw,← hm _ (hull_right hq a),sub_add_cancel]
    rw [eq]
    exact hs.add (ht.repeat m)

theorem Character.realize [IsAlgClosed k] (T : Character k A) : Realizable T.t := by
  simpa only [one_mul] using realize_central T
    (show Central (1:A) from ⟨one_mul _,fun _ ↦ (one_mul _).trans (mul_one _).symm⟩)

#print axioms Character.realize

end Scalar
end Attach
end BUFM.LLC
end


/- Source CGRegular.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
namespace Scalar
variable {k G : Type u} [Field k] [Group G] {t : G → k}

section
variable (t : G → k)
noncomputable def translate (x : G) : G → k := fun y ↦ t (y*x)

noncomputable def functions : Submodule k (G → k) := Submodule.span k (Set.range (translate t))

noncomputable def move (k : Type u) [Field k] (x : G) : End k (G → k) where
  toFun f y := f (y*x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem move_translate (x y : G) :
    move k x (translate t y) = translate t (x*y) :=
  funext fun g ↦ congrArg t (mul_assoc g x y)

theorem translate_mem (x : G) : translate t x ∈ functions t := Submodule.subset_span ⟨x,rfl⟩

theorem moved (x : G) : ∀ y ∈ functions t, move k x y ∈ functions t := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨z,rfl⟩ := h
    rw [move_translate]
    exact translate_mem _ _
  | zero => rw [map_zero];exact (functions t).zero_mem
  | add _ _ _ _ hu hv => rw [map_add];exact (functions t).add_mem hu hv
  | smul a _ _ hu => rw [map_smul];exact (functions t).smul_mem a hu

noncomputable def regular : G →* End k (functions t) where
  toFun x := (move k x).restrict (moved t x)
  map_one' := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact funext fun g ↦ congrArg y.val (mul_one g)
  map_mul' x y := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact funext fun g ↦ congrArg w.val (mul_assoc g x y).symm

noncomputable def v (x : G) : functions t := ⟨translate t x,translate_mem t x⟩

@[simp] theorem regular_v (x y : G) : regular t x (v t y) = v t (x*y) :=
  Subtype.ext (move_translate t _ _)

abbrev Alg := (Visible.eval (regular t)).range

noncomputable def project : MonoidAlgebra k G →ₐ[k] Alg t :=
  (Visible.eval (regular t)).rangeRestrict

theorem onto : Function.Surjective (project t) :=
  (Visible.eval (regular t)).rangeRestrict_surjective

noncomputable def atom : G →* Alg t :=
  (project t).toMonoidHom.comp (MonoidAlgebra.of k G)

@[simp] theorem atom_apply (g : G) : (atom t g).val = regular t g := MonoidAlgebra.lift_of _ _

@[simp] theorem project_of (g : G) : project t (MonoidAlgebra.of k G g) = atom t g := rfl

noncomputable def tau : Alg t →ₗ[k] k where
  toFun a := (a.val (v t 1)).val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem tau_atom (g : G) : tau t (atom t g) = t g := by
  change ((atom t g).val (v t 1)).val 1 = _
  rw [atom_apply,regular_v,mul_one]
  exact congrArg t (one_mul g)

theorem tau_project (a : MonoidAlgebra k G) : tau t (project t a) = Visible.sum t a := by
  unfold Visible.sum
  induction a using MonoidAlgebra.induction_on with
  | hM g =>
    rw [project_of,tau_atom]
    change t g = Finsupp.linearCombination k t (Finsupp.single g 1)
    rw [Finsupp.linearCombination_single,one_smul]
  | hadd _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | hsmul _ _ h => rw [map_smul,map_smul,map_smul,h]
end

end Scalar
end Attach
end BUFM.LLC
end


/- Source CGPair.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
namespace Scalar
variable {k G : Type u} [Field k] [Group G] {t : G → k}

theorem cyclic_atom (h : ∀ x y, t (x*y) = t (y*x)) (x : G) (b : Alg t) :
    tau t (atom t x * b) = tau t (b * atom t x) := by
  obtain ⟨b,rfl⟩ := onto t b
  induction b using MonoidAlgebra.induction_on with
  | hM y => rw [project_of,← map_mul,← map_mul,tau_atom,tau_atom,h]
  | hadd _ _ h₁ h₂ => rw [map_add,mul_add,add_mul,map_add,map_add,h₁,h₂]
  | hsmul _ _ ih => rw [map_smul,mul_smul_comm,smul_mul_assoc,map_smul,map_smul,ih]

theorem cyclic (h : ∀ x y, t (x*y) = t (y*x)) (a b : Alg t) :
    tau t (a*b) = tau t (b*a) := by
  obtain ⟨a,rfl⟩ := onto t a
  induction a using MonoidAlgebra.induction_on with
  | hM x => rw [project_of,cyclic_atom h]
  | hadd _ _ h₁ h₂ => rw [map_add,mul_add,add_mul,map_add,map_add,h₁,h₂]
  | hsmul _ _ ih => rw [map_smul,mul_smul_comm,smul_mul_assoc,map_smul,map_smul,ih]

theorem detect (h : ∀ x y, t (x*y) = t (y*x)) (a : Alg t)
    (ha : ∀ x : G, tau t (a*atom t x) = 0) : a = 0 := by
  have hz (x : G) : a.val (v t x) = 0 := by
    apply Subtype.ext
    funext y
    have hh := (cyclic_atom h y (a * atom t x)).trans
      (by rw [mul_assoc,← map_mul,ha] : tau t (a * atom t x * atom t y) = 0)
    change ((atom t y).val (a.val ((atom t x).val (v t 1)))).val 1 = 0 at hh
    rw [atom_apply,atom_apply,regular_v,mul_one] at hh
    change (a.val (v t x)).val (1*y) = 0 at hh
    rw [one_mul] at hh
    exact hh
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨w,hw⟩
  change a.val ⟨w,hw⟩ = 0
  induction hw using Submodule.span_induction with
  | mem w h => obtain ⟨g,rfl⟩ := h;exact hz g
  | zero => exact map_zero a.val
  | add w z hw hz h₁ h₂ =>
    change a.val (⟨w,hw⟩ + ⟨z,hz⟩) = 0
    rw [map_add,h₁,h₂,zero_add]
  | smul c w hw h₁ =>
    change a.val (c • ⟨w,hw⟩) = 0
    rw [map_smul,h₁,smul_zero]

def null (t : G → k) (a : MonoidAlgebra k G) : Prop :=
  ∀ g, Visible.sum t (a * MonoidAlgebra.of k G g) = 0

theorem null_iff (h : ∀ x y, t (x*y) = t (y*x)) (a : MonoidAlgebra k G) :
    null t a ↔ project t a = 0 := by
  unfold null
  simp only [← tau_project,map_mul,project_of]
  exact ⟨detect h _,fun he x ↦ by rw [he,zero_mul,map_zero]⟩

structure Criteria (t : G → k) (n : ℕ) : Prop where
  rank : t 1 = (n:k)
  central : ∀ x y, t (x*y) = t (y*x)
  finite : FiniteDimensional k (functions t)
  square : ∀ a, null t (a*a) → Visible.sum t a = 0
  integral : ∀ a, null t (a*a-a) → ∃ m : ℕ, Visible.sum t a = (m:k)

noncomputable def opRing {V : Type u} [AddCommGroup V] [Module k V] (r : G →* End k V) :
    Ring (Visible.eval r).range := inferInstance

noncomputable local instance algRing (t : G → k) : Ring (Alg t) := opRing (regular t)

variable {n : ℕ}
noncomputable def Criteria.character (h : Criteria t n) : Character k (Alg t) where
  t := tau t
  cyclic := cyclic h.central
  detect x hx := detect h.central _ (fun g ↦ hx _)
  square := by
    intro a
    obtain ⟨a,rfl⟩ := onto t a
    intro ha
    rw [tau_project]
    exact h.square a ((null_iff h.central _).mpr (by rw [map_mul,ha]))
  integral := by
    intro a
    obtain ⟨a,rfl⟩ := onto t a
    intro ha
    simp only [tau_project]
    exact h.integral a ((null_iff h.central _).mpr (by rw [map_sub,map_mul,ha,sub_self]))

theorem opFinite {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (r : G →* End k V) : FiniteDimensional k (Visible.eval r).range := inferInstance

theorem Criteria.exist [IsAlgClosed k] (h : Criteria t n) : Realizable (tau t) := by
  haveI := h.finite
  haveI : FiniteDimensional k (Alg t) := opFinite (regular t)
  exact h.character.realize

#print axioms Criteria.exist

end Scalar
end Attach
end BUFM.LLC
end


/- Source CGNecessary.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
namespace Scalar
variable {k G : Type u} [Field k] [Group G] {t : G → k}

variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {r : G →* Module.End k V}

theorem idempotent_natural {P : Module.End k V} (hP : P*P = P) :
    ∃ m : ℕ, LinearMap.trace k V P = (m:k) := by
  let W := LinearMap.range P
  let i := W.subtype
  let p := P.rangeRestrict
  have hp : p ∘ₗ i = (1 : End k W) := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    exact Subtype.ext (LinearMap.congr_fun hP x)
  refine ⟨finrank k W,?_⟩
  change LinearMap.trace k V (i ∘ₗ p) = _
  rw [LinearMap.trace_comp_comm',hp,LinearMap.trace_one]

theorem regular_finite (r : G →* Module.End k V) :
    FiniteDimensional k (functions (fun g ↦ LinearMap.trace k V (r g))) := by
  let f : End k V →ₗ[k] (G → k) := {
    toFun x g := LinearMap.trace k V (r g * x)
    map_add' x y := funext fun g ↦ by rw [mul_add,map_add];rfl
    map_smul' a x := funext fun g ↦ by rw [mul_smul_comm,map_smul];rfl }
  have he : functions (fun g ↦ LinearMap.trace k V (r g)) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    refine ⟨r x,funext fun g ↦ ?_⟩
    exact congrArg (LinearMap.trace k V) (map_mul r g x).symm
  exact FiniteDimensional.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)

theorem of_semisimple [CharZero k] (hr : Split r) :
    Criteria (fun g ↦ LinearMap.trace k V (r g)) (finrank k V) where
  rank := by rw [map_one,LinearMap.trace_one]
  central x y := by rw [map_mul r,map_mul r,LinearMap.trace_mul_comm]
  finite := regular_finite r
  square := by
    intro a ha
    have hh := (Visible.test_zero hr _).mp ha
    rw [map_mul] at hh
    rw [Visible.sum_eq]
    exact isNilpotent_iff_eq_zero.mp
      (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2,by rw [pow_two,hh]⟩)
  integral := by
    intro a ha
    have hh := (Visible.test_zero hr _).mp ha
    rw [map_sub,map_mul,sub_eq_zero] at hh
    exact (Visible.sum_eq r a).symm ▸ idempotent_natural hh

end Scalar
end Attach
end BUFM.LLC
end


/- Source CGMatrix.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
namespace Scalar
variable {k G : Type u} [Field k] [Group G] {t : G → k}

open SingleBlock
variable {ι : Type u} [Fintype ι] [DecidableEq ι] [CharZero k]
  {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem realize_matrices (r : G →* Module.End k V)
    (hr : ∀ g, LinearMap.trace k V (r g) = t g)
    (h : t 1 = (Fintype.card ι : k)) :
    ∃ σ : G →* GL ι k, ∀ g, (σ g).val.trace = t g := by
  have hd := (hr 1).trans h
  rw [map_one,LinearMap.trace_one] at hd
  have hj : finrank k V = finrank k (ι → k) := by
    rw [finrank_pi]
    exact Nat.cast_injective (R:=k) hd
  let e := LinearEquiv.ofFinrankEq _ _ hj
  let w := e.conjRingEquiv.toMonoidHom.comp r
  let s : G →* GL ι k :=
    Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp w.toHomUnits
  have hm : action.comp s = w := by
    apply MonoidHom.ext
    intro g
    exact congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply (w.toHomUnits g))
  refine ⟨s,fun g ↦ ?_⟩
  rw [← trace_action,hm]
  exact (LinearMap.trace_conj' (r g) e).trans (hr g)

attribute [local instance] algRing

theorem Criteria.matrices [IsAlgClosed k] (h : Criteria t (Fintype.card ι)) :
    ∃ σ : G →* GL ι k, ∀ g, (σ g).val.trace = t g := by
  obtain ⟨E,_,_,_,r,hr⟩ := h.exist
  exact realize_matrices (r.comp (atom t))
    (fun g ↦ (hr (atom t g)).trans (tau_atom t g)) h.rank

theorem criteria_iff [IsAlgClosed k] [TopologicalSpace k] [IsTopologicalRing k]
    [TopologicalSpace G] [ContinuousMul G] :
    Criteria t (Fintype.card ι) ∧ Continuous t ↔
    ∃ σ : G →* GL ι k, SingleBlock.Semisimple σ.range ∧
      (Continuous fun g ↦ (σ g).val) ∧ ∀ g, (σ g).val.trace = t g := by
  constructor
  · rintro ⟨h,hc⟩
    obtain ⟨r,hr⟩ := h.matrices
    obtain ⟨s,hs,hs',ht⟩ := continuous_realization r (by simp only [hr];exact hc)
    exact ⟨s,hs,hs',fun g ↦ (ht g).trans (hr g)⟩
  rintro ⟨s,hs,hc,ht⟩
  have h := of_semisimple (split_action hs)
  simp only [trace_action,ht,finrank_pi] at h
  exact ⟨h,by simpa only [ht] using hc.matrix_trace⟩

#print axioms criteria_iff

end Scalar
end Attach
end BUFM.LLC
end

