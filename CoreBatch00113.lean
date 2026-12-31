import CoreBatch00110
import CoreBatch00104
import CoreBatch00108
import BUFM.SmoothFixed
import BUFM.ExpandedAction
import BUFM.NormalizerMatrices
import BUFM.DiagonalGroup
import BUFM.TopSpace
import BUFM.EtaleConstants
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Polynomial.Lifts


-- Positive.SphericalLists
section




/-! # Local support of the good and diamond actions -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

variable {G : Type u} [Group G] [MulAction G A] {N K L : Subgroup G}
    {s t r : G} {V : Translates A} {U₀ : J → Translates A} {u₀ : J → G}

variable {Δ : Type u} [CommGroup Δ] [MulAction Δ X]

/-- A local factor away from the coefficient prime acting at a fixed level. -/
def AtGood (P : Level A X) (T : Translates A) : Prop :=
  ∃ (B : Type u) (_ : Group B) (_ : MulAction B A) (H : Subgroup B) (s : B),
    RightLevel P H ∧ Lists H s T

theorem AtGood.matching (h : AtGood P T) : Matched T P P := by
  obtain ⟨_,_,_,H,s,hr,h⟩ := h
  exact h.matching (steady_step H s) hr.2 hr.1

theorem separate_positive (hp : Lists N s R.positive) (hr : R.Separate G) :
    R.Disjoint := by
  have hu : ∀ T, Lists N s T → ∀ i j k l a,
      (R.good i j).move l (T.move k a) = T.move k ((R.good i j).move l a) := by
    rintro _ ⟨_,_,_,rfl⟩ i j k l a
    exact hr i j l _ a
  exact hu R.positive hp

/-- At an old place the second component of a lift need not be trivial. -/
def OffGood (R : Representatives A I) (P : Level A X)
    (Δ : Type u) [CommGroup Δ] [MulAction Δ X] : Prop :=
  ∀ d : Δ, ∃ δ : A → A, (∀ a, P.π (δ a) = d • P.π a) ∧
    ∀ i j k a, (R.good i j).move k (δ a) = δ ((R.good i j).move k a)

theorem Lists.diamonds (hp : Lists N s R.positive) (hn : P.Fixed N)
    (hd : ∀ d : Δ, P.Diagonal N s d) (hg : OffGood R P Δ) :
    R.Normalized P Δ := by
  refine ⟨fun d ↦ ?_,?_⟩
  · have H : ∀ T, Lists N s T → T.Normalized P d := by
      rintro _ ⟨_,_,C,rfl⟩
      exact normalized_translation C hn (hd d)
    exact H _ hp
  · intro d i j a
    obtain ⟨δ,hδ,h⟩ := hg d
    exact ⟨δ a,hδ a,Equiv.refl _,fun k ↦ (congrArg P.π (h i j k a)).trans (hδ _)⟩

theorem Lists.all (hp : Lists N s R.positive) (b : PositiveAt N K s) (a : RightLevel P K)
    (hg : ∀ i j, AtGood P (R.good i j)) : Effective R P :=
  ⟨hp.effective b a,fun i j ↦ (hg i j).matching⟩

end Adeles


end BUFM.Control

end
end


-- Positive.SmoothAverage
section


/-! # A fixed representative of a smooth vector modulo differences -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W I : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {r : G →* Module.End F V} {s : G →* Module.End F W}
    {f : I → V →ₗ[F] W} {v : V} {w : W}

def FixSpace (r : G →* Module.End F V) : Submodule F V where
  carrier := {v | ∀ g, r g v = v}
  zero_mem' := fun g ↦ map_zero _
  add_mem' := fun {x y} hx hy g ↦ by rw [map_add,hx,hy]
  smul_mem' := fun a x hx g ↦ by rw [map_smul,hx]

theorem average_fixed (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (h : ∀ u ∈ H, r u v = v) : total r H v ∈ FixSpace r := by
  letI := Fintype.ofFinite (G ⧸ H)
  intro g
  rw [total,LinearMap.sum_apply,map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft (g : G ⧸ H))
  intro a
  let b := (g : G ⧸ H)*a
  have hb : b.out⁻¹ * (g * a.out) ∈ H := by
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.out_eq',QuotientGroup.mk_mul,QuotientGroup.out_eq']
  have ht := congrArg (r b.out) (h _ hb)
  simpa only [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] using ht

theorem average_mod [CharZero F] (h : Smooth r) (v : V) :
    ∃ y ∈ FixSpace r, v-y ∈ differences r := by
  obtain ⟨H,hf,he⟩ := h v
  let N := H.normalCore
  letI := Fintype.ofFinite (G ⧸ N)
  let a := (Fintype.card (G ⧸ N) : F)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hv : total r N v - a • v ∈ differences r := by
    have eq : a • v = ∑ _ : G ⧸ N, v := by
      rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
    rw [total,LinearMap.sum_apply,eq,← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i.out,v,rfl⟩
  refine ⟨a⁻¹ • total r N v,(FixSpace r).smul_mem _
    (average_fixed N (fun t ht ↦ he t (H.normalCore_le ht))),?_⟩
  have hs := (differences r).neg_mem ((differences r).smul_mem a⁻¹ hv)
  rwa [smul_sub,inv_smul_smul₀ ha,neg_sub] at hs


end BUFM.Jacquet

end
end


-- Positive.FixedGenerators
section


/-! # Generators and invariants of smooth representations of a compact group -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W I : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {r : G →* Module.End F V} {s : G →* Module.End F W}
    {f : I → V →ₗ[F] W} {v : V} {w : W}

def Generated (f : I → V →ₗ[F] W) : Prop :=
  Submodule.span F {w | ∃ i v, f i v = w} = ⊤

def fixedImages (f : I → V →ₗ[F] W) (r : G →* Module.End F V) : Submodule F W :=
  Submodule.span F {w | ∃ i v, v ∈ FixSpace r ∧ f i v = w}

theorem smooth_sub (hs : Smooth s) (a : V →ₗ[F] W) (ha : Function.Injective a)
    (he : ∀ g v, a (r g v) = s g (a v)) : Smooth r := by
  intro v
  obtain ⟨H,hf,hh⟩ := hs (a v)
  exact ⟨H,hf,fun g hg ↦ ha ((he g v).trans (hh g hg))⟩

theorem smooth_generated (hr : Smooth r) (h : Generated f)
    (he : ∀ i g v, f i (r g v) = s g (f i v)) : Smooth s := by
  intro w
  have hw : w ∈ Submodule.span F {x | ∃ i v, f i v = x} := by rw [h]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,v,rfl⟩ := hx
    obtain ⟨H,hf,hh⟩ := hr v
    exact ⟨H,hf,fun g hg ↦ by rw [← he,hh g hg]⟩
  | zero => exact ⟨⊤,inferInstance,fun g _ ↦ map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨A,fa,ha⟩ := hx
    obtain ⟨B,fb,hb⟩ := hy
    exact ⟨A ⊓ B,inferInstance,fun g hg ↦ by rw [map_add,ha g hg.1,hb g hg.2]⟩
  | smul a x _ hx =>
    obtain ⟨A,fa,ha⟩ := hx
    exact ⟨A,fa,fun g hg ↦ by rw [map_smul,ha g hg]⟩

theorem maps_differences (a : V →ₗ[F] W)
    (he : ∀ g v, a (r g v) = s g (a v)) (hv : v ∈ differences r) :
    a v ∈ differences s := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,y,rfl⟩ := hx
    rw [map_sub,he]
    exact Submodule.subset_span ⟨g,a y,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem generates_fixed [CharZero F] (hr : Smooth r) (h : Generated f)
    (he : ∀ i g v, f i (r g v) = s g (f i v)) : fixedImages f r = FixSpace s := by
  have hf : fixedImages f r ≤ FixSpace s := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,v,hv,rfl⟩ g
    rw [← he,hv g]
  have ht : (⊤ : Submodule F W) ≤ fixedImages f r ⊔ differences s := by
    rw [← h]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,v,rfl⟩
    obtain ⟨y,hy,hd⟩ := average_mod hr v
    exact Submodule.mem_sup.mpr ⟨f i y,Submodule.subset_span ⟨i,y,hy,rfl⟩,
      f i (v-y),maps_differences _ (he i) hd,by rw [map_sub,add_sub_cancel]⟩
  refine le_antisymm hf ?_
  intro w hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (ht (show w ∈ (⊤ : Submodule F W) from Submodule.mem_top))
  have hx := fixed_injective (smooth_generated hr h he) hb (fun g ↦ by
    simpa only [map_add,hf ha g,add_right_inj] using hw g)
  rwa [hx,add_zero]

end BUFM.Jacquet

end
end


-- Positive.FixedCoordinates
section


/-! # Finite coordinates for fixed vectors in a subrepresentation -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W I : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {r : G →* Module.End F V} {s : G →* Module.End F W}
    {f : I → V →ₗ[F] W} {v : V} {w : W}

open Matrix
variable {Y Z : Type u} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {b : (Y → F) →ₗ[F] V} {c : (Z → F) →ₗ[F] W} {a : V →ₗ[F] W}

structure FixedChart (r : G →* Module.End F V) (b : (Y → F) →ₗ[F] V) : Prop where
  inj : Function.Injective b
  image : range b = FixSpace r

namespace FixedChart

omit [Fintype Y] [DecidableEq Y] in
theorem fixed (h : FixedChart r b) (v : Y → F) : b v ∈ FixSpace r := by
  rw [← h.image]
  exact ⟨v,rfl⟩

omit [Fintype Y] [DecidableEq Y] in
theorem onto (h : FixedChart r b) (hv : v ∈ FixSpace r) : ∃ y, b y = v := by
  rw [← h.image] at hv
  exact hv

omit [DecidableEq Z] in
theorem finite_sub (h : FixedChart s c) (ha : Function.Injective a)
    (he : ∀ g v, a (r g v) = s g (a v)) : Module.Finite F (FixSpace r) := by
  have hf : Module.Finite F (FixSpace s) := h.image ▸ Module.Finite.range c
  let p := (a.comp (FixSpace r).subtype).codRestrict (FixSpace s)
    (fun v g ↦ by change s g (a v.val) = a v.val; rw [← he,v.property g])
  exact Module.Finite.of_injective p fun x y e ↦ Subtype.ext (ha (congrArg Subtype.val e))

theorem exists_chart (h : Module.Finite F (FixSpace r)) :
    ∃ (X : Type u) (_ : Fintype X) (q : (X → F) →ₗ[F] V), FixedChart r q := by
  let X := Free.ChooseBasisIndex F (FixSpace r)
  let e := Free.chooseBasis F (FixSpace r)
  letI : Fintype X := FiniteDimensional.fintypeBasisIndex e
  let t : (X → F) ≃ₗ[F] (FixSpace r) := e.equivFun.symm
  refine ⟨X, inferInstance, (FixSpace r).subtype.comp t.toLinearMap,
    (FixSpace r).subtype_injective.comp t.injective, ?_⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (t x).property
  · intro v hv
    obtain ⟨x,hx⟩ := t.surjective ⟨v,hv⟩
    exact ⟨x,congrArg Subtype.val hx⟩

omit [Fintype Z] [DecidableEq Z] in
theorem lift_matrix (h : FixedChart s c) (p : (Y → F) →ₗ[F] W)
    (hp : ∀ v, p v ∈ FixSpace s) : ∃ A : Matrix Z Y F, ∀ v, c (A *ᵥ v) = p v := by
  let q := p.codRestrict (range c) (fun v ↦ h.image.symm ▸ hp v)
  let t := (LinearEquiv.ofInjective c h.inj).symm.toLinearMap.comp q
  refine ⟨toMatrix' t,fun v ↦ ?_⟩
  rw [← toLin'_apply,toLin'_toMatrix']
  exact LinearEquiv.ofInjective_symm_apply c (h := h.inj) (q v)

omit [Fintype Z] [DecidableEq Z] in
theorem restrict_matrix (h : FixedChart r b) (k : FixedChart s c)
    (he : ∀ g v, a (r g v) = s g (a v)) :
    ∃ P : Matrix Z Y F, ∀ v, c (P *ᵥ v) = a (b v) :=
  k.lift_matrix (a.comp b) (fun v g ↦ by
    change s g (a (b v)) = a (b v)
    rw [← he,h.fixed v g])

end FixedChart

end BUFM.Jacquet

end
end


-- Positive.SpanOnFixed
section



/-! # The matrix span on invariant subspaces -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W I : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {r : G →* Module.End F V} {s : G →* Module.End F W}
    {f : I → V →ₗ[F] W} {v : V} {w : W}

open Matrix
variable {Y Z : Type u} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {b : (Y → F) →ₗ[F] V} {c : (Z → F) →ₗ[F] W} {a : V →ₗ[F] W}

omit [Fintype Z] [DecidableEq Z] [DecidableEq Y] in
theorem FixedChart.spans [CharZero F] (h : FixedChart r b) (k : FixedChart s c)
    (hr : Smooth r) (gen : Generated f) (he : ∀ i g v, f i (r g v) = s g (f i v))
    {P : I → Matrix Z Y F} (hp : ∀ i v, c (P i *ᵥ v) = f i (b v)) : Spans P := by
  let X := Submodule.span F {v | ∃ i w, (P i).mulVec w = v}
  have hx : fixedImages f r ≤ X.map c := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,v,hv,rfl⟩
    obtain ⟨y,rfl⟩ := h.onto hv
    exact ⟨P i *ᵥ y,Submodule.subset_span ⟨i,y,rfl⟩,hp i y⟩
  rw [generates_fixed hr gen he] at hx
  refine top_unique fun v _ ↦ ?_
  obtain ⟨u,hu,heq⟩ := hx (k.fixed v)
  exact (k.inj heq) ▸ hu

omit [Fintype Z] [DecidableEq Z] [DecidableEq Y] in
theorem FixedChart.injective (h : FixedChart r b) (ha : Function.Injective a)
    {P : Matrix Z Y F} (hp : ∀ v, c (P *ᵥ v) = a (b v)) : Function.Injective P.mulVec := by
  intro u v e
  apply h.inj
  apply ha
  rw [← hp,← hp,e]

end BUFM.Jacquet

end
end


-- Positive.TranslateAverage
section


/-! # A nonzero value on every translate survives averaging -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F H W : Type u} [Field F] [Group H] [AddCommGroup W] [Module F W]
    {r : H →* Module.End F W}

theorem nonzero_average [CharZero F] (h : Smooth r)
    (f : W →ₗ[F] F) (v : W) (hv : f v ≠ 0) (he : ∀ g, f (r g v) = f v) :
    ∃ y : W, y ≠ 0 ∧ ∀ g, r g y = y := by
  obtain ⟨A,hf,hA⟩ := h v
  let N := A.normalCore
  letI := Fintype.ofFinite (H ⧸ N)
  refine ⟨total r N v,?_,average_fixed N (fun t ht ↦ hA t (A.normalCore_le ht))⟩
  intro hz
  have hh := congrArg f hz
  rw [total,LinearMap.sum_apply,map_sum,map_zero] at hh
  simp only [he,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul F,smul_eq_mul] at hh
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')) hv hh

end BUFM.Jacquet

end
end


-- Positive.PrincipalFixed
section



/-! # Nonvanishing of Iwahori invariants from an unramified inducing functional -/
noncomputable section
namespace BUFM.Control.Adeles.IwahoriFixed
open Matrix Module Jacquet
universe u v w
set_option maxHeartbeats 1200000

open TriangularLevel
variable {F k ι : Type u} [Field F] [Field k] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {N K : Subgroup (GL ι F)}
    {s : GL ι F} {π : F}


variable {W : Type u} [AddCommGroup W] [Module k W] {r : GL ι F →* Module.End k W}

/-- Evaluation at the identity in an unramified principal series. -/
structure Evaluation (O : Subring F) (s : GL ι F) (r : GL ι F →* Module.End k W) where
  f : W →ₗ[k] k
  nonzero : ∃ v, f v ≠ 0
  integral : ∀ b, UpperIntegral O b → ∀ x, f (r b x) = f x
  step : ∀ x, f x ≠ 0 → f (r s x) ≠ 0

namespace Evaluation
variable (D : Evaluation O s r)

theorem iterate (m : ℕ) {v : W} (h : D.f v ≠ 0) :
    D.f (r (s^m) v) ≠ 0 := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ',map_mul,Module.End.mul_apply]
    exact D.step _ ih

include D in
theorem fixed [CharZero k] (hl : TriangularLevel O N K) (hs : Strict O π s)
    (hr : Smooth (r.comp K.subtype))
    (hv : ∀ v : W, ∃ m, ∀ x, NearOne O π m x → r x v = v) :
    ∃ y : W, y ≠ 0 ∧ ∀ g : K, r g.val y = y := by
  obtain ⟨v,hf⟩ := D.nonzero
  obtain ⟨m,hm⟩ := hv v
  apply nonzero_average hr D.f (r (s^m) v) (D.iterate m hf)
  intro g
  obtain ⟨b,x,hg,hb,hx⟩ := split hl g
  have he : g.val * s^m = b * (s^m * ((s^m)⁻¹ * x * s^m)) := by
    rw [hg,mul_assoc,← mul_assoc (s^m),mul_inv_cancel_left]
  change D.f (r g.val (r (s^m) v)) = _
  rw [← Module.End.mul_apply,← map_mul,he,map_mul,Module.End.mul_apply,D.integral _ hb,
    map_mul,Module.End.mul_apply,hm _ (shrink hs m hx)]

end Evaluation

end BUFM.Control.Adeles.IwahoriFixed

end
end


-- Positive.CompactFixedPreimage
section


/-! # Exactness on fixed vectors for a smooth compact quotient -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct
universe u v
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 380000
variable {G F V W U : Type u} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U] {s : G →* Module.End F W}
    {r : G →* Module.End F V}

def HasFixed (r : G →* Module.End F V) : Prop :=
  ∃ x : V, x ≠ 0 ∧ ∀ g, r g x = x

theorem lift_fixed [CharZero F] (hs : Smooth r) (q : V →ₗ[F] W)
    (hq : Function.Surjective q) (he : ∀ g x, q (r g x) = s g (q x))
    (y : W) (hy : ∀ g, s g y = y) :
    ∃ x : V, q x = y ∧ ∀ g, r g x = x := by
  obtain ⟨x,hx⟩ := hq y
  obtain ⟨H,hf,hH⟩ := hs x
  let N := H.normalCore
  letI := Fintype.ofFinite (G ⧸ N)
  let a := (Fintype.card (G ⧸ N) : F)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨a⁻¹ • total r N x,?_,(FixSpace r).smul_mem _
    (average_fixed N (fun t ht ↦ hH t (H.normalCore_le ht)))⟩
  rw [map_smul,total,LinearMap.sum_apply,map_sum]
  simp only [he,hx,hy,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul F]
  exact inv_smul_smul₀ ha y

theorem fixed_preimage [CharZero F] (hs : Smooth r) (q : V →ₗ[F] W)
    (hq : Function.Surjective q) (he : ∀ g x, q (r g x) = s g (q x))
    (h : HasFixed s) : HasFixed r := by
  obtain ⟨y,hn,hy⟩ := h
  obtain ⟨x,hx,hf⟩ := lift_fixed hs q hq he y hy
  exact ⟨x,fun e ↦ hn (hx.symm.trans (e ▸ q.map_zero)),hf⟩

end BUFM.Jacquet.Parabolic

end
end


-- BUFM.ProductDeck
section



/-! # The two successive covers give a free action of the product -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u
variable {Δ D X Y O : Type u} [CommGroup Δ] [Fintype Δ] [CommGroup D] [Fintype D]
    [MulAction Δ X] [MulAction Δ Y] [MulAction D Y] [CommRing O]
    {h : Free Δ X} {k : Free Δ Y}



namespace Cover
open RegularAction IsLocalRing
variable (Q : Cover Δ D X Y) {a : Module.End O (X → O)} {b : Module.End O (Y → O)}
    {hb : Equivariant Δ b}
set_option maxHeartbeats 1300000

def both (Q : Cover Δ D X Y) : MulAction (Δ × D) Y where
  smul g y := g.1 • g.2 • y
  one_smul y := by
    change (1 : Δ) • (1 : D) • y = y
    rw [one_smul,one_smul]
  mul_smul g t y := by
    change (g.1 * t.1) • (g.2 * t.2) • y = g.1 • g.2 • t.1 • t.2 • y
    rw [mul_smul,mul_smul,Q.commute t.1]

omit [Fintype Δ] [Fintype D] in
include Q in
theorem upstairs (h : Free Δ X) : Free Δ Y := by
  intro y g d e
  change g • y = d • y at e
  apply h (Q.π y)
  change g • Q.π y = d • Q.π y
  rw [← Q.equivariant,← Q.equivariant,e]

omit [Fintype Δ] [Fintype D] in
theorem all_free (h : Free Δ X) :
    letI := Q.both
    Free (Δ × D) Y := by
  letI := Q.both
  intro y g d e
  change g.1 • g.2 • y = d.1 • d.2 • y at e
  have h₁ : g.1 = d.1 := by
    apply h (Q.π y)
    change g.1 • Q.π y = d.1 • Q.π y
    rw [← Q.invariant y g.2,← Q.equivariant,e,Q.equivariant,Q.invariant,Q.invariant]
  rw [h₁] at e
  exact Prod.ext h₁ (Q.free y (MulAction.injective d.1 e))

omit [Fintype Δ] in
theorem both_equivariant (hb : Equivariant Δ b) (r : Pair Q a b) :
    letI := Q.both
    Equivariant (Δ × D) b := by
  letI := Q.both
  intro g f
  change b (shift g.2 (fun y ↦ f (g.1 • y))) = fun y ↦ b f (g.1 • g.2 • y)
  rw [r.shift,hb]
  rfl

end Cover
end BUFM.Control

end
end


-- BUFM.RegularChoice
section



/-! # Choosing the regular basis without any freeness hypothesis on the projected module -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u
variable {Δ D X Y O : Type u} [CommGroup Δ] [Fintype Δ] [CommGroup D] [Fintype D]
    [MulAction Δ X] [MulAction Δ Y] [MulAction D Y] [CommRing O]
    {h : Free Δ X} {k : Free Δ Y}



namespace Cover
open RegularAction IsLocalRing
variable (Q : Cover Δ D X Y) {a : Module.End O (X → O)} {b : Module.End O (Y → O)}
    {hb : Equivariant Δ b}
set_option maxHeartbeats 1300000

variable {p : ℕ} [Fact p.Prime]

omit [Fintype Δ] [Fintype D] [Fact p.Prime] in
theorem power_product (hd : ∀ d : Δ, ∃ n : ℕ, d^(p^n) = 1)
    (he : ∀ d : D, ∃ n : ℕ, d^(p^n) = 1) (g : Δ × D) :
    ∃ n : ℕ, g^(p^n) = 1 := by
  obtain ⟨n,hn⟩ := hd g.1
  obtain ⟨m,hm⟩ := he g.2
  refine ⟨n+m,Prod.ext ?_ ?_⟩
  · change g.1^(p^(n+m)) = 1
    rw [pow_add,pow_mul,hn,one_pow]
  · change g.2^(p^(n+m)) = 1
    rw [add_comm,pow_add,pow_mul,hm,one_pow]

omit [Fact p.Prime] in
theorem power_diagonal {α : Type u} {a : ℕ} (g : Diagonal.GroupOf α (p^a)) :
    ∃ n : ℕ, g^(p^n) = 1 := by
  refine ⟨a,?_⟩
  funext i
  rw [Pi.pow_apply,Pi.one_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

variable [IsLocalRing O] [CharP (ResidueField O) p] [Finite Y]

theorem regular_choice (h : Free Δ X) (hb : Equivariant Δ b) (r : Pair Q a b)
    (hd : ∀ d : Δ, ∃ n : ℕ, d^(p^n) = 1) (he : ∀ d : D, ∃ n : ℕ, d^(p^n) = 1) :
    ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U)
      (B : Basis (D × U) (MonoidAlgebra O Δ) (factor (Q.upstairs h) hb)),
      Regular (Q.onFactor (Q.upstairs h) hb) B := by
  classical
  letI := Q.both
  let h₀ : Free (Δ × D) Y := Q.all_free h
  let h₁ : Equivariant (Δ × D) b := Q.both_equivariant hb r
  obtain ⟨hf,hl⟩ := factor_free h₀ h₁ r.second (power_product hd he)
  let B := Module.Free.chooseBasis (MonoidAlgebra O (Δ × D)) (factor h₀ h₁)
  refine ⟨_,inferInstance,inferInstance,_,translated_regular B ?_ Q (Q.upstairs h) hb r.second⟩
  exact fun _ _ _ ↦ rfl

end Cover
end BUFM.Control

end
end


-- BUFM.TopParameter
section


/-! # Good-place eigenvalues on each localized summand -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}

variable (H : Regular (Q.onFactor k hb) B) (r : Pair Q d b)
    (h : Free (Factors ιw Ω p a) X) (hd : Equivariant (Factors ιw Ω p a) d)
    (q : Position F (WeylGroup J ι)) (e : Idempotent c) (z : Z)
    (B₁ : Basis κ (Full ιw Ω O p a) (factor m hc)) (ρ : E → G →* Matrix ι ι K)
    (o : Operators r C t r₁ w V) (s : Flags r t r₁ q c)


open Spherical
variable {g : G} {q₀ : ℕ} {u : Oˣ} {φ : ℕ → commuting (Factors ιw Ω p a) b} {α₁ : E → ℕ → K}

theorem good
    (he : ∀ i n x, V i (push b (φ n).val x) = α₁ i n • V i x)
    (hs : ∀ i, Parameter q₀ (ρ i g) (α₁ i) (algebraMap O K u.val)) :
    (top H r h hd q e z B₁ ρ o s).Good g q₀ (Units.map (constants ιw Ω O p a).toMonoidHom u)
      (fun n ↦ commuting.coordinates k hb r.second B (φ n)) α₁ := by
  refine ⟨fun i n ↦ operator_value (hu := (commuting.mem.mp (φ n).property).1)
    B (o.transforms i) (o.scalar i) (he i n),fun i ↦ ?_⟩
  change Parameter q₀ (ρ i g) (α₁ i) (w i (algebraMap O (Full ιw Ω O p a) u.val))
  rw [o.scalar]
  exact hs i


end Cover
end BUFM.Control

end
end


-- BUFM.RawComparison
section


/-! # Comparing the first spherical operator with the fixed bottom basis -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}

variable (H : Regular (Q.onFactor k hb) B) (r : Pair Q d b)
    (h : Free (Factors ιw Ω p a) X) (hd : Equivariant (Factors ιw Ω p a) d)
    (q : Position F (WeylGroup J ι)) (e : Idempotent c) (z : Z)
    (B₁ : Basis κ (Full ιw Ω O p a) (factor m hc)) (ρ : E → G →* Matrix ι ι K)
    (o : Operators r C t r₁ w V) (s : Flags r t r₁ q c)

open Spherical
variable {g : G} {q₀ : ℕ} {u : Oˣ} {φ : ℕ → commuting (Factors ιw Ω p a) b} {α₁ : E → ℕ → K}


variable {A L₀ : Type u} [CommGroup A] [MulAction A L] [MulAction A L₀]
    {R : Cover A (Factors ιw Ω p a) L₀ L} {c₀ : Module.End O (L₀ → O)} (s₀ : Pair R c₀ c)
    {B₀ : Basis κ O (LinearMap.range c₀)}
    (B₂ : Basis κ (Full ιw Ω O p a) (factor R.free hc))
    (hB : ∀ i, (R.weights s₀ hc).s (B₂ i) = B₀ i)
    {v : Module.End O (X → O)} {y : Module.End O (L → O)} {y₀ : Module.End O (L₀ → O)}

include hB s₀ in
theorem comparison
    (he : ∀ i n x, V i (push b (φ n).val x) = α₁ i n • V i x)
    (hs : ∀ i, Parameter q₀ (ρ i g) (α₁ i) (algebraMap O K u.val))
    (hv : Equivariant (Factors ιw Ω p a) v) (hy : Equivariant (Factors ιw Ω p a) y)
    (h₀ : Linked Q d v b (φ 1).val)
    (ho : ∀ x, c (y x) = y (c x)) (hp : ∀ x, v (F.pull x) = F.pull (y x))
    (el : ∀ x, c₀ (y₀ x) = y₀ (c₀ x))
    (ep : ∀ x, y (R.fibres.pull x) = R.fibres.pull (y₀ x)) :
    (top H r h hd q s₀.second z B₂ ρ o s).Comparison g q₀
      (u.val • toMatrix B₀ B₀ (push c₀ y₀)) :=
  ⟨_,_,_,good H r h hd q s₀.second z B₂ ρ o s he hs,
    (transfer H r s₀ hB h hd (commuting.mem.mp (φ 1).property).1 hv hy
      h₀ s.pull ho hp el ep).scale u.val⟩


end Cover
end BUFM.Control

end
end


-- Positive.SimpleHensel
section




/-! # Lifting the root of a monic polynomial with separable reduction -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R T : Type u} [CommRing R] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

variable [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]

theorem simple_root (a : R →+* T) (hm : f.Monic)
    (hs : (f.map ((residue T).comp a)).Separable)
    {x : ResidueField T} (hr : f.eval₂ ((residue T).comp a) x = 0) :
    ∃ z : T, f.eval₂ a z = 0 ∧ residue T z = x := by
  obtain ⟨b,rfl⟩ := residue_surjective x
  have h0 : (f.map a).eval b ∈ maximalIdeal T := by
    rw [← residue_eq_zero_iff,eval_map,hom_eval₂,hr]
  have hd : IsUnit ((Ideal.Quotient.mk (maximalIdeal T)) ((derivative (f.map a)).eval b)) := by
    change IsUnit (residue T _)
    rw [derivative_map,eval_map,hom_eval₂]
    apply isUnit_iff_ne_zero.mpr
    rw [← map_map] at hs
    have hx : ((f.map a).map (residue T)).eval₂ (RingHom.id _) (residue T b) = 0 := by
      rw [eval₂_map, RingHom.id_comp,eval₂_map,hr]
    have he := hs.eval₂_derivative_ne_zero _ hx
    rwa [derivative_map,derivative_map,eval₂_map,RingHom.id_comp,eval₂_map] at he
  obtain ⟨z,hz,hz'⟩ := HenselianRing.is_henselian (I:=maximalIdeal T) _ (hm.map a) b h0 hd
  exact ⟨z,(eval_map a z).symm.trans hz,sub_eq_zero.mp (by
    rw [← map_sub,residue_eq_zero_iff]; exact hz')⟩

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.LiftMonogenic
section


/-! # Lifting the structure homomorphism of a monogenic algebra -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R T : Type u} [CommRing R] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]


theorem ext_on_root (φ ψ : AdjoinRoot f →+* T)
    (hc : φ.comp (AdjoinRoot.of f) = ψ.comp (AdjoinRoot.of f))
    (hx : φ (AdjoinRoot.root f) = ψ (AdjoinRoot.root f)) : φ = ψ := by
  have h : φ.comp (AdjoinRoot.mk f) = ψ.comp (AdjoinRoot.mk f) :=
    Polynomial.ringHom_ext (fun t ↦ DFunLike.congr_fun hc t) hx
  exact RingHom.ext (fun t ↦ by
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective t
    exact DFunLike.congr_fun h p)

theorem lift_monic (hm : f.Monic)
    (hs : ∀ {L : Type u} [Field L] [Finite L] (a : R →+* L), (f.map a).Separable) :
    LiftConstants (AdjoinRoot.of f) := by
  intro T _ _ _ _ _ a w hw
  have hr : f.eval₂ ((residue T).comp a) (w (AdjoinRoot.root f)) = 0 := by
    rw [← hw,← hom_eval₂,AdjoinRoot.eval₂_root,map_zero]
  obtain ⟨z,hz,hz'⟩ := simple_root a hm (hs _) hr
  refine ⟨AdjoinRoot.lift a z hz,AdjoinRoot.lift_comp_of hz,ext_on_root _ _ ?_ ?_⟩
  · rw [RingHom.comp_assoc,AdjoinRoot.lift_comp_of,hw]
  · rw [RingHom.comp_apply,AdjoinRoot.lift_root,hz']

theorem lift_reduction [IsLocalRing R] (hm : f.Monic) (hs : (f.map (residue R)).Separable) :
    LiftConstants (AdjoinRoot.of f) := by
  apply lift_monic hm
  intro L _ _ b
  haveI : Finite (ResidueField L) := Finite.of_surjective (residue L) residue_surjective
  haveI := Series.toward_finite b
  have he := hs.map (f:=ResidueField.lift b)
  rwa [map_map,ResidueField.lift_comp_residue] at he

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.ReductionPolynomial
section


/-! # Reduction of a monogenic algebra modulo the kernel of a scalar quotient -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R T : Type u} [CommRing R] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

theorem mk_mem {s : R →+* E} (h : Function.Surjective s) (g : R[X])
    (hg : f.map s ∣ g.map s) :
    AdjoinRoot.mk f g ∈ Ideal.map (AdjoinRoot.of f) (RingHom.ker s) := by
  let I := Ideal.map (AdjoinRoot.of f) (RingHom.ker s)
  let q := Ideal.Quotient.mk I
  let b := q.comp (AdjoinRoot.of f)
  have hb : RingHom.ker s ≤ RingHom.ker b := fun x hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (AdjoinRoot.of f) hx)
  let a := s.liftOfSurjective h ⟨b,hb⟩
  have ha : a.comp s = b :=
    congrArg Subtype.val ((s.liftOfSurjective h).symm_apply_apply ⟨b,hb⟩)
  have he (l : R[X]) : (l.map s).eval₂ a (q (AdjoinRoot.root f)) = q (AdjoinRoot.mk f l) := by
    rw [eval₂_map,ha,← AdjoinRoot.aeval_eq,aeval_def,hom_eval₂]
    rfl
  have hv := eval₂_dvd a (q (AdjoinRoot.root f)) hg
  rw [he,he,AdjoinRoot.mk_self,map_zero,zero_dvd_iff] at hv
  exact Ideal.Quotient.eq_zero_iff_mem.mp hv

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.QuotientPrimitive
section




/-! # Prescribing both the finite residue extension and its kernel -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R T : Type u} [CommRing R] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]


variable [Algebra E F] {s : R →+* E}

theorem primitive_quotient (pb : PowerBasis E F) (h : Function.Surjective s)
    (hf : f.map s = minpoly E pb.gen) :
    ∃ q : AdjoinRoot f →+* F, Function.Surjective q ∧
      q.comp (AdjoinRoot.of f) = (algebraMap E F).comp s ∧
      RingHom.ker q = Ideal.map (AdjoinRoot.of f) (RingHom.ker s) := by
  have he (g : R[X]) : g.eval₂ ((algebraMap E F).comp s) pb.gen = aeval pb.gen (g.map s) := by
    rw [aeval_def,eval₂_map]
  have hz : f.eval₂ ((algebraMap E F).comp s) pb.gen = 0 := by
    rw [he,hf,minpoly.aeval]
  let q := AdjoinRoot.lift _ _ hz
  refine ⟨q,?_,AdjoinRoot.lift_comp_of hz,le_antisymm ?_ ?_⟩
  · intro y
    obtain ⟨g,_,rfl⟩ := pb.exists_eq_aeval y
    obtain ⟨l,rfl⟩ := map_surjective s h g
    exact ⟨AdjoinRoot.mk f l,(AdjoinRoot.lift_mk hz l).trans (he l)⟩
  · intro y hy
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective y
    rw [RingHom.mem_ker,show q = _ from rfl,AdjoinRoot.lift_mk,he] at hy
    exact mk_mem h g (hf.symm ▸ minpoly.dvd E pb.gen hy)
  · apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    change q (AdjoinRoot.of f y) = 0
    change s y = 0 at hy
    rw [show q = _ from rfl,AdjoinRoot.lift_of,RingHom.comp_apply,hy,map_zero]

end BUFM.Geometry.EtaleConstruction

end
end
