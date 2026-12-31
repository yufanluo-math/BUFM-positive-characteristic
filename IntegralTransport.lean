import Lean
import Verify
import BasedCuts






/-! # Integral Betti rotation and analytic reduction at every level -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}

namespace Rotation
variable {u₀ : ℂ} {L A' B' L' : Set ℂ} {I : Type v} {X : Type w}

def Matches (u₀ : ℂ) (A A' : Set ℂ) : Prop := ∀ z : ℂ, u₀ * z ∈ A' ↔ z ∈ A

def preimage (hu : u₀ ≠ 0) (e : Matches u₀ A A') (a : A') : A :=
  ⟨a.val / u₀, (e _).mp (by rw [mul_div_cancel₀ _ hu]; exact a.prop)⟩

variable (f : Y → Y) (hf : Continuous f) (hp : ∀ y, (p (f y)).val = u₀ * (p y).val)
  (hu : u₀ ≠ 0)
def move (e : Matches u₀ A A') (s : Sheet p A) : Sheet p A' where
  f := ⟨f ∘ s.f ∘ preimage hu e,
    hf.comp (s.f.continuous.comp ((continuous_subtype_val.div_const u₀).subtype_mk _))⟩
  over a := by
    change (p (f (s.f (preimage hu e a)))).val = a.val
    rw [hp,s.over,preimage,mul_div_cancel₀ _ hu]

theorem moved (e : Matches u₀ A A') (s : Sheet p A) {a : A} {b : A'}
    (he : u₀ * a.val = b.val) :
    (move f hf hp hu e s).f b = f (s.f a) := by
  have t : preimage hu e b = a := Subtype.ext (by
    change b.val / u₀ = a.val
    rw [← he,mul_div_cancel_left₀ _ hu])
  change f (s.f (preimage hu e b)) = _
  rw [t]

theorem move_meet (e : Matches u₀ A A') (e' : Matches u₀ B B') (el : Matches u₀ L L')
    {s : Sheet p A} {t : Sheet p B} (hm : Meet s t L) :
    Meet (move f hf hp hu e s) (move f hf hp hu e' t) L' := by
  obtain ⟨a,b,ha,hb⟩ := hm
  refine ⟨⟨_,(e _).mpr a.prop⟩,⟨_,(e' _).mpr b.prop⟩,(el _).mpr ha,?_⟩
  rw [moved f hf hp hu e s (a:=a) rfl,moved f hf hp hu e' t (a:=b) rfl,hb]

include hf hp hu in
theorem at_cut (D : Cuts S I) (hc : IsCoveringMap p) (b : X ≃ Cuts.Fibre p 0)
    (i j : I) (h₁ : Matches u₀ D.central D.central)
    (h₂ : Matches u₀ (D.outer i) (D.outer j))
    (h₃ : Matches u₀ (D.lower i) (D.lower j))
    (h₄ : Matches u₀ (D.upper i) (D.upper j))
    (a : X → X) (ha : ∀ x, f (b x).val = (b (a x)).val)
    (x : X) : D.meridian hc b j (a x) = a (D.meridian hc b i x) := by
  have hm (y : X) : D.mark hc b (a y) = move f hf hp hu h₁ (D.mark hc b y) := by
    apply Sheet.unique hc D.main (a:=⟨0,D.base⟩) (b:=⟨0,D.base⟩)
    rw [moved f hf hp hu h₁ _ (a:=⟨0,D.base⟩) (mul_zero _)]
    rw [Cuts.at_origin,Cuts.at_origin,ha]
  obtain ⟨t,hl,hr⟩ := (D.meridian_iff hc b i x _).mp rfl
  rw [D.meridian_iff,hm,hm]
  exact ⟨move f hf hp hu h₂ t,move_meet f hf hp hu h₁ h₂ h₃ hl,
    move_meet f hf hp hu h₁ h₂ h₄ hr⟩

end Rotation
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v w
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
namespace Compass
open Analytic.Radial Analytic.Rotation
variable {m : ℕ} [NeZero m] {k : ZMod m}

def rotate (k : ZMod m) : Equiv.Perm (RootIndex.{u} m) where
  toFun i := ⟨k + i.down⟩
  invFun i := ⟨i.down-k⟩
  left_inv _ := ULift.ext _ _ (add_sub_cancel_left _ _)
  right_inv _ := ULift.ext _ _ (add_sub_cancel _ _)

theorem ratio (k : ZMod m) (i : RootIndex.{u} m) (z : ℂ) :
    ray.{u} m ⟨k⟩ * z / ray m (rotate k i) = z / ray m i := by
  have e : ray m (rotate k i) = ray.{u} m ⟨k⟩ * ray m i := compose k i.down
  rw [e,mul_div_mul_left _ _ ((separated m).nz _)]

theorem slit_rotate (k : ZMod m) :
    Matches (ray.{u} m ⟨k⟩) (slit (ray.{u} m)) (slit (ray.{u} m)) := by
  intro z
  constructor
  · intro h i
    simpa only [ratio] using h (rotate k i)
  · intro h j
    obtain ⟨i,rfl⟩ := (rotate k).surjective j
    simpa only [ratio] using h i

theorem cone_rotate (k : ZMod m) (i : RootIndex.{u} m) :
    Matches (ray.{u} m ⟨k⟩) (cone (ray m) i) (cone (ray m) (rotate k i)) := by
  intro z
  constructor
  · rintro ⟨h,e⟩
    refine ⟨by rwa [ratio] at h,fun j ↦ ?_⟩
    have t := e ⟨rotate k j.val,fun he ↦ j.prop ((rotate k).injective he)⟩
    simpa only [ratio] using t
  · rintro ⟨h,e⟩
    refine ⟨by rwa [ratio],?_⟩
    rintro ⟨j,hj⟩
    obtain ⟨v,rfl⟩ := (rotate k).surjective j
    simpa only [ratio] using e ⟨v,fun he ↦ hj (congrArg (rotate k) he)⟩

abbrev Plane (m : ℕ) := ↥((Set.range (ray.{u} m))ᶜ)

theorem intertwine {Y : Type u} [TopologicalSpace Y] {X : Type u}
    {p : Y → Plane.{u} m} (hp : IsCoveringMap p) (b : X ≃ Cuts.Fibre p 0)
    (f : Y → Y) (hf : Continuous f) (k : ZMod m)
    (over : ∀ y, (p (f y)).val = ray.{u} m ⟨k⟩ * (p y).val)
    (a : X → X) (ha : ∀ x, f (b x).val = (b (a x)).val) (i : RootIndex.{u} m) (x : X) :
    (separated m).cuts.meridian hp b (rotate k i) (a x) =
      a ((separated m).cuts.meridian hp b i x) := by
  refine at_cut f hf over ((separated m).nz _) _ hp b i _ (slit_rotate k)
    (cone_rotate k i) ?_ ?_ a ha x
  · intro z
    exact and_congr (cone_rotate k i z) (by
      change (_ / ray m (rotate k i)).im < 0 ↔ _
      rw [ratio]; rfl)
  · intro z
    exact and_congr (cone_rotate k i z) (by
      change 0 < (_ / ray m (rotate k i)).im ↔ _
      rw [ratio]; rfl)

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v w
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
namespace Compass
open Analytic.Radial Analytic.Rotation
variable {m : ℕ} [NeZero m] {k : ZMod m}
open Matrix
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- The covering space of the integral cohomology local system, with a
basis of its stalk at zero. -/
structure Integral (m : ℕ) [NeZero m] (W : Type u) where
  Y : Type u
  [space : TopologicalSpace Y]
  p : Y → Plane.{u} m
  cover : IsCoveringMap p
  base : (W → ℤ) ≃ Cuts.Fibre p 0

attribute [instance] Integral.space
namespace Integral
variable (V : Integral m W)

def turn (k : ZMod m) : Equiv.Perm (W → ℤ) :=
  (separated m).cuts.meridian V.cover V.base ⟨k⟩

def Acts (B : ZMod m → Matrix W W ℤ) : Prop :=
  ∀ k v, V.turn k v = B k *ᵥ v

def Rotates (D : Matrix W W ℤ) : Prop :=
  ∃ f : V.Y → V.Y, Continuous f ∧
    (∀ y, (V.p (f y)).val = unit m * (V.p y).val) ∧
    ∀ v, f (V.base v).val = (V.base (D *ᵥ v)).val

variable {V} {D C : Matrix W W ℤ}
omit [DecidableEq W] in
theorem Rotates.step (h : V.Rotates D) (k : ZMod m) (v : W → ℤ) :
    V.turn (1+k) (D *ᵥ v) = D *ᵥ V.turn k v := by
  obtain ⟨f,hf,e,ha⟩ := h
  have h₁ : ray.{u} m ⟨1⟩ = unit m := by
    simpa only [zero_add,ray,ZMod.val_zero,pow_zero,div_one] using next.{u} m 0
  rw [← h₁] at e
  exact intertwine V.cover V.base f hf 1 e _ ha ⟨k⟩ v

theorem Rotates.iterate (h : V.Rotates D) (n : ℕ) (v : W → ℤ) :
    V.turn n (D ^ n *ᵥ v) = D ^ n *ᵥ V.turn 0 v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_comm,pow_succ',← mulVec_mulVec,h.step,ih,mulVec_mulVec]
end Integral

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v w
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
namespace Compass
open Analytic.Radial Analytic.Rotation
variable {m : ℕ} [NeZero m] {k : ZMod m}
open Matrix
variable {W : Type u} [Fintype W] [DecidableEq W]
namespace Integral
variable {V : Integral m W} {D C : Matrix W W ℤ}

theorem cyclic_inverse {G : Type v} [Monoid G] (A : G) (h : A ^ m = 1) (i : ZMod m) :
    A ^ i.val * A ^ (-i).val = 1 := by
  have e : (i.val + (-i).val) % m = 0 := by
    rw [← ZMod.val_add,add_neg_cancel,ZMod.val_zero]
  rw [← pow_add,← Nat.mod_add_div (i.val + (-i).val) m,e,zero_add,pow_mul,h,one_pow]

theorem Rotates.all (h : V.Rotates D) (period : D ^ m = 1)
    (hc : ∀ v, V.turn 0 v = C *ᵥ v) :
    V.Acts (fun i ↦ D ^ i.val * C * D ^ (-i).val) := by
  intro i v
  have e := h.iterate i.val (D ^ (-i).val *ᵥ v)
  rw [ZMod.natCast_zmod_val,mulVec_mulVec,cyclic_inverse D period,one_mulVec,
    hc,mulVec_mulVec,mulVec_mulVec] at e
  exact e

theorem Rotates.orbit (h : V.Rotates D) (E : Matrix W W ℤ) (he : D * E = 1)
    {b : ZMod m → Matrix W W ℤ} (hb : V.Acts b) (i : ZMod m) :
    b i = D ^ i.val * b 0 * E ^ i.val := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have hpow (n : ℕ) : D ^ n * E ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ D,pow_succ' E,← Matrix.mul_assoc,
        Matrix.mul_assoc (D ^ n),he,mul_one,ih]
  have e := h.iterate i.val (E ^ i.val *ᵥ (Pi.single j 1))
  rw [ZMod.natCast_zmod_val,mulVec_mulVec,hpow,one_mulVec,hb,hb,
    mulVec_mulVec,mulVec_mulVec] at e
  exact e
end Integral

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Compass
open Analytic.Radial Real
open scoped ComplexConjugate

variable {b : AlgebraicClosure K →+* ℂ} {B : CoverOn (chosen K m)}
    (P : PointedLine K m) (s : AnalyticAt b m) (h : 2 < m)

open Matrix
namespace Integral
variable {W : Type u} [Fintype W] [DecidableEq W] (V : Integral m W)
    {n : ℕ} [NeZero n]

def red (n : ℕ) (v : W → ℤ) : W → ZMod n := fun w ↦ v w

omit [Fintype W] [DecidableEq W] in
theorem red_onto (x : W → ZMod n) : ∃ v, red n v = x := by
  refine ⟨fun i ↦ (x i).val,funext fun i ↦ ?_⟩
  simp [red,ZMod.natCast_zmod_val]

omit [NeZero n] in
theorem red_matrix (M : Matrix W W ℤ) (v : W → ℤ) :
    red n (M *ᵥ v) = (Int.castRingHom (ZMod n)).mapMatrix M *ᵥ red n v := by
  ext i
  simp [red,Matrix.mulVec,dotProduct]

/-- Comparison at one finite level. The only prescribed value is on
the algebraic fibre at zero. -/
def Compares (j : (W → ZMod n) ≃ B.atZero) : Prop :=
  ∃ f : V.Y → Point (standard P s h).b B, Continuous f ∧
    (∀ y, (f y).coord = (V.p y).val) ∧
    ∀ (v : W → ℤ) a, (f (V.base v).val).value a = b (j (red n v) a)

variable {V s h P} {j : (W → ZMod n) ≃ B.atZero}
    {M : ZMod m → Matrix W W ℤ}

theorem Compares.circles (e : Compares P s h V j) (hm : V.Acts M)
    (i : ZMod m) (v : W → ZMod n) :
    P.identify ((standard P s h).realize.circles P i).val • P.paths.fromZero B (j v) =
      P.paths.fromZero B (j ((Int.castRingHom (ZMod n)).mapMatrix (M i) *ᵥ v)) := by
  obtain ⟨f,hf,ho,h₀⟩ := e
  let H := standard P s h
  let a (w : W → ℤ) := P.paths.fromZero B (j (red n w))
  have he (w : W → ℤ) : f (V.base w).val = (H.origin B (a w)).val := by
    apply Point.ext
    intro t
    rw [h₀,show (H.origin B (a w)).val.value t = _ from positioned P s h B (a w) t]
    exact congrArg (fun x ↦ b (x t)) ((P.paths.zero.atPoint B).apply_symm_apply (j (red n w))).symm
  have over (y) : Point.project (B:=B) H.roots (f y) = V.p y := Subtype.ext (ho y)
  obtain ⟨w,rfl⟩ := red_onto v
  have e₀ : P.identify (H.realize.circles P i).val = H.realize.loop ⟨i⟩ :=
    P.identify.apply_symm_apply _
  have t : H.realize.act ⟨i⟩ B (a w) = a (V.turn i w) :=
    Cuts.transport (separated m).cuts V.cover (H.covers B)
      ((Equiv.ulift : ULift.{u+1} (W → ℤ) ≃ _).trans V.base) (H.origin B)
      f hf over (fun x ↦ a x.down) (fun x ↦ he x.down) ⟨i⟩ ⟨w⟩
  rw [e₀,← red_matrix,← hm]
  exact t
end Integral

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

/-- One integral cover and a map on the associated analytic spaces.
The algebraic labelling belongs to the fibre at parameter zero. -/
structure ReductionMap (P : PointedLine L m) (g₀ : Compass.AnalyticAt β m) (h : 2 < m)
    (X : Compass.Integral m W) (p : ℕ) [Fact p.Prime] (a : ℕ) where
  V : Type u
  [ring : CommRing V]
  [alg : Algebra (OpenLine.Base (OK L) m p) V]
  [finite : Module.Finite (OpenLine.Base (OK L) m p) V]
  [flat : Module.Flat (OpenLine.Base (OK L) m p) V]
  [etale : Algebra.Etale (OpenLine.Base (OK L) m p) V]
  zero : (W → ZMod (p^a)) ≃ (GroundLine.changeBase p (chosen L m) V).atZero
  reduction : Compass.Integral.Compares P g₀ h X zero

attribute [instance] ReductionMap.ring ReductionMap.alg ReductionMap.finite ReductionMap.flat ReductionMap.etale

namespace ReductionMap
variable (Y : ReductionMap P g₀ h V p a)

def generic := Y.zero.trans (P.paths.fromZero (GroundLine.changeBase p (chosen L m) Y.V))

abbrev perm := (permutations P Y.generic).comp P.sections.zero
def columns (g : GK L) := Recovered.columns (Y.perm g)
def linear (g : GK L) : Prop := ∀ v, Y.perm g v = Y.columns g *ᵥ v

def tested
    (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ) : Prop :=
  (∀ g, FrobTest D g → Y.linear g) ∧
    Y.columns D.τ = (Int.castRingHom (ZMod (p^a))).mapMatrix D.betti ∧
    ∀ z : Frobenius L, z.v ∉ D.exceptional → z.φ⁻¹ ∈ D.U → ∀ t,
      let A := (Int.castRingHom (ZMod (p^a))).mapMatrix (r t)
      Commute (Y.columns z.φ⁻¹) A ∧ (Y.columns z.φ⁻¹ * A).trace = (D.values z t : ZMod (p^a))

def asLabelled (hv : V.Acts M) :
    Labelled P ((Compass.standard P g₀ h).realize.circles P) M p a where
  V := Y.V
  j := Y.generic
  circle := Y.reduction.circles hv

end ReductionMap

def ComplexRead (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (g₀ : Compass.AnalyticAt β m) (h : 2 < m) (V : Compass.Integral m W)
    (g : P.Γ) (A : Matrix W W ℤ_[p]) : Prop :=
  ∀ a, 0 < a → ∃ Y : ReductionMap P g₀ h V p a, Y.tested D r ∧
    ∀ v, P.identify g • Y.generic v = Y.generic (truncation p a A *ᵥ v)

def ComplexFibre (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (g₀ : Compass.AnalyticAt β m) (h : 2 < m) (V : Compass.Integral m W)
    (s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop) (J : Matrix W W ℤ)
    (q : GK L → ℤ_[p]) : Prop :=
  ∀ a, 0 < a → ∃ Y : ReductionMap P g₀ h V p a, Y.tested D r ∧
    ∀ g, FrobTest D g → atElement s J q g (Y.columns g)

def ComplexTest (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (g₀ : Compass.AnalyticAt β m) (h : 2 < m) (V : Compass.Integral m W)
    {F : Type u} [Field F] [NumberField F] (y : GK F →* P.Γ)
    (f : (GK F →* Matrix W W ℤ_[p]) → Prop) : Prop :=
  ∃ ρ : GK F →* Matrix W W ℤ_[p], (∀ i j, Continuous fun g ↦ ρ g i j) ∧
    (∃ S : Set (Place F), S.Finite ∧ ∀ z : Frobenius F, z.v ∉ S →
      ComplexRead D r P g₀ h V (y z.φ⁻¹) (ρ z.φ⁻¹)) ∧ f ρ

omit [Fintype α] [NeZero n] in
theorem ComplexRead.observed (hv : V.Acts M) {g : P.Γ} {A : Matrix W W ℤ_[p]}
    (e : ComplexRead D r P g₀ h V g A) :
    ObservedRead D r P ((Compass.standard P g₀ h).realize.circles P) M g A := by
  intro b hb
  obtain ⟨Y,hY,hj⟩ := e b hb
  exact ⟨Y.asLabelled hv,hY,hj⟩

omit [Fintype α] [NeZero n] in
theorem ComplexFibre.observed (hv : V.Acts M) {s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop}
    {J : Matrix W W ℤ} {q : GK L → ℤ_[p]} (e : ComplexFibre D r P g₀ h V s J q) :
    ObservedFibre D r P ((Compass.standard P g₀ h).realize.circles P) M s J q := by
  intro b hb
  obtain ⟨Y,hY,hj⟩ := e b hb
  exact ⟨Y.asLabelled hv,hY,hj⟩

omit [Fintype α] [NeZero n] in
theorem ComplexTest.observed (hv : V.Acts M) {F : Type u} [Field F] [NumberField F]
    {y : GK F →* P.Γ} {f : (GK F →* Matrix W W ℤ_[p]) → Prop}
    (e : ComplexTest D r P g₀ h V y f) :
    PointTest D r P ((Compass.standard P g₀ h).realize.circles P) M y f := by
  obtain ⟨t,c,⟨S,hS,hu⟩,hf⟩ := e
  exact ⟨t,c,⟨S,hS,fun z hz ↦ (hu z hz).observed hv⟩,hf⟩

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

def OddIntegralFibre (C : PointedLine L D.m) (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ} (s₁ : Compass.AnalyticAt β D.m)
    (X : Compass.Integral D.m O.W)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) : Prop :=
  ComplexFibre V O.a C s₁ (slot_dimension D) X
    (fun g A B ↦ ∃ z b : Slots (labels D e) → rootsOfUnity D.m N,
      (∀ i, actOn g (Q.subfield (z i).val.val) = Q.subfield (b i).val.val) ∧
        O.a z = A ∧ O.a b = B) O.J.val (fun g ↦ ((epsilon L p g) ^ ((2:ℤ)-D.m)).val)

def OddIntegralZero (C : PointedLine L D.m) (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ} (s₁ : Compass.AnalyticAt β D.m)
    (X : Compass.Integral D.m O.W)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) : Prop :=
  ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m, ∃ A,
    ComplexRead V O.a C s₁ (slot_dimension D) X (C.sections.zero (Q.emb z.φ⁻¹)) A ∧
    O.zeroAt (p:=p) A hv

def OddIntegralMoving (C : PointedLine L D.m) (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ} (s₁ : Compass.AnalyticAt β D.m)
    (X : Compass.Integral D.m O.W)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O)
    (hn : Nonreal N)
    (d : finrank L N = 2) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt C.sections Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∃ A : Matrix O.W O.W ℤ_[p], ComplexRead V O.a C s₁ (slot_dimension D) X (J.inside z.φ⁻¹) A ∧
            O.movingAt ht' r A

def OddIntegralPeriods (C : PointedLine L D.m) (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ} (s₁ : Compass.AnalyticAt β D.m)
    (X : Compass.Integral D.m O.W)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
    (hn : Nonreal N) (d : finrank L N = 2) (Y : Ground.Projective.Relative (labels D e) N) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt C.sections Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        ComplexTest (p:=p) V O.a C s₁ (slot_dimension D) X J.inside fun ρ ↦
          IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      (ComplexTest (p:=p) V O.a C s₁ (slot_dimension D) X J.inside fun ρ ↦
          IntegralStalk.pointSmooth O ρ R₀.cris (algebraMap H K t)) ∧
        ∀ {V₁ : Curves.Valuation.{u} p} [CharZero V₁.D] (κ : ℤ_[p] ≃+* V₁.D)
          {ξ : V₁.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        ComplexTest (p:=p) V O.a C s₁ (slot_dimension D) X J.inside fun ρ ↦
          IntegralStalk.pointLabel O ρ R₀ H₀ h₀ P₀ κ hx Y.coordinates ht'

def loopsAt (C : PointedLine L D.m) {β : AlgebraicClosure L →+* ℂ}
    (s₁ : Compass.AnalyticAt β D.m) : RootLoops C.pr D.m :=
  let H := (Compass.standard C s₁ (slot_dimension D)).realize
  ⟨H.circles C,H.dense C⟩

omit [NumberField N] in
theorem OddIntegralFibre.observed (hv : X.Acts O.circleMatrix)
    (h : OddIntegralFibre C O s₁ X Q p V) :
    OddObservedFibre C (loopsAt C s₁) O Q p V := ComplexFibre.observed hv h

theorem OddIntegralZero.observed (hv : X.Acts O.circleMatrix)
    (h : OddIntegralZero C O s₁ X Q p V) :
    OddObservedZero C (loopsAt C s₁) O Q p V := by
  intro z hz a
  obtain ⟨A,hA,t⟩ := h z hz a
  exact ⟨A,hA.observed hv,t⟩

omit [NumberField N] in
theorem OddIntegralMoving.observed (hv : X.Acts O.circleMatrix)
    {hn : Nonreal N} {d : finrank L N = 2}
    (h : OddIntegralMoving C O s₁ X Q p V hn d) :
    OddObservedMoving C (loopsAt C s₁) O Q p V hn d := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  dsimp only
  intro φ hp r
  obtain ⟨A,hd,hf⟩ := h w Q' hH hK hs z hx φ hp r
  exact ⟨A,hd.observed hv,hf⟩

variable {R₀ H₀ h₀ P₀}
omit [NumberField N] in
theorem OddIntegralPeriods.observed (hv : X.Acts O.circleMatrix)
    {hn : Nonreal N} {d : finrank L N = 2} {Y : Ground.Projective.Relative (labels D e) N}
    (b : OddIntegralPeriods C O s₁ X Q p V R₀ H₀ h₀ P₀ hn d Y) :
    OddPointPeriods C (loopsAt C s₁) O Q p V R₀ H₀ h₀ P₀ hn d Y := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr' hdeg hs t ht
  obtain ⟨hY,hF,hG⟩ := b w Q' hr' hdeg hs t ht
  exact ⟨fun s ↦ (hY s).observed hv,hF.observed hv,fun κ _ hx ↦ (hG κ hx).observed hv⟩

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure K →+* ℂ} {s₁ : Compass.AnalyticAt β m}
    {X : Compass.Integral m C.W} {ht : 2 < m} {b₀ : ZMod m → GL C.W ℤ}

def EvenIntegralFibre (P : PointedLine K m) {β : AlgebraicClosure K →+* ℂ}
    (s₁ : Compass.AnalyticAt β m) (ht : 2 < m) (X : Compass.Integral m C.W) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C) : Prop :=
  ComplexFibre Z₀ B.a P s₁ ht X
    (fun g A H ↦ (A = C.J ∧ H = C.J) ∨ ∃ d b : diagonals m (AlgebraicClosure K),
      Coordinates g d b ∧ C.a d = A ∧ C.a b = H) C.Q.val (fun g ↦ ((epsilon K p g) ^ ((2:ℤ)-m)).val)

def EvenIntegralMoving (P : PointedLine K m) {β : AlgebraicClosure K →+* ℂ}
    (s₁ : Compass.AnalyticAt β m) (ht : 2 < m) (X : Compass.Integral m C.W) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∃ D : Matrix C.W C.W ℤ_[p], ComplexRead Z₀ B.a P s₁ ht X
              (P.sections.path Y x hx z.φ⁻¹) D ∧
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix D)
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

def EvenIntegralPeriods (P : PointedLine K m) {β : AlgebraicClosure K →+* ℂ}
    (s₁ : Compass.AnalyticAt β m) (ht : 2 < m) (X : Compass.Integral m C.W) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C) (D : ReciprocitySystem.{u}) (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) :
    Prop :=
  m ∣ p-1 →
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A := (C.stalk (world V)).projector hω (Betti.chosenAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    (ComplexTest Z₀ B.a P s₁ ht X (P.sections.path Y x hx)
        fun ρ ↦ pointPole ρ m x κ.toRingHom A n) ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      ComplexTest Z₀ B.a P s₁ ht X (P.sections.path Y x hx)
        fun ρ ↦ pointCompletion ρ M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      ComplexTest Z₀ B.a P s₁ ht X (P.sections.path Y x hx)
        fun ρ ↦ pointFlag ρ m D κ.toRingHom A n v)

def circlesAt (P : PointedLine K m) {β : AlgebraicClosure K →+* ℂ}
    (s₁ : Compass.AnalyticAt β m) (ht : 2 < m) (b₀ : ZMod m → GL C.W ℤ) : Circles C P.pr :=
  ⟨b₀,(Compass.standard P s₁ ht).realize.circles P⟩

theorem EvenIntegralFibre.observed (hv : X.Acts (fun i ↦ (b₀ i).val))
    (h : EvenIntegralFibre P s₁ ht X p B₀ Z₀) :
    EvenObservedFibre P (circlesAt P s₁ ht b₀) p B₀ Z₀ := ComplexFibre.observed hv h

theorem EvenIntegralMoving.observed (hv : X.Acts (fun i ↦ (b₀ i).val)) {hω : IsPrimitiveRoot ω m}
    (h : EvenIntegralMoving P s₁ ht X p B₀ Z₀ hω) :
    EvenObservedMoving P (circlesAt P s₁ ht b₀) p B₀ Z₀ hω := by
  intro L _ _ _ Y hr x hx z hx' a
  obtain ⟨D,hd,hf⟩ := h Y hr x hx z hx' a
  exact ⟨D,hd.observed hv,hf⟩

theorem EvenIntegralPeriods.observed (hv : X.Acts (fun i ↦ (b₀ i).val))
    {D : ReciprocitySystem.{u}} {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ}
    (b : EvenIntegralPeriods P s₁ ht X p B₀ Z₀ D M hω n) :
    EvenPointPeriods P (circlesAt P s₁ ht b₀) p B₀ Z₀ D M hω n := by
  haveI := (fixedLattice.{u} p).char
  intro he
  dsimp only
  intro L _ _ _ Y hr x hx
  obtain ⟨hu,hs,hg⟩ := b he Y hr x hx
  exact ⟨hu.observed hv,fun v ha x₀ ha₀ hm ↦ (hs v ha x₀ ha₀ hm).observed hv,
    fun v ha x₀ ha₀ hm ↦ (hg v ha x₀ ha₀ hm).observed hv⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

namespace Circles
open RealOrder RealOrder.ReductionMap RealOrder.ReductionMap.Residual
open Based Nodal
variable [CharZero K]

open Meridians.ComplexPoints

omit [TopologicalSpace Γ] [CharZero K] in
theorem betti_orbit (L : Compass.Integral m C.W)
    (X : RealLabels.RankedFermat C) (U : Circles C π)
    (hv : L.Acts fun i ↦ (U.betti i).val)
    (z : rootsOfUnity m (AlgebraicClosure K))
    (hr : L.Rotates (X.a (middle z))) : orbit X U z := by
  have h : X.a (middle z) * X.a (middle z⁻¹) = 1 := by
    rw [← map_mul,show middle z * middle z⁻¹ = 1 from ?_,map_one]
    funext i
    rw [Pi.mul_apply,Pi.one_apply,middle,middle]
    split <;> simp
  exact hr.orbit _ h hv

def NodalAtOne (X : RealLabels.RankedFermat C) (B : GL C.W ℤ) : Prop :=
  WithReversal (Nodal.coordinates m) (std.symm.toRingHom.comp X.j)
    (Diamond.extendedCup Cplx.{u} C.Q.val)
    ((linear (C.stalk Cplx.{u}).ρ).comp (Nodal.relabel (Nodal.coordinates m)))
    (Diamond.extendedMap Cplx.{u} C.J) ((Int.castRingHom Cplx.{u}).mapMatrix B.val).toLin'

omit [TopologicalSpace Γ] in
theorem from_rotation (Y : Reversal m K) (hω : IsPrimitiveRoot ω m)
    (L : Compass.Integral m Y.betti.W) (U : Circles Y.betti π)
    (hv : L.Acts fun i ↦ (U.betti i).val)
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = Compass.unit m ∧
      L.Rotates ((Y.ranked hω).a (middle z)))
    (hn : NodalAtOne (Y.ranked hω) (U.betti 0)) : BettiTurns (Y.ranked hω) U := by
  obtain ⟨z,_,hz⟩ := hr
  refine ⟨⟨Y.flip,fun t ↦ ?_⟩,⟨z,betti_orbit L (Y.ranked hω) U hv z hz⟩,hn⟩
  exact Y.L.cup (ProjectiveBetti.project _ _ _
    (ProjectiveBetti.coordinates Equiv.ulift m (AlgebraicClosure K) t))

/-- The word action in the prime-image theorem only sees Betti matrices. -/
def onBetti (C : Betti m K) (b : ZMod m → GL C.W ℤ) : Circles C (MonoidHom.id (GK K)) :=
  ⟨b,fun _ ↦ 1⟩

omit [TopologicalSpace Γ] in
theorem prime_transfer (X : RealLabels.RankedFermat C) (U : Circles C π)
    (hω : IsPrimitiveRoot ω m) (n : ℕ)
    (e : full_prime_images hω X n (onBetti C U.betti)) : full_prime_images hω X n U := e

end Circles

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Compass
open Analytic.Radial Real
open scoped ComplexConjugate

theorem realizes_inverse {a : AlgebraicClosure K} (ha : IsPrimitiveRoot a m) :
    ∃ b : AlgebraicClosure K →+* ℂ, b a = (unit m)⁻¹ := by
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  have hr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)
  have he : Polynomial.aeval (unit m)⁻¹ (minpoly ℚ a) = 0 := by
    rw [← ha.minpoly_eq_cyclotomic_of_irreducible hr,
      (primitive m).inv.minpoly_eq_cyclotomic_of_irreducible hr,minpoly.aeval]
  obtain ⟨b,hb⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun x ↦ ⟨(Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) x).isIntegral,IsAlgClosed.splits_codomain _⟩) he
  exact ⟨b.toRingHom,hb⟩

def geometric {a : AlgebraicClosure K} (ha : IsPrimitiveRoot a m) :
    AlgebraicClosure K →+* ℂ := (realizes_inverse ha).choose

theorem normalization {a : AlgebraicClosure K} (ha : IsPrimitiveRoot a m) :
    geometric ha a⁻¹ = unit m := by
  rw [map_inv₀,geometric,(realizes_inverse ha).choose_spec,inv_inv]

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

inductive EvenTransport (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.NodalAtOne (Y.ranked hω) (b 0))
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) (Circles.onBetti Y.betti b))
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ Z : EvenValues Y.betti,
        EvenIntegralFibre (s₀.line K m) s₁ (lt_of_le_of_lt (Nat.le_add_left _ _) dim) X p (Y.entire hω) Z ∧
        EvenIntegralMoving (s₀.line K m) s₁ (lt_of_le_of_lt (Nat.le_add_left _ _) dim) X p (Y.entire hω) Z hω ∧
        EvenIntegralPeriods (s₀.line K m) s₁ (lt_of_le_of_lt (Nat.le_add_left _ _) dim) X p (Y.entire hω) Z P M hω (Fintype.card ι))

theorem EvenTransport.oriented (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    EvenTransport P s₀ M m K ι ht dim ho he → EvenOriented P s₀ M m K ι ht dim ho he := by
  rintro ⟨Y,X,s₁,b,hω,hv,hr,hn,s,t⟩
  refine .sheaves Y Y.L.j s₁ b hω (Circles.from_rotation Y hω X _ hv hr hn)
    (Circles.prime_transfer _ _ _ _ s) ?_
  intro p hp hl hd
  obtain ⟨Z,hZ,hM,hP⟩ := t p hl hd
  exact ⟨Z,hZ.observed hv,hM.observed hv,hP.observed hv⟩

def EvenFromTransport (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenTransport Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFromTransport.oriented {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromTransport s₀ M) : EvenFromOriented s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenTransport.oriented _ _ _ _ _ _ _ _ _ _ hQ.2⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

inductive OddTransport (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddIntegralFibre (s₀.line L D.m) (Y.ops hz) s X Q 2 Z ∧
        OddIntegralZero (s₀.line L D.m) (Y.ops hz) s X Q 2 Z ∧
        OddIntegralMoving (s₀.line L D.m) (Y.ops hz) s X Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddIntegralFibre (s₀.line L D.m) (Y.ops hz) s X Q ℓ Z ∧
        OddIntegralZero (s₀.line L D.m) (Y.ops hz) s X Q ℓ Z ∧
        OddIntegralMoving (s₀.line L D.m) (Y.ops hz) s X Q ℓ Z hn d ∧
        OddIntegralPeriods (s₀.line L D.m) (Y.ops hz) s X Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddTransport.oriented (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddTransport R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
    OddOriented R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,h₂,h⟩
  have hv : X.Acts (Y.ops hz).circleMatrix := hd.all (Y.ops hz).period hc
  refine .sheaves _ s Y hb hp ?_ ?_
  · obtain ⟨Z,f,z,t⟩ := h₂
    exact ⟨Z,f.observed hv,z.observed hv,t.observed hv⟩
  · obtain ⟨C,hC,b,hq⟩ := h
    refine ⟨C,hC,b,?_⟩
    dsimp only
    intro ℓ hℓ ha ht hn
    obtain ⟨Z,f,z,t,q⟩ := hq ℓ ha ht hn
    exact ⟨Z,f.observed hv,z.observed hv,t.observed hv,q.observed hv⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromTransport (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddTransport F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromTransport.oriented {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromTransport T H) : OddFromOriented T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddTransport.oriented _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromTransport (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromTransport.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_integral_transport : Boston.Inertial.{u,u} :=
  torsion_from_based_cuts d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromTransport.oriented g.2⟩ c' a₀ r e.oriented M

theorem away_from_integral_transport : Boston.FiniteImage.{u,u} :=
  away_from_based_cuts d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromTransport.oriented g.2⟩ c' a₀ r e.oriented M

theorem statements_from_integral_transport : Boston.FullResults.{u} :=
  statements_from_based_cuts d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromTransport.oriented g.2⟩ c' a₀ r e.oriented M

theorem witt_from_integral_transport : Deformation.FullWittCorollary.{u} :=
  witt_from_based_cuts d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromTransport.oriented g.2⟩ c' a₀ r e.oriented M
end BUFM.PositiveBG

end


