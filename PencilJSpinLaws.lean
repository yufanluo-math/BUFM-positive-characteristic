import PencilJSpin

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General


open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin

variable {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] {S A B : Set ℂ} {p : Y → S} {q : Y' → S}
open Rotation

variable {u₀ : ℂ} {L A' B' L' : Set ℂ} {I : Type v} {X X' : Type w}

variable (f : Y → Y') (hf : Continuous f) (hp : ∀ y, (q (f y)).val = u₀ * (p y).val)
  (hu : u₀ ≠ 0)
def move (e : Matches u₀ A A') (s : Sheet p A) : Sheet q A' where
  f := ⟨f ∘ s.f ∘ preimage hu e,
    hf.comp (s.f.continuous.comp ((continuous_subtype_val.div_const u₀).subtype_mk _))⟩
  over a := by
    change (q (f (s.f (preimage hu e a)))).val = a.val
    rw [hp,s.over,Rotation.preimage,mul_div_cancel₀ _ hu]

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
    (hd : IsCoveringMap q) (b' : X' ≃ Cuts.Fibre q 0)
    (i j : I) (h₁ : Matches u₀ D.central D.central)
    (h₂ : Matches u₀ (D.outer i) (D.outer j))
    (h₃ : Matches u₀ (D.lower i) (D.lower j))
    (h₄ : Matches u₀ (D.upper i) (D.upper j))
    (a : X → X') (ha : ∀ x, f (b x).val = (b' (a x)).val)
    (x : X) : D.meridian hd b' j (a x) = a (D.meridian hc b i x) := by
  have hm (y : X) : D.mark hd b' (a y) = move f hf hp hu h₁ (D.mark hc b y) := by
    apply Sheet.unique hd D.main (a:=⟨0,D.base⟩) (b:=⟨0,D.base⟩)
    rw [moved f hf hp hu h₁ _ (a:=⟨0,D.base⟩) (mul_zero _)]
    rw [Cuts.at_origin,Cuts.at_origin,ha]
  obtain ⟨t,hl,hr⟩ := (D.meridian_iff hc b i x _).mp rfl
  rw [D.meridian_iff,hm,hm]
  exact ⟨move f hf hp hu h₂ t,move_meet f hf hp hu h₁ h₂ h₃ hl,
    move_meet f hf hp hu h₁ h₂ h₄ hr⟩

end Spin

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

variable (A : CoverOn R) (j : K →ₐ[L] AlgebraicClosure L)

theorem downZero_turn [NumberField K] (b : K →+* ℂ) (k : ZMod m)
    (h : b z = ray.{u} m ⟨k⟩) (i : RootIndex.{u} m)
    (x : Restriction.atComplex T b (spinCover R T A hz)) :
    (partition.{u} m).meridian (Compass.analytic_on (b.comp (algebraMap L K)) A).1
      (Equiv.refl _) (Compass.rotate k i) (downZero R T A hz b x) =
      downZero R T A hz b ((partition.{u} m).meridian
        (Compass.analytic_on b (spinCover R T A hz)).1 (Equiv.refl _) i x) := by
  have hc (y : Point b (spinCover R T A hz)) :
      (down R T A hz y).coord = ray.{u} m ⟨k⟩ * y.coord := by rw [down_coord,h]
  refine at_cut (down R T A hz (b:=b)) (down_cont R T hz A b) hc ((separated m).nz _)
    _ (Compass.analytic_on b (spinCover R T A hz)).1 (Equiv.refl _)
    (Compass.analytic_on (b.comp (algebraMap L K)) A).1 (Equiv.refl _) i _ (slit_rotate k)
    (cone_rotate k i) ?_ ?_ (downZero R T A hz b) (fun _ => rfl) x
  · intro z
    exact and_congr (cone_rotate k i z) (by
      change (_ / ray m (Compass.rotate k i)).im < 0 ↔ _
      rw [Compass.ratio]; rfl)
  · intro z
    exact and_congr (cone_rotate k i z) (by
      change 0 < (_ / ray m (Compass.rotate k i)).im ↔ _
      rw [Compass.ratio]; rfl)

end Spin

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

variable (A : CoverOn R) (j : K →ₐ[L] AlgebraicClosure L)

variable (β : AlgebraicClosure L →+* ℂ)
   (P : PointedLine L m) (hm : 2 < m)

open Restriction

def embedding : K →+* ℂ := β.comp j.toRingHom

theorem over : (embedding j β).comp (algebraMap L K) = Compass.baseMap β :=
  RingHom.ext fun a => congrArg β (j.commutes a)

def upper (h : z^m = 1) (x : A.atZero) :
    atComplex T (embedding j β) (spinCover R T A h) := by
  refine ⟨⟨β.comp (up R T A j h x),?_⟩,?_⟩
  · intro u
    change β (up R T A j h x (algebraMap T.R _ (algebraMap K T.R u))) = _
    rw [up_left,upT_const]
    rfl
  · change β (up R T A j h x (algebraMap T.R _ (ComplexPoints.parameter T))) = 0
    rw [up_left,upT_zero,map_zero]

variable (A₀ : CoverOn (chosen L m))

theorem zero_embed (x : A₀.atZero) :
    zeroEmbed (chosen L m) _ (over j β) (upper (chosen L m) T A₀ j β hz x) =
      PencilCheck.complexZero β (lift (chosen L m) T A₀ j hz x) := by
  apply Subtype.ext
  apply Point.ext
  intro a
  exact congrArg β (lift_eval (chosen L m) T hz A₀ j x a).symm

def adapt {a b : L →+* ℂ} (h : a = b) (x : atComplex R a A) : atComplex R b A := h ▸ x

theorem adapt_value {a b : L →+* ℂ} (h : a = b) (x : atComplex R a A) (u : A.A) :
    (adapt R A h x).val.value u = x.val.value u := by subst b;rfl

theorem adapt_inj {a b : L →+* ℂ} (h : a = b) : Injective (adapt R A h) := by
  subst b; exact fun _ _ e => e

theorem adapt_turn {a b : L →+* ℂ} (h : a = b) (i : RootIndex.{u} m) (x : atComplex R a A) :
    (partition.{u} m).meridian (Compass.analytic_on b A).1 (Equiv.refl _) i (adapt R A h x) =
      adapt R A h ((partition.{u} m).meridian (Compass.analytic_on a A).1 (Equiv.refl _) i x) := by
  subst b;rfl

theorem zero_down (x : A₀.atZero) :
    adapt (chosen L m) A₀ (over j β) (downZero (chosen L m) T A₀ hz (embedding j β)
      (upper (chosen L m) T A₀ j β hz x)) = PencilCheck.complexZero β x := by
  apply Subtype.ext
  apply Point.ext
  intro a
  rw [adapt_value]
  exact congrArg β (up_right (chosen L m) T hz A₀ j x a)

end Spin

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

variable (A : CoverOn R) (j : K →ₐ[L] AlgebraicClosure L)

variable (β : AlgebraicClosure L →+* ℂ)
   (P : PointedLine L m) (hm : 2 < m)

variable (A₀ : CoverOn (chosen L m))

theorem lift_gen [NumberField K] (k : ZMod m) (h : β (j z) = ray.{u} m ⟨k⟩)
    (i : RootIndex.{u} m) (x : A₀.atZero) :
    onZero P (shifted (chosen L m) T A₀ hz) (gen P β hm i) (lift (chosen L m) T A₀ j hz x) =
      lift (chosen L m) T A₀ j hz (onZero P A₀ (gen P β hm (Compass.rotate k i)) x) := by
  apply (Realization.bijection P β hm _).injective
  rw [←gen_action P β hm]
  rw [←zero_embed,←zero_embed]
  unfold shifted
  rw [Restriction.zeroEmbed_turn (chosen L m) (spinCover (chosen L m) T A₀ hz) (over j β)]
  apply congrArg (Restriction.zeroEmbed _ _ _)
  apply downZero_injective _ _ _ _ _
  apply adapt_inj _ _ (over j β)
  rw [←downZero_turn (chosen L m) T hz A₀ (embedding j β) k h,←adapt_turn,zero_down,zero_down,gen_action P β hm]

theorem upT_fixed (g : GK L) (he : ∀ y, actOn g (j y) = j y) :
    (actOn g).toRingEquiv.toRingHom.comp (upT T j) = upT T j := by
  rw [upT,Coords.value_origin]
  have ht : (actOn g).toRingEquiv.toRingHom.comp j.toRingHom = j.toRingHom :=
    RingHom.ext he
  rw [ht]

theorem lift_zero (g : GK L) (he : ∀ y, actOn g (j y) = j y) (x : A₀.atZero) :
    onZero P (shifted (chosen L m) T A₀ hz) (P.sections.zero g) (lift (chosen L m) T A₀ j hz x) =
      lift (chosen L m) T A₀ j hz (onZero P A₀ (P.sections.zero g) x) := by
  let A₁ := shifted (chosen L m) T A₀ hz
  apply (A₁.coordinate (initial L m)).injective
  apply Subtype.ext
  apply AlgHom.ext
  intro a
  have h := (P.paths.tower P.identify A₁).zero g (lift (chosen L m) T A₀ j hz x) a
  refine h.symm.trans ?_
  clear h
  change actOn g (up (chosen L m) T A₀ j hz x a) =
    up (chosen L m) T A₀ j hz (onZero P A₀ (P.sections.zero g) x) a
  letI := scaleAlg (chosen L m) T hz
  change T.R ⊗[(chosen L m).R] A₀.A at a
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul s a =>
    rw [up_pure,up_pure,map_mul]
    have hs : actOn g (upT T j s) = upT T j s := DFunLike.congr_fun (upT_fixed T j g he) s
    rw [hs]
    exact congrArg (upT T j s * ·) ((P.paths.tower P.identify A₀).zero g x a)

end Spin

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.Spin.lift_gen
#print axioms BUFM.PoleProof.Jacobi.General.Spin.lift_zero
