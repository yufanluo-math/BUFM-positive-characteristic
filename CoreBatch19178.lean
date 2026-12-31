import CoreBatch19173


-- KMPeters
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
structure Window where
  w : ℝ → ℝ
  cont : Continuous w
  compact : HasCompactSupport w
  nonneg : ∀ s, 0 ≤ w s
  positive : 0 < w 0

namespace Window
variable (W : Window)
def lifted (s : ℝ) : ℂ := W.w s
lemma weight : Weight W.lifted := by
  refine ⟨Complex.continuous_ofReal.comp W.cont,HasCompactSupport.intro W.compact.isCompact ?_⟩
  intro s hs
  have h : W.w s = 0 := by by_contra hn;exact hs (subset_tsupport _ hn)
  exact Complex.ofReal_eq_zero.mpr h

def scaled : Window where
  w s := W.w s * Real.exp s
  cont := W.cont.mul Real.continuous_exp
  compact := W.compact.mul_right
  nonneg s := mul_nonneg (W.nonneg _) (Real.exp_pos _).le
  positive := mul_pos W.positive (Real.exp_pos _)

end Window

lemma sample_witness (hx : OnUnitarySpectrum X) {x : X.V} (h : x ≠ 0) :
    ∃ g : Ambient K n, level g = 0 ∧ sample x g ≠ 0 := by
  obtain ⟨g,hg⟩ : ∃ g, sample x g ≠ 0 := by
    by_contra! hh
    apply h
    apply ev_ext;intro p
    have h' := hh ((split K n).symm p)
    rw [sample,ContinuousMulEquiv.apply_symm_apply] at h'
    exact h'
  obtain ⟨χ,hχ,he⟩ := phase_exists hx
  refine ⟨g*gauge K n (-level g),by rw [level_add,gauge_level K X.positive,add_neg_cancel],?_⟩
  rw [he]
  exact mul_ne_zero (norm_pos_iff.mp (by rw [hχ.unit];exact one_pos)) hg

lemma sample_smul (c : Coefficient.{u}) (x : X.V) (g : Ambient K n) :
    sample (c • x) g = c.down * sample x g := ev_smul c x _

lemma sample_add (x y : X.V) (g : Ambient K n) :
    sample (x+y) g = sample x g + sample y g := rfl

def PhaseOf (X : ClassicalSpace K n) (χ : ℝ → ℂ) : Prop :=
  Phase χ ∧ ∀ x : X.V, ∀ g t, sample x (g * gauge K n t) = χ t * sample x g

structure Common (X Y : ClassicalSpace K n) : Prop where
  left : OnUnitarySpectrum X
  right : OnUnitarySpectrum Y
  phases : ∃ χ, PhaseOf X χ ∧ PhaseOf Y χ

lemma Common.symm (h : Common X Y) : Common Y X :=
  ⟨h.right,h.left,by obtain ⟨χ,h1,h2⟩ := h.phases;exact ⟨χ,h2,h1⟩⟩

lemma Common.self (hx : OnUnitarySpectrum X) : Common X X := by
  obtain ⟨χ,hχ,he⟩ := phase_exists hx
  exact ⟨hx,hx,χ,⟨hχ,he⟩,⟨hχ,he⟩⟩

variable (D : Chart K n) (W : Window)

def density (x : X.V) (y : Y.V) (a : Ambient K n) (g : Ambient K n) : ℂ :=
  W.lifted (level g) * sample x g * conj (sample y (g*a))

def bracket (x : X.V) (y : Y.V) (a : Ambient K n) : ℂ :=
  ∫ g, density W x y a g ∂D.μ

lemma density_auto (x : X.V) (y : Y.V) (a : Ambient K n) :
    Auto (Gamma K n) (density W x y a) := by
  intro b g
  unfold density
  rw [level_auto,sample_auto x,mul_assoc b.val,sample_auto y]

lemma density_integrable (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) (a : Ambient K n) :
    Integrable (density W x y a) D.μ := by
  obtain ⟨R,hR,hr⟩ := sample_cap hy y
  exact moment_bounded D W.weight hx x
    (Complex.continuous_conj.comp ((sample_cont y).comp (continuous_id.mul continuous_const)))
    (R:=R) (fun g ↦ (Complex.norm_conj _).trans_le (hr (g*a)))

lemma bracket_star (x : X.V) (y : Y.V) :
    conj (bracket D W x y 1) = bracket D W y x 1 := by
  unfold bracket
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with g
  simp only [density,mul_one,map_mul,starRingEnd_self_apply,Window.lifted,Complex.conj_ofReal]
  ring

lemma bracket_add (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x z : X.V) (y : Y.V) (a : Ambient K n) :
    bracket D W (x+z) y a = bracket D W x y a + bracket D W z y a := by
  unfold bracket
  rw [←integral_add (density_integrable D W hx hy x y a) (density_integrable D W hx hy z y a)]
  simp only [density,sample_add,mul_add,add_mul]

lemma bracket_smul (c : Coefficient.{u}) (x : X.V) (y : Y.V) (a : Ambient K n) :
    bracket D W (c • x) y a = c.down * bracket D W x y a := by
  unfold bracket
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  rw [density,sample_smul,density];ring

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
variable (D : Chart K n) (W : Window)

def densitySq (x : X.V) (g : Ambient K n) := W.w (level g)*‖sample x g‖^2

lemma density_diagonal (x : X.V) (g : Ambient K n) :
    density W x x 1 g = (densitySq W x g : ℂ) := by
  rw [density,mul_one,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    densitySq,Complex.ofReal_mul]
  rfl

lemma densitySq_nonneg (x : X.V) : 0 ≤ densitySq W x :=
  fun g ↦ mul_nonneg (W.nonneg _) (sq_nonneg _)

lemma squared_integrable (hx : OnUnitarySpectrum X) (x : X.V) :
    Integrable (densitySq W x) D.μ := by
  have hi := (density_integrable D W hx hx x x 1).norm
  have he : (fun g ↦ ‖density W x x 1 g‖) = densitySq W x := funext fun g ↦ by
    rw [density_diagonal,Complex.norm_real,Real.norm_of_nonneg (densitySq_nonneg W x g)]
  rwa [he] at hi

lemma bracket_eq (x : X.V) : bracket D W x x 1 = Complex.ofReal (∫ g, densitySq W x g ∂D.μ) := by
  unfold bracket; simp only [density_diagonal,integral_complex_ofReal]

lemma bracket_pos (hx : OnUnitarySpectrum X) {x : X.V} (h : x ≠ 0) :
    0 < (bracket D W x x 1).re := by
  rw [bracket_eq,Complex.ofReal_re]
  obtain ⟨g,hg,h'⟩ := sample_witness hx h
  refine D.toDomain.positive ?_ ((W.cont.comp level_cont).mul ((sample_cont x).norm.pow 2))
    (squared_integrable D W hx x) (densitySq_nonneg W x) (y:=g) ?_
  · intro a p
    unfold densitySq
    rw [level_auto,sample_auto]
  unfold densitySq
  rw [hg]
  exact (mul_pos W.positive (pow_pos (norm_pos_iff.mpr h') _)).ne'

lemma bracket_eq_zero (hx : OnUnitarySpectrum X) {x : X.V}
    (h : bracket D W x x 1 = 0) : x = 0 := by
  by_contra hn
  have he := bracket_pos D W hx hn
  rw [h,Complex.zero_re] at he
  exact he.false

lemma cancellation {χ : ℝ → ℂ} (hχ : Phase χ) (t : ℝ) (w x y : ℂ) :
    w * (χ t * x) * conj (χ t * y) = w * x * conj y := by
  rw [map_mul]
  have hh : χ t * conj (χ t) = 1 := by rw [Complex.mul_conj',hχ.unit];norm_num
  calc
    _ = w * x * conj y * (χ t * conj (χ t)) := by ring
    _ = _ := by rw [hh,mul_one]

lemma density_translate (W : Window) (h : Common X Y) (x : X.V) (y : Y.V)
    (a b g : Ambient K n) :
    density W x y (a⁻¹*b) (g*(a*gauge K n (-level a))) =
      W.lifted (level g) * sample x (g*a) * conj (sample y (g*b)) := by
  obtain ⟨χ,⟨hχ,he⟩,_,he'⟩ := h.phases
  have hh : g*(a*gauge K n (-level a))*(a⁻¹*b) = g*b*gauge K n (-level a) := by
    rw [mul_assoc g (a*_ ),mul_assoc a,←gauge_central (a⁻¹*b)]
    simp only [mul_assoc,mul_inv_cancel_left]
  rw [density,hh,level_add,level_add,gauge_level K X.positive,add_neg_cancel,add_zero,
    ←mul_assoc g,he,he',cancellation hχ]

lemma bracket_translate (h : Common X Y) (x : X.V) (y : Y.V) (a b : Ambient K n) :
    ∫ g, W.lifted (level g)*sample x (g*a)*conj (sample y (g*b)) ∂D.μ =
      bracket D W x y (a⁻¹*b) := by
  simp only [←density_translate W h x y a b]
  exact D.toDomain.int_shift (density_auto W x y (a⁻¹*b)) _

lemma translated_integrable (h : Common X Y) (x : X.V) (y : Y.V) (a b : Ambient K n) :
    Integrable (fun g ↦ W.lifted (level g)*sample x (g*a)*conj (sample y (g*b))) D.μ := by
  simp only [←density_translate W h x y a b]
  exact (D.toDomain.finite_shift (density_auto W x y (a⁻¹*b)) _).mpr
    (density_integrable D W h.left h.right x y _)

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end



end


-- KMGradient
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
variable (D : Chart K n) (W : Window)

def path (A : Mat K n) (t : ℝ) := (split K n).symm (orbit A t,1)

lemma path_zero (A : Mat K n) : path A 0 = 1 := by
  rw [path,orbit_zero];exact map_one (split K n).symm

lemma path_neg (A : Mat K n) (t : ℝ) : (path A t)⁻¹ = path A (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [path,path,←map_mul,Prod.mk_mul_mk,one_mul,←orbit_add,add_neg_cancel]
  exact path_zero A

lemma sample_path (x : X.V) (A : Mat K n) (g : Ambient K n) (t : ℝ) :
    HasDerivAt (fun s ↦ sample x (g * path A s))
      (sample (diffOp X A x) (g * path A t)) t := by
  simp only [sample,path,map_mul,ContinuousMulEquiv.apply_symm_apply]
  have h : ∀ s : ℝ, split K n g * (orbit A s,(1:FiniteGL K n)) =
      ((split K n g).1 * orbit A s,(split K n g).2) :=
    fun _ ↦ Prod.ext rfl (mul_one _)
  simp only [h]
  exact evolve x A _ t

lemma conj_diff {f : ℝ → ℂ} {c : ℂ} {t : ℝ} (h : HasDerivAt f c t) :
    HasDerivAt (fun u ↦ conj (f u)) (conj c) t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma weighted_integrable (hx : OnUnitarySpectrum X) (x : X.V) :
    Integrable (fun g ↦ W.lifted (level g) * sample x g) D.μ := by
  have h := moment_bounded D W.weight hx x (f:=fun _ ↦ (1:ℂ)) continuous_const
    (R:=1) (fun _ ↦ (norm_one).le)
  unfold moment at h;simpa only [mul_one] using h

theorem bracket_path (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) (a : Ambient K n) (A : Mat K n) (t : ℝ) :
    HasDerivAt (fun s ↦ bracket D W x y (a * path A s))
      (bracket D W x (diffOp Y A y) (a * path A t)) t := by
  let f := fun s ↦ density W x y (a * path A s)
  let f' := fun s ↦ density W x (diffOp Y A y) (a * path A s)
  obtain ⟨C,hC,h⟩ := sample_cap hy (diffOp Y A y)
  have h1 := ((weighted_integrable D W hx x).norm).mul_const C
  have h2 (g) (s) : ‖f' s g‖ ≤ ‖W.lifted (level g) * sample x g‖ * C := by
    dsimp only [f',density]
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  have h3 (g) (s) : HasDerivAt (fun u ↦ f u g) (f' s g) s := by
    dsimp only [f,f',density]
    simp only [←mul_assoc g a]
    exact (conj_diff (sample_path y A (g*a) s)).const_mul _
  have h4 (s) : Integrable (f s) D.μ := density_integrable D W hx hy x y _
  have h5 (s) : Integrable (f' s) D.μ := density_integrable D W hx hy x (diffOp Y A y) _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=f') (x₀:=t) one_pos
    (Eventually.of_forall fun s ↦ (h4 s).aestronglyMeasurable) (h4 t)
    (h5 t).aestronglyMeasurable (Eventually.of_forall fun g s _ ↦ h2 g s) h1
    (Eventually.of_forall fun g s _ ↦ h3 g s)).2

lemma bracket_swap (h : Common X Y) (x : X.V) (y : Y.V) (a : Ambient K n) :
    conj (bracket D W x y a) = bracket D W y x a⁻¹ := by
  have he := bracket_translate D W h.symm y x a 1
  rw [mul_one] at he
  rw [←he,bracket,←integral_conj]
  apply integral_congr_ae
  filter_upwards with g
  simp only [density,mul_one,map_mul,starRingEnd_self_apply,Window.lifted,Complex.conj_ofReal]
  ring

lemma reversed {f : ℝ → ℂ} {v : ℂ} (h : HasDerivAt f v 0) :
    HasDerivAt (fun t ↦ f (-t)) (-v) 0 := by
  have h0 : HasDerivAt f v (-(0:ℝ)) := by simpa
  have he := HasDerivAt.scomp (𝕜:=ℝ) (𝕜':=ℝ) (F:=ℂ) (g₁:=f)
    (h:=Neg.neg) (0:ℝ) h0 (hasDerivAt_neg (0:ℝ))
  rw [neg_smul,one_smul] at he
  exact he

lemma bracket_skew (h : Common X Y) (x : X.V) (y : Y.V) (A : Mat K n) :
    bracket D W (diffOp X A x) y 1 = -bracket D W x (diffOp Y A y) 1 := by
  have hl := bracket_path D W h.left h.right x y 1 A 0
  have hr := conj_diff (bracket_path D W h.right h.left y x 1 A 0)
  simp only [one_mul,path_zero,bracket_star] at hl hr
  have hp : HasDerivAt (fun t ↦ bracket D W x y (path A (-t)))
      (-bracket D W x (diffOp Y A y) 1) 0 := by
    exact reversed hl
  symm
  apply hp.unique
  apply hr.congr_of_eventuallyEq
  filter_upwards with t
  rw [bracket_swap D W h.symm,path_neg]

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- KMUnitary
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
def standardWindow : Window where
  w s := max 0 (1-|s|)
  cont := continuous_const.max (continuous_const.sub continuous_id.abs)
  compact := by
    refine HasCompactSupport.intro (isCompact_Icc (a:=(-1:ℝ)) (b:=1)) ?_
    intro x hx
    apply max_eq_left
    exact sub_nonpos.mpr (le_of_not_gt fun h ↦
      hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩)
  nonneg _ := le_max_left _ _
  positive := by norm_num

theorem unitary_pairing (X : ClassicalSpace K n) (h : OnUnitarySpectrum X) :
    ∃ B : X.V → X.V → ℂ,
      (∀ x z y, B (x+z) y = B x y + B z y) ∧
      (∀ (c : ℂ) x y, B (c • x) y = c * B x y) ∧
      (∀ x y, conj (B x y) = B y x) ∧
      (∃ x y, B x y ≠ 0) ∧
      (∀ (A : Mat K n) x y, B (diffOp X A x) y = -B x (diffOp X A y)) := by
  let D := chart K n
  let W := standardWindow
  refine ⟨fun x y ↦ bracket D W x y 1, fun x z y ↦ bracket_add D W h h x z y 1,
    fun c x y ↦ ?_,bracket_star D W,?_,
    fun A x y ↦ bracket_skew D W (Common.self h) x y A⟩
  · exact bracket_smul D W (ULift.up c) x y 1
  · obtain ⟨x,hx,h0⟩ := (Submodule.ne_bot_iff _).mp X.discrete.nonzero
    exact ⟨⟨x,hx⟩,⟨x,hx⟩,fun e ↦ h0 (congrArg Subtype.val (bracket_eq_zero D W h e))⟩


end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- KMTypes
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open CompactFamily CompactMultiplicity
open CuspidalTensor CuspidalTensor.Multiplicity
open Jacquet

def finiteRep (X : ClassicalSpace K n) : FiniteGL K n →* Module.End Coefficient.{u} X.V :=
  X.discrete.toMinimal.space.action

def compactRep (X : ClassicalSpace K n) : J K n →* Module.End Coefficient.{u} X.V where
  toFun j := X.discrete.toMinimal.toInvariant.rotate j.1 *
    finiteRep X j.2.val
  map_one' := by
    apply LinearMap.ext; intro x
    apply ev_ext;intro g
    change Spectrum.ev x (g.1*1,g.2*1) = Spectrum.ev x g
    rw [mul_one,mul_one]
  map_mul' a b := by
    apply LinearMap.ext;intro x
    apply ev_ext;intro g
    change Spectrum.ev x (g.1*(a.1.val*b.1.val),g.2*(a.2.val*b.2.val)) =
      Spectrum.ev x (g.1*a.1.val*b.1.val,g.2*a.2.val*b.2.val)
    rw [mul_assoc,mul_assoc]

lemma compact_eval (j : J K n) (x : X.V) (g : Point K n) :
    Spectrum.ev (compactRep X j x) g = Spectrum.ev x (g*CompactFamily.inside j) := rfl

lemma compact_sample (j : J K n) (x : X.V) (g : Ambient K n) :
    sample (compactRep X j x) g = sample x (g*(split K n).symm (CompactFamily.inside j)) := by
  rw [sample,sample,map_mul,ContinuousMulEquiv.apply_symm_apply,compact_eval]

abbrev cell (x : X.V) : Submodule Coefficient.{u} X.V :=
  translates (compactRep X) (Submodule.span _ {x})

lemma cell_mem (x : X.V) : x ∈ cell x :=
  Submodule.subset_span ⟨1,x,Submodule.subset_span (Set.mem_singleton _),
    by rw [map_one,Module.End.one_apply]⟩

lemma cell_stable (x : X.V) : Preserved (compactRep X) (cell x) :=
  translates_preserved _ _

theorem cell_finite (x : X.V) : FiniteDimensional Coefficient.{u} (cell x) := by
  obtain ⟨L,hL⟩ := X.smooth x
  obtain ⟨I,hI,c,hc⟩ := L.codes
  let r := finiteRep X
  let p := X.discrete.toMinimal.toInvariant.rotate
  let b (i : Set.range c) := r i.property.choose.val x
  let U (i : Set.range c) := translates p (Submodule.span Coefficient.{u} {b i})
  haveI : Finite (Set.range c) := Set.Finite.to_subtype (Set.toFinite _)
  haveI (i) : FiniteDimensional Coefficient.{u} (U i) := X.compact_finite _
  apply Submodule.finiteDimensional_of_le (S₂:=⨆ i, U i)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,y,hy,rfl⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  let i : Set.range c := ⟨c j.2,Set.mem_range_self _⟩
  have he : b i = r j.2.val x := by
    let z := i.property.choose
    have h := hc z j.2 (i.property.choose_spec)
    have e : r (z.val⁻¹*j.2.val) x = x := hL _ h
    change r z.val x = _
    exact (congrArg (r z.val) e.symm).trans (by
      rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel_left])
  rw [map_smul]
  apply Submodule.smul_mem
  apply (show U i ≤ ⨆ a,U a from le_iSup U i)
  exact Submodule.subset_span ⟨j.1,b i,Submodule.subset_span (Set.mem_singleton _),
    by rw [he];rfl⟩

def restrictCompact {V : Submodule Coefficient.{u} X.V} (h : Preserved (compactRep X) V) :
    J K n →* Module.End Coefficient.{u} V where
  toFun j := (compactRep X j).restrict (h j)
  map_one' := by
    apply LinearMap.ext; intro v
    exact Subtype.ext (show compactRep X 1 v.val = v.val by rw [map_one,Module.End.one_apply])
  map_mul' a b := by
    apply LinearMap.ext;intro v
    exact Subtype.ext (show compactRep X (a*b) v.val = compactRep X a (compactRep X b v.val)
      by rw [map_mul,Module.End.mul_apply])

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open CompactFamily CompactMultiplicity
open CuspidalTensor CuspidalTensor.Multiplicity
open Jacquet

theorem sampled_range {k J V E P : Type u} {B : Type} [Field k] [Group J] [AddCommGroup V]
    [Module k V] [AddCommGroup E] [Module k E] [Fintype B]
    (atP : P → V →ₗ[k] k) (r : J → P → P) (b : J →* Module.End k E)
    (e : Basis B k E) (t : Finset P)
    (h : ∀ T : intertwiners atP r b, (∀ i, ∀ z ∈ t, atP z (T.val (e i)) = 0) →
      ∀ i, T.val (e i) = 0) (z : E) :
    ∃ U : Submodule k V, FiniteDimensional k U ∧ ∀ T : intertwiners atP r b, T.val z ∈ U := by
  haveI := sampled atP r b e t h
  let F := evaluation atP r b z
  exact ⟨LinearMap.range F,LinearMap.finiteDimensional_range _,fun T ↦ ⟨T,rfl⟩⟩

theorem finite_test {E : Type u} [AddCommGroup E] [Module Coefficient.{u} E]
    [FiniteDimensional Coefficient.{u} E] (hy : OnUnitarySpectrum Y)
    (r : J K n →* Module.End Coefficient.{u} E)
    (hr : ∀ z, ∀ᶠ f : FiniteGL K n in 𝓝 1, ∀ hf : f ∈ FiniteLevel.Basics K n,
      r (1,⟨f,hf⟩) z = z) (z : E)
    (p : E →ₗ[Coefficient.{u}] X.V) (hp : ∀ j y, p (r j y) = compactRep X j (p y)) :
    ∃ V : Submodule Coefficient.{u} Y.V, FiniteDimensional Coefficient.{u} V ∧
    ∀ P : X.V →ₗ[Coefficient.{u}] Y.V, (∀ j x, P (compactRep X j x) = compactRep Y j (P x)) →
      P (p z) ∈ V := by
  have hb := unit_bounds hy
  obtain ⟨χ,hc,hu⟩ := hy
  obtain ⟨I,hi,⟨A⟩⟩ := axes Y
  let B := Fin (Module.finrank Coefficient.{u} E)
  let e : Basis B Coefficient.{u} E := Module.finBasis _ _
  have he : ∀ᶠ f : FiniteGL K n in 𝓝 1, ∀ i : B, ∀ hf : f ∈ FiniteLevel.Basics K n,
      r (1,⟨f,hf⟩) (e i) = e i := Filter.eventually_all.mpr fun i ↦ hr (e i)
  have ho : ∀ᶠ f : FiniteGL K n in 𝓝 1, ∀ T : HomSpace Y r, ∀ i : B, ∀ g : Point K n,
      Spectrum.ev (T.val (e i)) (g.1,g.2 * f) = Spectrum.ev (T.val (e i)) g := by
    filter_upwards [(CyclicForms.Journal.basic_open K n).mem_nhds
      (FiniteLevel.Basics K n).one_mem,he] with f hf hh
    intro T i g
    have ht := Spectrum.acts T (e i) g (1,⟨f,hf⟩)
    rw [hh i hf] at ht
    change Spectrum.ev (T.val (e i)) g =
      Spectrum.ev (T.val (e i)) (g.1*1,g.2*f) at ht
    rw [mul_one] at ht
    exact ht.symm
  obtain ⟨t,ht⟩ := Spectrum.separate A hb hc hu (Spectrum.columns Y r e)
    (columns_preserved A r e) ho
  obtain ⟨U,hU,hT⟩ := sampled_range (atAdele Y) (fun j g ↦ g * CompactFamily.inside j) r e t ht z
  refine ⟨U,hU,?_⟩
  intro P h
  have hP : P.comp p ∈ HomSpace Y r := by
    intro j y g
    change value (P (p (r j y))).val g = value (P (p y)).val (g * CompactFamily.inside j)
    rw [hp,h];rfl
  exact hT ⟨_,hP⟩

lemma finite_values (hy : OnUnitarySpectrum Y) (x : X.V) :
    ∃ V : Submodule Coefficient.{u} Y.V, FiniteDimensional Coefficient.{u} V ∧
    ∀ P : X.V →ₗ[Coefficient.{u}] Y.V, (∀ j x, P (compactRep X j x) = compactRep Y j (P x)) →
      P x ∈ V := by
  haveI := cell_finite x
  refine finite_test (E:=cell x) hy (restrictCompact (cell_stable x)) ?_
    ⟨x,cell_mem x⟩ (cell x).subtype (fun _ _ ↦ rfl)
  intro z
  filter_upwards [X.open_stabilizer z.val] with f hf
  intro h
  apply Subtype.ext
  change X.discrete.toMinimal.toInvariant.rotate 1 (finiteRep X f z.val) = _
  rw [map_one,Module.End.one_apply]
  exact hf

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMProjection
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open CompactFamily CompactMultiplicity
open CuspidalTensor CuspidalTensor.Multiplicity
open Jacquet

section Abstract
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]

theorem gram_solve (L : V → V →ₗ[k] k) (σ : k → k)
    (hσ : Function.Injective σ) (h : ∀ y z, σ (L y z) = L z y)
    (hp : ∀ y, L y y = 0 → y = 0)
    (U : Submodule k V) [FiniteDimensional k U] (f : V →ₗ[k] k) :
    ∃ y ∈ U, ∀ z ∈ U, L y z = f z := by
  let B := Fin (Module.finrank k U)
  let b : Basis B k U := Module.finBasis _ _
  let A : U →ₗ[k] (B → k) := LinearMap.pi fun i ↦ (L (b i).val).comp U.subtype
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have hz : (L y.val).comp U.subtype = 0 := by
      apply b.ext
      intro i
      change L y.val (b i).val = 0
      rw [←h,show L (b i).val y.val = 0 from congrFun hy i]
      have he := h 0 0
      simpa using he
    exact Subtype.ext (hp _ (DFunLike.congr_fun hz y))
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [B])).mp hi
  obtain ⟨y,hy⟩ := hs (fun i ↦ σ (f (b i).val))
  have hz : (L y.val).comp U.subtype = f.comp U.subtype := by
    apply b.ext
    intro i
    apply hσ
    change σ (L y.val (b i).val) = _
    rw [h]
    exact congrFun hy i
  exact ⟨y.val,y.property,fun z h ↦ DFunLike.congr_fun hz (⟨z,h⟩ : U)⟩

theorem stable_enlarge (r : G →* Module.End k V)
    (cover : ∀ y : V, ∃ Z : Submodule k V, y ∈ Z ∧ FiniteDimensional k Z ∧ Preserved r Z)
    (U : Submodule k V) [FiniteDimensional k U] :
    ∃ Z : Submodule k V, U ≤ Z ∧ FiniteDimensional k Z ∧ Preserved r Z := by
  let B := Fin (Module.finrank k U)
  let b : Basis B k U := Module.finBasis _ _
  choose Z hz hf hs using cover
  let W (i : B) := Z (b i).val
  haveI (i : B) : FiniteDimensional k (W i) := hf _
  refine ⟨⨆ i,W i,?_,inferInstance,?_⟩
  · intro x hx
    let y : U := ⟨x,hx⟩
    change y.val ∈ _
    rw [←b.sum_repr y,Submodule.coe_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact (le_iSup W i) ((W i).smul_mem _ (hz _))
  · intro g x hx
    refine Submodule.iSup_induction W (motive:=fun y ↦ r g y ∈ ⨆ i,W i) hx
      (fun i y hy ↦ (le_iSup W i) (hs _ g y hy)) ?_ ?_
    · dsimp only;rw [map_zero];exact Submodule.zero_mem _
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz

theorem stable_sup {r : G →* Module.End k V} {U Z : Submodule k V}
    (h : Preserved r U) (h' : Preserved r Z) : Preserved r (U ⊔ Z) := by
  intro g x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,h g _ hy,_,h' g _ hz,(map_add _ _ _).symm⟩

end Abstract

variable (D : Chart K n) (W : Window)

def linearTest (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (x : X.V) :
    Y.V →ₗ[Coefficient.{u}] Coefficient.{u} where
  toFun y := ULift.up (bracket D W y x 1)
  map_add' y z := congrArg ULift.up (bracket_add D W hy hx y z x 1)
  map_smul' c y := congrArg ULift.up (bracket_smul D W c y x 1)

theorem gram (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (U : Submodule Coefficient.{u} Y.V) [FiniteDimensional Coefficient.{u} U] (x : X.V) :
    ∃ y ∈ U, ∀ z ∈ U, bracket D W y z 1 = bracket D W x z 1 := by
  let σ (a : Coefficient.{u}) := (ULift.up (conj a.down) : Coefficient.{u})
  have hi : Function.Injective σ := by
    intro a b e
    exact ULift.ext _ _ ((starRingEnd ℂ).injective (congrArg ULift.down e))
  obtain ⟨y,h,h'⟩ := gram_solve (linearTest D W hy hy) σ hi
    (fun y z ↦ congrArg ULift.up (bracket_star D W z y))
    (fun y hz ↦ bracket_eq_zero D W hy (congrArg ULift.down hz)) U (linearTest D W hx hy x)
  refine ⟨y,h,fun z hz ↦ ?_⟩
  rw [←bracket_star D W z y,←bracket_star D W z x]
  exact congrArg (fun c : Coefficient.{u} ↦ conj c.down) (h' z hz)

theorem gram_unique (hy : OnUnitarySpectrum Y) {U : Submodule Coefficient.{u} Y.V}
    {y w : Y.V} (hy' : y ∈ U) (hw : w ∈ U)
    (h : ∀ z ∈ U, bracket D W y z 1 = bracket D W w z 1) : y = w := by
  apply sub_eq_zero.mp
  apply bracket_eq_zero D W hy
  have he : linearTest D W hy hy (y-w) (y-w) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg ULift.up (h _ (U.sub_mem hy' hw))
  exact congrArg ULift.down he

theorem linear_project (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (U : Submodule Coefficient.{u} Y.V)
    (H : ∀ x : X.V, ∃ y ∈ U, ∀ z ∈ U, bracket D W y z 1 = bracket D W x z 1) :
    ∃ P : X.V →ₗ[Coefficient.{u}] Y.V, ∀ x, P x ∈ U ∧
      ∀ z ∈ U, bracket D W (P x) z 1 = bracket D W x z 1 := by
  choose p hp he using H
  let P : X.V →ₗ[Coefficient.{u}] Y.V :=
    { toFun := p
      map_add' := fun x y ↦ gram_unique D W hy (hp _) (U.add_mem (hp _) (hp _)) fun z hz ↦ by
        rw [he _ _ hz,bracket_add D W hx hy,bracket_add D W hy hy,he _ _ hz,he _ _ hz]
      map_smul' := fun c x ↦ gram_unique D W hy (hp _) (U.smul_mem c (hp _)) fun z hz ↦ by
        rw [he _ _ hz,bracket_smul,bracket_smul,he _ _ hz];rfl }
  exact ⟨P,fun x ↦ ⟨hp x,he x⟩⟩

theorem paired (h : Common X Y) {x x' : X.V} {y y' : Y.V}
    {a : Ambient K n} (hx : ∀ g, sample x' g = sample x (g*a))
    (hy : ∀ g, sample y' g = sample y (g*a)) :
    bracket D W x' y' 1 = bracket D W x y 1 := by
  have he := bracket_translate D W h x y a a
  rw [inv_mul_cancel] at he
  rw [←he,bracket]
  simp only [density,mul_one,hx,hy]

theorem compact_paired (h : Common X Y) (x : X.V) (y : Y.V) (j : J K n) :
    bracket D W (compactRep X j x) y 1 = bracket D W x (compactRep Y j⁻¹ y) 1 := by
  have he := paired D W h (compact_sample j x) (compact_sample j (compactRep Y j⁻¹ y))
  rwa [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at he

theorem finite_project (h : Common X Y) (U : Submodule Coefficient.{u} Y.V)
    [FiniteDimensional Coefficient.{u} U] (hu : Preserved (compactRep Y) U) :
    ∃ P : X.V →ₗ[Coefficient.{u}] Y.V,
      (∀ j x, P (compactRep X j x) = compactRep Y j (P x)) ∧
      ∀ x, P x ∈ U ∧ ∀ z ∈ U, bracket D W (P x) z 1 = bracket D W x z 1 := by
  obtain ⟨P,hP⟩ := linear_project D W h.left h.right U (gram D W h.left h.right U)
  refine ⟨P,?_,hP⟩
  intro j x
  apply gram_unique D W h.right (hP _).1 (hu j _ (hP x).1)
  intro z hz
  rw [(hP _).2 _ hz,compact_paired D W h,compact_paired D W (Common.self h.right),
    (hP _).2 _ (hu _ _ hz)]

theorem project (h : Common X Y) :
    ∃ P : X.V →ₗ[Coefficient.{u}] Y.V,
      ∀ x (z : Y.V), bracket D W (P x) z 1 = bracket D W x z 1 := by
  have H (x : X.V) : ∃ y : Y.V, ∀ z : Y.V, bracket D W y z 1 = bracket D W x z 1 := by
    obtain ⟨U,hU,hp⟩ := finite_values h.right x
    obtain ⟨V,hu,hv,hst⟩ := stable_enlarge (compactRep Y)
      (fun y ↦ ⟨cell y,cell_mem y,cell_finite y,cell_stable y⟩) U
    obtain ⟨P,_,hP⟩ := finite_project D W h V hst
    refine ⟨P x,?_⟩
    intro z
    haveI := cell_finite z
    obtain ⟨Q,hq,hQ⟩ := finite_project D W h (V ⊔ cell z) (stable_sup hst (cell_stable z))
    have eq : P x = Q x := gram_unique D W h.right (hP x).1 (hu (hp Q hq))
      fun y hy ↦ ((hP x).2 y hy).trans ((hQ x).2 y ((show V ≤ V ⊔ cell z from le_sup_left) hy)).symm
    rw [eq]
    exact (hQ x).2 _ ((show cell z ≤ V ⊔ cell z from le_sup_right) (cell_mem z))
  obtain ⟨P,hP⟩ := linear_project D W h.left h.right ⊤ (fun x ↦ by
    obtain ⟨y,hy⟩ := H x
    exact ⟨y,Submodule.mem_top,fun z _ ↦ hy z⟩)
  exact ⟨P,fun x z ↦ (hP x).2 z Submodule.mem_top⟩

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- KMOrthogonal
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open CompactFamily CompactMultiplicity
open CuspidalTensor CuspidalTensor.Multiplicity
theorem derivative_formula (X : ClassicalSpace K n) (r : Arc K n) :
    X.discrete.toMinimal.toInvariant.direction r = diffOp X (deriv (fun t ↦ (r.path t).val) 0) := by
  let F := fun t ↦ (r.path t).val

  apply LinearMap.ext
  intro x
  apply Spectrum.ev_ext
  rintro ⟨d,b⟩
  change _ = Spectrum.ev (operate X (deriv F 0) x) (d,b)
  rw [operate_ev]
  have h : HasDerivAt (fun t ↦ (d * r.path t).val) (d.val * deriv F 0) 0 :=
    (arc_diff r).hasDerivAt.const_mul d.val
  have hc : HasFDerivAt (ambient x b) (fderiv ℝ (ambient x b) d.val) (d * r.path 0).val := by
    rw [r.start,mul_one]
    exact ((Spectrum.chart x b d).differentiableAt (by simp)).hasFDerivAt
  apply HasDerivAt.unique ((X.discrete.toMinimal.toInvariant.derive r x).choose_spec d b)
  exact (hc.comp_hasDerivAt 0 h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (ambient_unit x b (d * r.path t)).symm)


abbrev rotateOp (X : ClassicalSpace K n) := X.discrete.toMinimal.toInvariant.rotate
abbrev arcOp (X : ClassicalSpace K n) := X.discrete.toMinimal.toInvariant.direction

lemma finite_sample (a : FiniteGL K n) (x : X.V) (g : Ambient K n) :
    sample (finiteRep X a x) g = sample x (g * (split K n).symm (1,a)) := by
  rw [sample,sample,map_mul,ContinuousMulEquiv.apply_symm_apply]
  change _ = Spectrum.ev x ((split K n g).1*1,(split K n g).2*a)
  rw [mul_one];rfl

lemma rotate_sample (a : unitary K n) (x : X.V) (g : Ambient K n) :
    sample (rotateOp X a x) g = sample x (g * (split K n).symm (a.val,1)) := by
  rw [sample,sample,map_mul,ContinuousMulEquiv.apply_symm_apply]
  change _ = Spectrum.ev x ((split K n g).1*a.val,(split K n g).2*1)
  rw [mul_one];rfl

structure Symmetries (P : X.V →ₗ[Coefficient.{u}] Y.V) : Prop where
  finite : ∀ a x, P (finiteRep X a x) = finiteRep Y a (P x)
  compact : ∀ a x, P (rotateOp X a x) = rotateOp Y a (P x)
  derived : ∀ a x, P (arcOp X a x) = arcOp Y a (P x)

theorem Symmetries.bijective {P : X.V →ₗ[Coefficient.{u}] Y.V} (h : Symmetries P)
    (hp : P ≠ 0) : Function.Bijective P := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine (X.discrete.toMinimal.joint (LinearMap.ker P) ?_ ?_ ?_).resolve_right
      (fun he ↦ hp (LinearMap.ker_eq_top.mp he))
    · intro g x hx
      exact (h.finite g x).trans (by change P x = 0 at hx; rw [hx,map_zero])
    · intro k x hx
      exact (h.compact k x).trans (by rw [LinearMap.mem_ker.mp hx,map_zero])
    · rintro _ ⟨r,rfl⟩ x hx
      exact (h.derived r x).trans (by rw [LinearMap.mem_ker.mp hx,map_zero])
  · apply LinearMap.range_eq_top.mp
    refine (Y.discrete.toMinimal.joint (LinearMap.range P) ?_ ?_ ?_).resolve_left
      (fun he ↦ hp (LinearMap.range_eq_bot.mp he))
    · rintro g _ ⟨x,rfl⟩;exact ⟨_,h.finite g x⟩
    · rintro g _ ⟨x,rfl⟩;exact ⟨_,h.compact g x⟩
    · rintro _ ⟨r,rfl⟩ _ ⟨x,rfl⟩;exact ⟨_,h.derived r x⟩

variable (D : Chart K n) (W : Window)

lemma finite_paired (h : Common X Y) (x : X.V) (y : Y.V) (j : FiniteGL K n) :
    bracket D W (finiteRep X j x) y 1 = bracket D W x (finiteRep Y j⁻¹ y) 1 := by
  have he := paired D W h (finite_sample j x) (finite_sample j (finiteRep Y j⁻¹ y))
  rwa [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at he

lemma rotate_paired (h : Common X Y) (x : X.V) (y : Y.V) (j : unitary K n) :
    bracket D W (rotateOp X j x) y 1 = bracket D W x (rotateOp Y j⁻¹ y) 1 := by
  have he := paired D W h (rotate_sample j x) (rotate_sample j (rotateOp Y j⁻¹ y))
  rwa [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at he

theorem project_symmetries (h : Common X Y)
    {P : X.V →ₗ[Coefficient.{u}] Y.V}
    (hP : ∀ x (z : Y.V), bracket D W (P x) z 1 = bracket D W x z 1) : Symmetries P := by
  have ext (y z : Y.V) (he : ∀ w : Y.V, bracket D W y w 1 = bracket D W z w 1) : y = z :=
    gram_unique D W h.right (U:=⊤) Submodule.mem_top Submodule.mem_top fun w _ ↦ he w
  constructor
  · intro j x;apply ext;intro y
    rw [hP,finite_paired D W h,finite_paired D W (Common.self h.right),hP]
  · intro j x;apply ext;intro y
    rw [hP,rotate_paired D W h,rotate_paired D W (Common.self h.right),hP]
  · intro j x;apply ext;intro y
    rw [arcOp,arcOp,derivative_formula,derivative_formula,hP,
      bracket_skew D W h,bracket_skew D W (Common.self h.right),hP]

theorem project_equiv (h : Common X Y) {x : X.V} {y : Y.V}
    (hb : bracket D W x y 1 ≠ 0) :
    ∃ e : X.V ≃ₗ[Coefficient.{u}] Y.V, Symmetries e.toLinearMap := by
  obtain ⟨P,hP⟩ := project D W h
  have hp : P ≠ 0 := by
    intro he
    apply hb
    rw [←hP,he,LinearMap.zero_apply]
    exact congrArg ULift.down (map_zero (linearTest D W h.right h.right y))
  have ha := project_symmetries D W h hP
  exact ⟨LinearEquiv.ofBijective P (ha.bijective hp),ha⟩

lemma equiv_finite (χ : ClassChar K) (a : FiniteGL K n) (x : X.V) :
    finiteRep (X.twist χ) a (Unitarize.equiv X χ x) =
      ((Change.character (n:=n) χ).factor (1,a)).val •
        Unitarize.equiv X χ (finiteRep X a x) := by
  apply Subtype.ext
  exact Change.translate_pull (Change.character χ) x.val a

lemma equiv_compact (χ : ClassChar K) (a : unitary K n) (x : X.V) :
    rotateOp (X.twist χ) a (Unitarize.equiv X χ x) =
      ((Change.character (n:=n) χ).factor (a.val,1)).val •
        Unitarize.equiv X χ (rotateOp X a x) := by
  apply Subtype.ext
  exact Change.shift_pull (Change.character χ) x.val a.val

lemma equiv_derived (χ : ClassChar K) (a : Arc K n) (x : X.V) :
    arcOp (X.twist χ) a (Unitarize.equiv X χ x) =
      Unitarize.equiv X χ (arcOp X a x) := by
  apply Spectrum.ev_ext; rintro ⟨d,b⟩
  have h := ((X.twist χ).discrete.toMinimal.toInvariant.derive a
    (Unitarize.equiv X χ x)).choose_spec d b
  have h' := Change.derivative_pull (Change.character χ) a a (fun _ ↦ rfl)
    ((X.discrete.toMinimal.toInvariant.derive a x).choose_spec)
  exact h.unique (h' d b)

theorem untwist (χ : ClassChar K) (e : (X.twist χ).V ≃ₗ[Coefficient.{u}] (Y.twist χ).V)
    (h : Symmetries (X:=X.twist χ) (Y:=Y.twist χ) e.toLinearMap) :
    ∃ d : X.V ≃ₗ[Coefficient.{u}] Y.V, Symmetries d.toLinearMap := by
  let U := Unitarize.equiv X χ
  let V := Unitarize.equiv Y χ
  let d := (U.trans e).trans V.symm
  have hd (x : X.V) : V (d x) = e (U x) := V.apply_symm_apply _
  refine ⟨d,?_,?_,?_⟩
  · intro a x
    apply V.injective
    change V (d (finiteRep X a x)) = V (finiteRep Y a (d x))
    rw [hd]
    have he := h.finite a (U x)
    change e (finiteRep (X.twist χ) a (Unitarize.equiv X χ x)) =
      finiteRep (Y.twist χ) a (e (U x)) at he
    rw [←hd,equiv_finite,show V = Unitarize.equiv Y χ from rfl,equiv_finite,map_smul] at he
    exact smul_right_injective _ (Units.ne_zero _) he
  · intro a x
    apply V.injective
    change V (d (rotateOp X a x)) = V (rotateOp Y a (d x))
    rw [hd]
    have he := h.compact a (U x)
    change e (rotateOp (X.twist χ) a (Unitarize.equiv X χ x)) =
      rotateOp (Y.twist χ) a (e (U x)) at he
    rw [←hd,equiv_compact,show V = Unitarize.equiv Y χ from rfl,equiv_compact,map_smul] at he
    exact smul_right_injective _ (Units.ne_zero _) he
  · intro a x
    apply V.injective
    change V (d (arcOp X a x)) = V (arcOp Y a (d x))
    rw [hd]
    have he := h.derived a (U x)
    change e (arcOp (X.twist χ) a (Unitarize.equiv X χ x)) =
      arcOp (Y.twist χ) a (e (U x)) at he
    rw [←hd,equiv_derived,show V = Unitarize.equiv Y χ from rfl,equiv_derived] at he
    exact he

open CyclicForms CyclicForms.Journal

theorem orthogonal (A B : IntegralSpace K n) (hg : growth A = growth B)
    (hh : Common (Estimate.normalize A) (Estimate.normalize B))
    (hne : ¬Isomorphic (K:=K) ⟨n,A⟩ ⟨n,B⟩)
    (x : (Estimate.normalize A).V) (y : (Estimate.normalize B).V) :
    bracket D W x y 1 = 0 := by
  by_contra hn
  apply hne
  obtain ⟨e,he⟩ := project_equiv D W hh hn
  let χ := Modulus.power K (Incomplete.rate A)
  have ht : ∃ e : (A.read.twist χ).V ≃ₗ[Coefficient.{u}] (B.read.twist χ).V,
      Symmetries (X:=A.read.twist χ) (Y:=B.read.twist χ) e.toLinearMap := by
    have h : ∃ e : (Estimate.normalize A).V ≃ₗ[Coefficient.{u}] (Estimate.normalize B).V,
        Symmetries e.toLinearMap := ⟨e,he⟩
    unfold Estimate.normalize at h
    rw [←Incomplete.rate_eq hg] at h
    exact h
  obtain ⟨f,hf⟩ := ht
  obtain ⟨d,hd⟩ := untwist χ f hf
  exact ⟨n,A,B,rfl,rfl,d,hd.finite,hd.compact,hd.derived⟩

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMEnergy
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}

variable (D : Chart K n) (W : Window)

def size (x : X.V) := Real.sqrt (bracket D W x x 1).re

lemma size_nonneg (x : X.V) : 0 ≤ size D W x := Real.sqrt_nonneg _

lemma size_pos (hx : OnUnitarySpectrum X) {x : X.V} (h : x ≠ 0) :
    0 < size D W x := Real.sqrt_pos.mpr (bracket_pos D W hx h)

lemma size_zero : size D W (0 : X.V) = 0 := by
  have h : bracket D W (0 : X.V) (0 : X.V) 1 = 0 := by
    simp [bracket,density,sample,Spectrum.ev,value]
  rw [size,h,Complex.zero_re,Real.sqrt_zero]

lemma size_sq (x : X.V) : size D W x ^ 2 = (bracket D W x x 1).re := by
  apply Real.sq_sqrt
  rw [bracket_eq,Complex.ofReal_re]
  exact integral_nonneg fun g ↦ mul_nonneg (W.nonneg _) (sq_nonneg _)

lemma size_eq (x : X.V) : bracket D W x x 1 = (size D W x ^ 2 : ℝ) := by
  rw [size_sq,bracket_eq,Complex.ofReal_re]

def movedSquare (W : Window) (x : X.V) (a g : Ambient K n) :=
  W.w (level g) * ‖sample x (g*a)‖ ^ 2

lemma movedSquare_eq (x : X.V) (a g : Ambient K n) :
    movedSquare W x a g =
      (W.lifted (level g)*sample x (g*a)*conj (sample x (g*a))).re := by
  rw [Window.lifted,mul_assoc,Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  rfl

lemma movedSquare_integrable (hx : OnUnitarySpectrum X) (x : X.V) (a : Ambient K n) :
    Integrable (movedSquare W x a) D.μ := by
  simp only [funext (movedSquare_eq W x a)]
  exact (translated_integrable D W (Common.self hx) x x a a).re

lemma movedSquare_integral (hx : OnUnitarySpectrum X) (x : X.V) (a : Ambient K n) :
    ∫ g, movedSquare W x a g ∂D.μ = size D W x ^ 2 := by
  simp only [movedSquare_eq]
  have ht := integral_re (translated_integrable D W (Common.self hx) x x a a)
  rw [bracket_translate D W (Common.self hx),inv_mul_cancel] at ht
  rw [size_sq];exact ht

lemma cauchy_bound (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) (a : Ambient K n) :
    ‖bracket D W x y a‖ ≤ size D W x * size D W y := by
  by_cases h : x = 0
  · subst x; simp [bracket,density,sample,Spectrum.ev,value,size_zero]
  by_cases h' : y = 0
  · subst y; simp [bracket,density,sample,Spectrum.ev,value,size_zero]
  let p := size D W x
  let q := size D W y
  have hp : 0 < p := size_pos D W hx h
  have hq : 0 < q := size_pos D W hy h'
  have hu := (movedSquare_integrable D W hx x 1).const_mul (q^2)
  have hv := (movedSquare_integrable D W hy y a).const_mul (p^2)
  apply le_of_mul_le_mul_left _ (show 0 < 2*p*q by positivity)
  calc
    _ ≤ 2*p*q * (∫ g, ‖density W x y a g‖ ∂D.μ) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ ∫ g, (q^2*movedSquare W x 1 g + p^2*movedSquare W y a g) ∂D.μ := by
      rw [←integral_const_mul]
      refine integral_mono (((density_integrable D W hx hy x y a).norm).const_mul _) (hu.add hv) ?_
      intro g
      simp only [density,Window.lifted,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (W.nonneg _),Complex.norm_conj,movedSquare,mul_one]
      nlinarith only [mul_nonneg (W.nonneg (level g))
        (sq_nonneg (q * ‖sample x g‖ - p * ‖sample y (g*a)‖))]
    _ = _ := by
      rw [integral_add hu hv,integral_const_mul,integral_const_mul,
        movedSquare_integral D W hx,movedSquare_integral D W hy]
      dsimp only [p,q];ring

lemma size_add (hx : OnUnitarySpectrum X) (x y : X.V) :
    size D W (x+y) ≤ size D W x + size D W y := by
  by_cases h : x+y = 0
  · rw [h,size_zero]
    exact add_nonneg (size_nonneg _ _ _) (size_nonneg _ _ _)
  apply le_of_mul_le_mul_right _ (size_pos D W hx h)
  rw [←sq,size_sq,bracket_add D W hx hx,Complex.add_re,add_mul]
  exact add_le_add ((Complex.re_le_norm _).trans (cauchy_bound D W hx hx _ _ _))
    ((Complex.re_le_norm _).trans (cauchy_bound D W hx hx _ _ _))

lemma size_smul (hx : OnUnitarySpectrum X) (c : Coefficient.{u}) (x : X.V) :
    size D W (c • x) ≤ ‖c.down‖ * size D W x := by
  by_cases h : c • x = 0
  · rw [h,size_zero]
    exact mul_nonneg (norm_nonneg _) (size_nonneg _ _ _)
  apply le_of_mul_le_mul_right _ (size_pos D W hx h)
  rw [←sq,size_sq,bracket_smul,mul_assoc]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (cauchy_bound D W hx hx _ _ _) (norm_nonneg _)

lemma size_real (hx : OnUnitarySpectrum X) (c : ℝ) (x : X.V) :
    size D W (c • x) ≤ |c| * size D W x := by
  have he := size_smul D W hx (ULift.up (c : ℂ)) x
  rw [ULift.down_up,Complex.norm_real,Real.norm_eq_abs] at he
  exact he

lemma size_sum (hx : OnUnitarySpectrum X) {I : Type*} (s : Finset I) (x : I → X.V) :
    size D W (∑ i ∈ s, x i) ≤ ∑ i ∈ s, size D W (x i) := by
  induction s using Finset.induction with
  | empty => simp [size_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (size_add D W hx _ _).trans (add_le_add_left ih _)

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}

variable (D : Chart K n) (W : Window) {I : Type} [Fintype I]

lemma bracket_sum (hx : OnUnitarySpectrum X) (x : I → X.V) (y : X.V) :
    bracket D W (∑ i, x i) y 1 = ∑ i, bracket D W (x i) y 1 := by
  let f : X.V →+ ℂ := { toFun := fun z ↦ bracket D W z y 1,
                         map_zero' := congrArg ULift.down (map_zero (linearTest D W hx hx y)),
                         map_add' := fun a b ↦ bracket_add D W hx hx a b y 1 }
  exact map_sum f x _

lemma lap_eq (hx : OnUnitarySpectrum X) (x : X.V) (B : I → Mat K n) :
    (bracket D W (lap X B x) x 1).re = -∑ i, size D W (diffOp X (B i) x)^2 := by
  unfold lap
  rw [LinearMap.sum_apply,bracket_sum D W hx]
  simp only [Module.End.mul_apply,bracket_skew D W (Common.self hx),Finset.sum_neg_distrib,
    Complex.neg_re,Complex.re_sum,size_sq]

lemma lap_estimate (hx : OnUnitarySpectrum X) (A : Axes X I) (x : X.V)
    {R : ℝ} (hR : 0 ≤ R) (h : size D W x ≤ R)
    (hs : ∀ i, size D W (diffOp X (A.skew i) x) ≤ R) (j : I) :
    size D W (diffOp X (A.dirs j) x) ≤
      Real.sqrt (‖A.constant.down‖ + Fintype.card I) * R := by
  have e := lap_eq D W hx x A.dirs
  rw [A.formula,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    bracket_add D W hx hx,bracket_smul,Complex.add_re,lap_eq D W hx,size_eq,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at e
  have hc := (Complex.abs_re_le_norm A.constant.down)
  have ha := mul_le_mul (neg_le_abs _ |>.trans hc)
    (pow_le_pow_left₀ (size_nonneg D W x) h 2) (sq_nonneg _) (norm_nonneg _)
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦
    pow_le_pow_left₀ (size_nonneg D W _) (hs i) 2)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
  have hj := Finset.single_le_sum (f:=fun i ↦ size D W (diffOp X (A.dirs i) x)^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  dsimp only at hj
  linarith only [e,ha,hb,hj]

lemma size_combo (hx : OnUnitarySpectrum X) {R : ℝ}
    (x : I → X.V) (c : I → Coefficient.{u}) (h : ∀ i, size D W (x i) ≤ R) :
    size D W (∑ i,c i • x i) ≤ (∑ i, ‖(c i).down‖)*R := by
  rw [Finset.sum_mul]
  exact (size_sum D W hx _ _).trans (Finset.sum_le_sum fun i _ ↦
    (size_smul D W hx _ _).trans (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)))

def letters (A : Axes X I) (Z : Mat K n) : Option I → Mat K n
  | none => Z
  | some i => A.dirs i

lemma combine (X : ClassicalSpace K n) (B : I → Mat K n) (Z : Mat K n) (c : I → ℝ)
    (h : ∑ i,c i • B i = Z) (x : X.V) :
    diffOp X Z x = ∑ i, (ULift.up (c i : ℂ) : Coefficient.{u}) • diffOp X (B i) x := by
  rw [←h,map_sum,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply]
  rfl

lemma step_constant (hx : OnUnitarySpectrum X) (A : Axes X I) (Z : Mat K n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : X.V) (R : ℝ), 0 ≤ R → size D W x ≤ R →
      (∀ i, size D W (diffOp X (A.skew i) x) ≤ R) →
      ∀ j, size D W (diffOp X (letters A Z j) x) ≤ C * R := by
  obtain ⟨c,hc⟩ := A.span Z
  let B := Real.sqrt (‖A.constant.down‖ + Fintype.card I)
  let b (i : I) : Coefficient.{u} := ULift.up (c i : ℂ)
  let T := ∑ i, ‖(b i).down‖
  refine ⟨max 1 (max (T*B) B),le_max_left _ _,?_⟩
  intro x R hR h hs j
  have hu (i : I) := lap_estimate D W hx A x hR h hs i
  cases j with
  | none =>
    rw [letters,combine X A.dirs Z c hc]
    refine (size_combo D W hx _ b hu).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hR
  | some i =>
    exact (hu i).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hR)

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMWords
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open CompactFamily CompactMultiplicity
open CuspidalTensor CuspidalTensor.Multiplicity
open Jacquet

variable {I : Type} [Fintype I]

lemma stable_tangent {U : Submodule Coefficient.{u} X.V}
    [FiniteDimensional Coefficient.{u} U] (h : Preserved (compactRep X) U)
    {H : Mat K n} (hh : ∀ t, orbit H t ∈ unitary K n)
    (x : X.V) (hx : x ∈ U) : diffOp X H x ∈ U := by
  have hs : U.subtype ∈ HomSpace (E:=U) X (restrictCompact h) := fun _ _ _ ↦ rfl
  obtain ⟨y,hy⟩ := Spectrum.stable_deriv (X:=X) (E:=U) (b:=restrictCompact h) hh ⟨x,hx⟩
  have he : diffOp X H x = y.val := hy ⟨_,hs⟩
  rw [he];exact y.property

lemma present {k V : Type u} [Field k] [AddCommGroup V] [Module k V] (x : V)
    (U : Submodule k V) [FiniteDimensional k U] (h : x ∈ U) :
    ∃ (B : Type) (_ : Fintype B) (b : B → V), x ∈ Set.range b ∧
      (∀ j, b j ∈ U) ∧ ∀ z ∈ U, ∃ c : B → k, ∑ i,c i • b i = z := by
  let A := Fin (Module.finrank k U)
  let t : Basis A k U := Module.finBasis _ _
  let b : Option A → V := fun i ↦ i.elim x (fun a ↦ (t a).val)
  refine ⟨Option A,inferInstance,b,⟨none,rfl⟩,?_,?_⟩
  · rintro (_|i); exact h;exact (t i).property
  intro z hz
  let y : U := ⟨z,hz⟩
  refine ⟨fun i ↦ i.elim 0 (t.repr y),?_⟩
  rw [Fintype.sum_option]
  have ht := congrArg U.subtype (t.sum_repr y)
  rw [map_sum] at ht
  simp only [Option.elim_none,Option.elim_some,zero_smul,zero_add]
  exact ht

lemma skew_basis (A : Axes X I) (x : X.V) :
    ∃ (B : Type) (_ : Fintype B) (b : B → X.V), x ∈ Set.range b ∧
      ∀ i j, ∃ c : B → Coefficient.{u}, ∑ k,c k • b k = diffOp X (A.skew i) (b j) := by
  haveI := cell_finite x
  obtain ⟨B,hB,b,h,hb,hs⟩ := present x (cell x) (cell_mem x)
  exact ⟨B,hB,b,h,fun i j ↦ hs _
    (stable_tangent (cell_stable x) (A.compact i) _ (hb j))⟩

def actionWord (A : Axes X I) (Z : Mat K n) (l : List (Option I)) : Ops X :=
  (l.map (fun i ↦ diffOp X (letters A Z i))).prod

lemma action_nil (A : Axes X I) (Z : Mat K n) (x : X.V) : actionWord A Z [] x = x := rfl

lemma action_cons (A : Axes X I) (Z : Mat K n) (i : Option I)
    (l : List (Option I)) (x : X.V) :
    actionWord A Z (i::l) x = diffOp X (letters A Z i) (actionWord A Z l x) := rfl

lemma action_append (A : Axes X I) (Z : Mat K n) (l r : List (Option I)) (x : X.V) :
    actionWord A Z (l ++ r) x = actionWord A Z l (actionWord A Z r x) := by
  rw [actionWord,actionWord,actionWord,List.map_append,List.prod_append,Module.End.mul_apply]

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}

variable (D : Chart K n) (W : Window)
variable {I B : Type} [Fintype I] [Fintype B]

lemma commute (X : ClassicalSpace K n) (A B : Mat K n) (x : X.V) :
    diffOp X A (diffOp X B x) = diffOp X B (diffOp X A x) + diffOp X (A*B-B*A) x := by
  rw [lie_action,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply]
  abel

lemma skew_constant (hx : OnUnitarySpectrum X) (A : Axes X I) (Z : Mat K n) (b : B → X.V)
    (hb : ∀ i j, ∃ c : B → Coefficient.{u}, ∑ k,c k • b k = diffOp X (A.skew i) (b j)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (M : ℝ), 0 ≤ M →
      (∀ l : List (Option I), l.length = m → ∀ j, size D W (actionWord A Z l (b j)) ≤ M) →
      ∀ (l : List (Option I)), l.length = m → ∀ i j,
        size D W (diffOp X (A.skew i) (actionWord A Z l (b j))) ≤ ((m:ℝ)+1)*C*M := by
  let H := fun i k ↦ A.skew i * letters A Z k - letters A Z k * A.skew i
  choose c hc using hb
  choose r hr using fun i k ↦ A.span (H i k)
  let f (i) (k) (t) : Coefficient.{u} := ULift.up (r i k t : ℂ)
  obtain ⟨P,hP⟩ := Finite.bddAbove_range (fun u : I × B ↦ ∑ t, ‖(c u.1 u.2 t).down‖)
  obtain ⟨Q,hQ⟩ := Finite.bddAbove_range (fun u : I × Option I ↦ ∑ t, ‖(f u.1 u.2 t).down‖)
  let C := max 1 (max P Q)
  have h1 : 1 ≤ C := le_max_left _ _
  have hC (i j) : ∑ t, ‖(c i j t).down‖ ≤ C :=
    (show _ ≤ P from hP ⟨(i,j),rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hF (i k) : ∑ t, ‖(f i k t).down‖ ≤ C :=
    (show _ ≤ Q from hQ ⟨(i,k),rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,h1,?_⟩
  intro m M hM hm l hl i j
  have aux (u v : List (Option I)) (he : u.length + v.length = m) :
      size D W (actionWord A Z u (diffOp X (A.skew i) (actionWord A Z v (b j)))) ≤
        ((v.length:ℝ)+1)*C*M := by
    induction v generalizing u with
    | nil =>
      have hu : u.length = m := by simpa using he
      rw [action_nil,←hc,map_sum]
      simp only [map_smul,List.length_nil,Nat.cast_zero,zero_add,one_mul]
      exact (size_combo D W hx _ _ (hm u hu)).trans (mul_le_mul_of_nonneg_right (hC i j) hM)
    | cons k v ih =>
      have hu : (u++[k]).length + v.length = m := by
        rw [List.length_append,List.length_singleton];rw [List.length_cons] at he;omega
      have hV := ih _ hu
      rw [action_append,action_cons,action_nil] at hV
      have hU (t : I) := hm (u ++ (some t :: v)) (by
        rw [List.length_append,List.length_cons];exact he) j
      simp only [action_append,action_cons,letters] at hU
      have hL :
          size D W (actionWord A Z u (diffOp X (H i k) (actionWord A Z v (b j)))) ≤ C*M := by
        rw [combine X A.dirs (H i k) (r i k) (hr i k),map_sum]
        simp only [map_smul]
        exact (size_combo D W hx _ _ hU).trans (mul_le_mul_of_nonneg_right (hF i k) hM)
      rw [action_cons,commute,map_add]
      apply (size_add D W hx _ _).trans
      refine (add_le_add hV hL).trans ?_
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)
  have ha := aux [] l (by simp [hl])
  rwa [action_nil,hl] at ha

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}

variable (D : Chart K n) (W : Window)

theorem factorial_control (hx : OnUnitarySpectrum X) (x : X.V) (Z : Mat K n) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧ ∀ m : ℕ,
      size D W ((diffOp X Z ^ m) x) ≤ M * R ^ m * (m.factorial : ℝ) := by
  obtain ⟨I,hI,⟨A⟩⟩ := axes X
  obtain ⟨B,hB,b,⟨j,rfl⟩,hb⟩ := skew_basis A x
  obtain ⟨C,hC,hc⟩ := skew_constant D W hx A Z b hb
  obtain ⟨L,hL,hl⟩ := step_constant D W hx A Z
  obtain ⟨M₀,hM₀⟩ := Finite.bddAbove_range fun i ↦ size D W (b i)
  let M := max 1 M₀
  let R := L * C
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR : 0 < R := mul_pos (by linarith) (by linarith)
  let bound (m : ℕ) := M * R ^ m * (m.factorial : ℝ)
  have step (m : ℕ) : bound (m+1) = L * (((m:ℝ)+1)*C*bound m) := by
    simp only [bound,R,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  have aux (m : ℕ) (l : List (Option I)) (h : l.length = m) (i : B) :
      size D W (actionWord A Z l (b i)) ≤ bound m := by
    induction m generalizing l i with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.mp h
      simp only [action_nil,bound,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
      exact (show _ ≤ M₀ from hM₀ (Set.mem_range_self i)).trans (le_max_right _ _)
    | succ m ih =>
      obtain _|⟨k,l⟩ := l
      · simp at h
      have h' : l.length = m := Nat.succ.inj h
      have hm : 0 ≤ bound m := by unfold bound;positivity
      have ha : bound m ≤ ((m:ℝ)+1)*C*bound m :=
        le_mul_of_one_le_left hm (one_le_mul_of_one_le_of_one_le (by simp) hC)
      rw [action_cons,step]
      apply hl _ _ (hm.trans ha) ((ih l h' i).trans ha)
      intro t
      exact hc m _ hm (fun r hr j ↦ by
        clear i
        exact ih r hr j) l h' t i
  refine ⟨M,R,hM,hR,fun m ↦ ?_⟩
  have he (s : ℕ) : actionWord A Z (List.replicate s none) = diffOp X Z ^ s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [List.replicate_succ,pow_succ']
      exact congrArg (diffOp X Z * ·) ih
  rw [←he]
  exact aux m _ (List.length_replicate ..) j

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end
