import CoreBatch19276
import CoreBatch19247
import CPTrace
import CoreBatch19241


-- KMScaledBox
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
open scoped NNReal

lemma row_le_scale (c : Ambient K n) (i : Ix.{u} n) :
    ‖(split K n c).1.val i‖ ≤ scale c := by
  let A := (split K n c).1.val
  refine le_trans ?_ (scale_norm c)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  change (‖A i j‖₊:ℝ) ≤ (‖A‖₊:ℝ)
  have h : ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact (Finset.single_le_sum (f:=fun k ↦ ‖A i k‖₊) (fun _ _ ↦ bot_le)
      (Finset.mem_univ j)).trans (Finset.le_sup (f:=fun r ↦ ∑ k, ‖A r k‖₊) (Finset.mem_univ i))
  exact h

lemma row_scale (c : Ambient K n) (x : Row K n) :
    ‖arch (move c x)‖ ≤ n * ‖arch x‖ * scale c := by
  rw [arch_move]
  change ‖arch x ᵥ* (split K n c).1.val‖ ≤ _
  rw [vecMul_eq_sum,mul_assoc,←nsmul_eq_mul]
  have e : n = Finset.univ.card (α:=Ix.{u} n) := by
    rw [Finset.card_univ,Fintype.card_ulift,Fintype.card_fin]
  conv_rhs => lhs;rw [e]
  rw [←Finset.sum_const]
  apply norm_sum_le_of_le
  intro i _
  exact (norm_smul_le (arch x i) ((split K n c).1.val i)).trans
    (mul_le_mul (norm_le_pi_norm (arch x) i) (row_le_scale c i) (norm_nonneg _) (norm_nonneg _))

set_option maxHeartbeats 1300000 in
lemma move_compact {C : Set (FiniteGL K n)} (hC : IsCompact C)
    {D : Set (Row K n)} (hD : IsCompact D) :
    ∃ E : Set (Ultr K n), IsCompact E ∧ ∀ g : Ambient K n, Reduced (split K n g) →
      ∀ c : Ambient K n, (split K n c).2 ∈ C → ∀ x ∈ D,
        ultr (move (g*c) x) ∈ E := by
  obtain ⟨A,hA,ha⟩ := compact_finite_part K n
  let p := fun q : (FiniteGL K n) × Row K n ↦ move q.1 (ultr q.2)
  have hp : Continuous p := by
    have ht : Continuous (fun q : FiniteGL K n × Row K n ↦ (q.1,ultr q.2)) :=
       continuous_fst.prodMk (ultr_cont.comp continuous_snd)
    have H := (move_cont (R:=FiniteRing K) (I:=Ix.{u} n)).comp ht
    exact H
  refine ⟨_,((hA.mul hC).prod hD).image hp,fun g hg c hc x hx ↦ ?_⟩
  rw [ultr_move,map_mul,Prod.snd_mul]
  exact ⟨(_,x),⟨Set.mul_mem_mul (ha _ hg) hc,hx⟩,rfl⟩

set_option maxHeartbeats 1550000 in
lemma row_scaled_support (T : Test K n) {C : Set (FiniteGL K n)} (hC : IsCompact C)
    {D : Set (Row K n)} (hD : IsCompact D) :
    ∃ E : Set (Row K n), IsCompact E ∧ ∀ g : Ambient K n, Reduced (split K n g) →
      ∀ c : Ambient K n, (split K n c).2 ∈ C → ∀ x, T.eval x ≠ 0 → ∀ y ∈ D,
        move (flow K n (logHeight (split K n g) + Real.log (scale c))) (x + move (g*c) y) ∈ E := by
  obtain ⟨A,hA,ha⟩ := move_compact hC hD
  obtain ⟨L,hL⟩ := T.compactA.isCompact.isBounded.exists_norm_le
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn arch_cont.continuousOn
  let R := max L 0 + n * (n * max M 0)
  have hc := compact_rectangle (isCompact_closedBall (0:Arch K n) R) (T.compactF.isCompact.add hA)
  refine ⟨_,hc,fun g hg c h' x hx y hy ↦ ?_⟩
  have hu : T.φ (arch x) ≠ 0 ∧ T.ψ (ultr x) ≠ 0 := mul_ne_zero_iff.mp hx
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right,flow_arch_norm,map_add]
    let H := logHeight (split K n g)
    have hh : 1 ≤ Real.exp H := Real.one_le_exp (logHeight_nonneg _)
    have hs := scale_ge c
    have hx' := (hL (arch x) (subset_tsupport _ hu.1)).trans (le_max_left L 0)
    have hy' := (hM y hy).trans (le_max_left M 0)
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),Real.exp_add,Real.exp_log (scale_pos _)]
    rw [move_mul]
    refine (norm_add_le _ _).trans ?_
    change ‖arch x‖ + ‖arch (move c (move g y))‖ ≤ (Real.exp H * scale c) * R
    unfold R
    rw [mul_add]
    refine add_le_add (hx'.trans (le_mul_of_one_le_left (le_max_right _ _)
      (one_le_mul_of_one_le_of_one_le hh hs))) ?_
    refine (row_scale _ _).trans ?_
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (arch_norm g y)
      (Nat.cast_nonneg n)) (scale_pos c).le
    refine hp.trans ?_
    calc
      _ ≤ n * (n * max M 0 * Real.exp H) * scale c := by gcongr
      _ = _ := by ring
  rw [flow_ultr,map_add]
  exact Set.add_mem_add (subset_tsupport T.ψ hu.2) (ha _ hg _ h' _ hy)

end Angular
end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
theorem mass_scaled (T : Test K n) {C : Set (FiniteGL K n)} (hC : IsCompact C) (B : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : Ambient K n, Reduced (split K n g) →
      ∀ c : Ambient K n, (split K n c).2 ∈ C → level (g*c) ≤ B →
        ‖T.mass (g*c)‖ ≤ A * scale c ^ (dimRow K n) *
          Real.exp (dimRow K n * logHeight (split K n g)) := by
  obtain ⟨D,hd,hD,h,_⟩ := T.good_domain
  let μ := Periodic.add K n
  obtain ⟨E,hE,he⟩ := row_scaled_support T hC hD
  obtain ⟨M,hM⟩ := T.compact_eval.exists_bound_of_continuous T.continuous_eval
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hd' : 0 < μ.real D := ENNReal.toReal_pos (h.measure_ne_zero (NeZero.ne _))
    (ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure) hD.measure_lt_top))
  refine ⟨M * Real.exp B * μ.real E / μ.real D,by positivity,?_⟩
  intro g hg c hc hB
  let H := logHeight (split K n g)
  let R := H + Real.log (scale c)
  let S := move (flow K n R) ⁻¹' E
  have hs : IsCompact S := (move _).toHomeomorph.isCompact_preimage.mpr hE
  have hp := point_bound h hd hD
    (T.positive_support.comp_homeomorph (move (g*c)).toHomeomorph)
    ((move (g*c)).toHomeomorph.isCompact_preimage.mpr hs) hm
    (fun x ↦ by
      change ‖(‖T.eval (move (g*c) x)‖ : ℂ)‖ ≤ M
      rw [Complex.norm_real,norm_norm]; exact hM _)
    (fun x hx y hy ↦ by
      change move (g*c) (x+y) ∈ S
      rw [map_add]
      refine he _ hg _ hc _ (fun hz ↦ hx ?_) _ (subset_closure hy)
      change (‖T.eval (move (g*c) x)‖ : ℂ) = 0
      rw [hz,norm_zero,Complex.ofReal_zero])
  change μ.real D * ‖T.mass (g*c)‖ ≤ M * μ.real (move (g*c) ⁻¹' S) at hp
  rw [shift_mass _ _ hs.measurableSet,←show level (g*c) = logShift (move (g*c)) from rfl,
    show S = move (flow K n R) ⁻¹' E from rfl,shift_mass _ _ hE.measurableSet,
    ←show level (flow K n R) = logShift (move (flow K n R)) from rfl,level_flow] at hp
  have hR : Real.exp (dimRow K n * R) =
      Real.exp (dimRow K n * H) * scale c ^ (dimRow K n) := by
    unfold R
    rw [mul_add,Real.exp_add,Real.exp_nat_mul (Real.log (scale c)) _,Real.exp_log (scale_pos _)]
  rw [hR] at hp
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hd',mul_comm]
  exact hp.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr hB) (by have := scale_pos c;positivity)) hm).trans_eq (by unfold H;ring))
end Angular
end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
lemma spike_cap (T : Test K n) (g : Ambient K n) : ‖T.spike g‖ ≤ ‖T.mass g‖ := by
  have hs : Summable (fun b : Face K n n ↦ ‖T.eval (move g (entire K ∘ b.val))‖) :=
    (T.rows_summable g).norm.subtype _
  rw [←face_sum]
  exact (norm_tsum_le_tsum_norm hs).trans (face_bound _ _)

theorem summand_cap (T : Test K n) {w : ℝ → ℂ} (hw : Weight w)
    (D : Chart K n) (hy : OnUnitarySpectrum Y) (y : Y.V)
    {C : Set (FiniteGL K n)} (hC : IsCompact C) (E : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c : Ambient K n, (split K n c).2 ∈ C → |level c| ≤ E →
      ‖∫ g, summand T w y y c⁻¹ c⁻¹ g ∂D.μ‖ ≤ A * scale c ^ (dimRow K n) := by
  obtain ⟨B,M,hM,hm⟩ := hw.cap
  obtain ⟨P,hP,hp⟩ := mass_scaled T hC B
  obtain ⟨R,hR,hr⟩ := sample_cap hy y
  obtain ⟨L,hL,hl⟩ := sample_rapid hy y (dimRow K n) (B+E)
  have hi : 0 ≤ ∫ g, decay g ∂D.μ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨M*P*R*L*(∫ g, decay g ∂D.μ),by positivity,fun c hc he ↦ ?_⟩
  have ha : Auto (Gamma K n) (summand T w y y c⁻¹ c⁻¹) := by
    intro x g;unfold summand
    rw [level_auto,shifted_auto,Test.spike_auto]
  rw [←D.toDomain.int_shift ha c]
  have hs := scale_pos c
  let Q := M*P*R*L*scale c ^ (dimRow K n)
  refine (norm_integral_le_of_norm_le (D.rapid.const_mul Q) ?_).trans_eq ?_
  swap
  · rw [integral_const_mul]; unfold Q; ring
  filter_upwards [ae_restrict_mem D.measurable] with g hg
  by_cases hn : w (level (g*c)) = 0
  · simp only [summand,hn,zero_mul,norm_zero]
    unfold decay Q;positivity
  obtain ⟨hb,hM'⟩ := hm _ hn
  have hg' : |level g| ≤ B + E := by
    have ht : level g = level (g*c) + -level c := by rw [level_add,add_neg_cancel_right]
    rw [ht]
    exact (abs_add_le _ _).trans (add_le_add hb (by rw [abs_neg];exact he))
  have hr' := D.reduced _ hg
  have hh := (spike_cap _ _).trans (hp g hr' c hc ((le_abs_self _).trans hb))
  simp only [summand,shifted,mul_inv_cancel_right,norm_mul,Complex.norm_conj]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hM' (norm_nonneg _))
    (mul_le_mul (hr g) hh (norm_nonneg _) hR) (by positivity) (by positivity)).trans ?_
  calc
    _ = M*P*R*scale c ^ (dimRow K n) *
        (‖sample y g‖ * Real.exp (dimRow K n * logHeight (split K n g))) := by ring
    _ ≤ M*P*R*scale c ^ (dimRow K n) * (L * decay g) :=
      mul_le_mul_of_nonneg_left (hl _ hr' hg') (by positivity)
    _ = _ := by unfold Q;ring
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMMassEnergy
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
open CyclicForms.Journal.PrimeEval.Terminal
variable (F : Cell K n) (U : Rankin.Stages.Window (F.Q 1))
  (T : Test K n) {p : Ix.{u} n} (hp : idx p+1=n) {a : Ambient K n} (ha : Keeps p a)
  {w : ℝ → ℂ} (hw : Weight w)

include hp ha hw in
theorem energy_shift (D : Chart K n) (hy : OnUnitarySpectrum Y) (y : Y.V)
    (c : Ambient K n) {r : ℝ} (hr : Rescale (F.Q 1) a r) :
    Integrable (densityAt T p w a c c y y) (U.base (Periodic.haar K n)) ∧
    (∫ g, summand T w y y c c g ∂D.μ) =
      (Real.exp r:ℂ) * ∫ g, densityAt T p w a c c y y g ∂U.base (Periodic.haar K n) := by
  have hs := rowTest_fixed T hp hw
  have hf := raw_stage y c
  have hm := hs.measurable hf hf
  have hs' := hs.stationary hf hf F Y.positive
  rw [F.J_final] at hs'
  have h := F.unfolded T D hp hw hy hy y y c c
  rw [F.J_final] at h
  have he := U.orbit_integral (μ:=Periodic.haar K n) 1 (F.Q_laws 1).1.symmetric hr hm hs'
  have hk := (U.orbit_integrable 1 (F.Q_laws 1).1.symmetric hr hm hs').mp (h U).1
  have ht (g : Ambient K n) :
      weighted (rowTest T p w) (raw y c) (raw y c) (a*g*1) =
      densityAt T p w a c c y y g := by
    rw [mul_one,weighted,rowTest,Ascent.pair,raw,densityAt,ha.2,level_add,mul_assoc a g c]
  simp only [ht] at he hk
  exact ⟨hk,(h U).2.2.trans he⟩

def Nonnegative (T : Test K n) := ∀ u, T.eval u = (‖T.eval u‖ : ℂ)

lemma same_nonnegative (hT : Nonnegative T) (p : Ix.{u} n) (a c : Ambient K n)
    (W : Periodic.Window) (r : ℝ) (y : Y.V) (g : Ambient K n) :
    same T p W a c c y y r g = (‖same T p W a c c y y r g‖ : ℂ) := by
  let s := level a + level g - r
  let z := wh y (a*(g*c))
  have he : ‖W.lifted s‖ = W.w s := by
    rw [Periodic.Window.lifted,Complex.norm_real,Real.norm_of_nonneg (W.nonneg _)]
  change W.lifted s * T.eval (g.val p) * (z * conj z) =
    (‖W.lifted s * T.eval (g.val p) * (z * conj z)‖ : ℂ)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,he,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,pow_two,Complex.ofReal_mul,Complex.ofReal_mul]
  simp only [Complex.ofReal_mul]
  exact congrArg (fun v ↦ W.lifted s * v * ((‖z‖ : ℂ) * (‖z‖ : ℂ))) (hT (g.val p))

include hp ha in
theorem energy_bound (hT : Nonnegative T) (W : Periodic.Window) (r : ℝ)
    (hy : OnUnitarySpectrum Y) (y : Y.V)
    {C : Set (FiniteGL K n)} (hC : IsCompact C) (E : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c : Ambient K n, (split K n c⁻¹).2 ∈ C → |level c⁻¹| ≤ E →
      (∫ g, ‖same T p W a c c y y r g‖ ∂U.base (Periodic.haar K n)) ≤
        M * scale c⁻¹ ^ (dimRow K n) := by
  obtain ⟨s,hs⟩ := ha.1.rescale F
  obtain ⟨M,hM,hm⟩ := summand_cap T (shifted_weight W r) (chart K n) hy y hC E
  refine ⟨(Real.exp s)⁻¹*M,by positivity,fun c hc he ↦ ?_⟩
  have h := hm c⁻¹ hc he
  rw [inv_inv,(energy_shift F U T hp ha (shifted_weight W r) (chart K n) hy y c hs).2,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have ht : ‖∫ g, same T p W a c c y y r g ∂U.base (Periodic.haar K n)‖ =
      ∫ g, ‖same T p W a c c y y r g‖ ∂U.base (Periodic.haar K n) := by
    conv_lhs => arg 1; arg 2; ext g; rw [same_nonnegative T hT]
    rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg
      (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [←ht,mul_assoc,le_inv_mul_iff₀ (Real.exp_pos _)]
  exact h
end Angular
end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
open CyclicForms.Journal.PrimeEval.Terminal
variable (F : Cell K n) (U : Rankin.Stages.Window (F.Q 1))
  (T : Test K n) {p : Ix.{u} n} (hp : idx p+1=n) {a : Ambient K n} (ha : Keeps p a)
  (W : Periodic.Window) (r : ℝ) (b : Ambient K n)

lemma apex_term (T : Test K n) (W : Periodic.Window) (p : Ix.{u} n)
    (a b c : Ambient K n) (x : X.V) (y : Y.V) (r : ℝ) (g : Ambient K n) :
    apex T W p a b x r g * wh y (a*g*c) = conj (same T p W a b c x y r g) := by
  simp only [apex,same,densityAt,map_mul,starRingEnd_self_apply,mul_assoc]

include hp ha in
theorem apex_integ (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (x : X.V)
    (y : Y.V) (c : Ambient K n) :
    Integrable (fun g ↦ apex T W p a b x r g * wh y (a*g*c)) (U.base (Periodic.haar K n)) := by
  obtain ⟨s,hs⟩ := ha.1.rescale F
  have hw := shifted_weight W r
  have hi := (energy_shift F U T hp ha hw (chart K n) hx x b hs).1
  have hj := (energy_shift F U T hp ha hw (chart K n) hy y c hs).1
  have hm : Continuous (fun g ↦ apex T W p a b x r g * wh y (a*g*c)) := (apex_cont T W p a b x r).mul ((wh_stage y).cont.comp
    ((continuous_const.mul continuous_id).mul continuous_const))
  refine (hi.norm.add hj.norm).mono' hm.aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
  simp only [apex_term,same,densityAt,norm_mul,Complex.norm_conj,Pi.add_apply]
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith [sq_nonneg (‖wh x (a*(g*b))‖-‖wh y (a*(g*c))‖),
    sq_nonneg ‖wh x (a*(g*b))‖,sq_nonneg ‖wh y (a*(g*c))‖]

include hp ha in
theorem apex_bound (hT : Nonnegative T) (hx : OnUnitarySpectrum X)
    (hy : OnUnitarySpectrum Y) (x : X.V) (y : Y.V)
    {C : Set (FiniteGL K n)} (hC : IsCompact C) (E : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c : Ambient K n, (split K n c⁻¹).2 ∈ C → |level c⁻¹| ≤ E →
      (∫ g, ‖apex T W p a b x r g * wh y (a*g*c)‖ ∂U.base (Periodic.haar K n)) ≤
        M * scale c⁻¹ ^ (dimRow K n) := by
  obtain ⟨s,hs⟩ := ha.1.rescale F
  let μ := U.base (Periodic.haar K n)
  let B := ∫ g, ‖same T p W a b b x x r g‖ ∂μ
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨M,hM,hm⟩ := energy_bound F U T hp ha hT W r hy y hC E
  refine ⟨B+M,add_nonneg hB hM,fun c hc he ↦ ?_⟩
  have hw := shifted_weight W r
  have hi := (energy_shift F U T hp ha hw (chart K n) hx x b hs).1
  have hj := (energy_shift F U T hp ha hw (chart K n) hy y c hs).1
  have hk := apex_integ F U T hp ha W r b hx hy x y c
  rw [add_mul]
  refine (integral_mono hk.norm (hi.norm.add hj.norm) ?_).trans ?_
  · intro g
    simp only [apex_term,same,densityAt,norm_mul,Complex.norm_conj,Pi.add_apply]
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [sq_nonneg (‖wh x (a*(g*b))‖-‖wh y (a*(g*c))‖),
      sq_nonneg ‖wh x (a*(g*b))‖,sq_nonneg ‖wh y (a*(g*c))‖]
  simp only [Pi.add_apply]
  rw [integral_add hi.norm hj.norm]
  exact add_le_add (le_mul_of_one_le_right hB (one_le_pow₀ (scale_ge _))) (hm c hc he)

include hp ha in
theorem apex_observable (hT : Nonnegative T) (hx : OnUnitarySpectrum X)
    (hy : OnUnitarySpectrum Y) (x : X.V) :
    Observable (U.base (Periodic.haar K n)) (apex T W p a b x r) (fun g ↦ a*g) (wh (X:=Y)) := by
  refine ⟨(apex_cont T W p a b x r).measurable,measurable_const.mul measurable_id,
    fun y ↦ (wh_stage y).cont.measurable,apex_integ F U T hp ha W r b hx hy x,?_⟩
  intro y D hD
  obtain ⟨E,hE⟩ := hD.exists_bound_of_continuousOn (level_cont.comp continuous_inv).continuousOn
  obtain ⟨H,hH⟩ := hD.exists_bound_of_continuousOn (scale_cont.comp continuous_inv).continuousOn
  obtain ⟨M,hM,hm⟩ := apex_bound F U T hp ha W r b hT hx hy x y
    (hD.image ((split K n).continuous.snd.comp continuous_inv)) E
  refine ⟨M * max H 0 ^ (dimRow K n),by positivity,fun c hc ↦ ?_⟩
  refine (hm c ⟨c,hc,rfl⟩ (hE c hc)).trans ?_
  have hl : scale c⁻¹ ≤ max H 0 := (le_abs_self _).trans ((hH c hc).trans (le_max_left _ _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos _).le hl _) hM
end Angular
end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ} (B : Fin m → Arc K n V) (b : Ambient K n)

def ConstantFinite (B : Fin m → Arc K n V) :=
  ∀ j t, (split K n ((B j).C t)).2 = 1 ∧ level ((B j).C t) = 0

lemma chain_other (h : ConstantFinite B) (t u : Fin m → V) (k : ℕ) :
    (split K n (chain B b t u k)).2 = (split K n (chain B b 0 u k)).2 ∧
    level (chain B b t u k) = level (chain B b 0 u k) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    by_cases hk : k < m
    · simp only [chain,dif_pos hk,Arc.atPoint,level_add,map_mul,Prod.snd_mul,
        (h _ _).1,(h _ _).2,ih.1,ih.2,and_self]
    simpa only [chain,dif_neg hk] using ih

lemma inv_scale (c : Ambient K n) : scale c⁻¹ = scale c := by
  simp only [scale,map_inv,Prod.fst_inv,inv_inv]
  ring

lemma uniform_chain (k : ℕ) : ∃ N : ℕ, ∀ D : Set (Fin m → V), IsCompact D →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : Fin m → V, ∀ u ∈ D,
    scale (chain B b t u k) ≤ M * Rankin.Harmonic.size t ^ N := by
  induction k with
  | zero =>
    refine ⟨0,fun D _ ↦ ⟨scale b,(scale_pos _).le,fun t u _ ↦ ?_⟩⟩
    simp [chain]
  | succ k ih =>
    by_cases hk : k < m
    · let j : Fin m := ⟨k,hk⟩
      obtain ⟨N,hN⟩ := ih
      obtain ⟨C,L,hC,hL⟩ := (B j).growth
      refine ⟨L+N,fun D hD ↦ ?_⟩
      obtain ⟨M,hM,hm⟩ := hN _ hD
      let d := fun u : Fin m → V ↦ archPart K n ((B j).R.k (u j))
      have hd : Continuous d := (route _).comp (continuous_apply _)
      obtain ⟨A,hA⟩ := hD.exists_bound_of_continuousOn (scale_cont.comp hd).continuousOn
      refine ⟨C*max A 0*M,by positivity,fun t u hu ↦ ?_⟩
      have hh : radius (t j) ≤ Rankin.Harmonic.size t := by
        simpa only [Rankin.Harmonic.weight,dif_pos hk,prefixSize_eq] using
          (weight_le (i:=k) (m:=m) hk t)
      have hc : scale ((B j).C (t j)) ≤ C * Rankin.Harmonic.size t ^ L := by
        refine (hL (t j)).trans ?_
        simp only [Pi.one_apply,mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_pos _).le hh _) hC
      have he : scale (d u) ≤ max A 0 :=
        (le_abs_self _).trans ((hA u hu).trans (le_max_left _ _))
      have hv := Rankin.Harmonic.size_pos t
      have h₁ := (scale_mul ((B j).C (t j)) (d u)).trans
        (mul_le_mul hc he (scale_pos _).le (by positivity))
      rw [chain,dif_pos hk]
      refine (scale_mul _ _).trans ((mul_le_mul h₁ (hm t u hu) (scale_pos _).le
        (by positivity)).trans_eq ?_)
      rw [pow_add]
      ring
    simpa only [chain,dif_neg hk] using ih

lemma run_envelope (h : ConstantFinite B) : ∃ N : ℕ, ∀ D : Set (Fin m → V), IsCompact D →
    ∃ (C : Set (FiniteGL K n)) (E M : ℝ), IsCompact C ∧ 0 ≤ M ∧
      ∀ t : Fin m → V, ∀ u ∈ D, (split K n (run B b t u)⁻¹).2 ∈ C ∧
      |level (run B b t u)⁻¹| ≤ E ∧ scale (run B b t u)⁻¹ ≤ M * Rankin.Harmonic.size t ^ N := by
  obtain ⟨N,hN⟩ := uniform_chain B b m
  refine ⟨N,fun D hD ↦ ?_⟩
  obtain ⟨M,hM,hm⟩ := hN _ hD
  have hc : Continuous (fun u ↦ (run B b 0 u)⁻¹) :=
    ((run_cont B b).comp (continuous_const.prodMk continuous_id)).inv
  obtain ⟨E,hE⟩ := hD.exists_bound_of_continuousOn (level_cont.comp hc).continuousOn
  refine ⟨_,E,M,hD.image ((split K n).continuous.snd.comp hc),hM,fun t u hu ↦ ?_⟩
  have hq (c : Ambient K n) : level c⁻¹ = -level c := by
    apply neg_eq_of_add_eq_zero_right
      (by rw [←level_add,mul_inv_cancel,level_one]) |>.symm
  have he : (split K n (run B b t u)).2 = (split K n (run B b 0 u)).2 ∧
    level (run B b t u) = level (run B b 0 u) := chain_other B b h t u m
  refine ⟨⟨u,hu,?_⟩,?_,?_⟩
  · change (split K n (run B b 0 u)⁻¹).2 = _
    simp only [map_inv,Prod.snd_inv,he.1]
  · rw [hq,he.2,←hq]
    exact hE u hu
  rw [inv_scale]
  exact hm t u hu
end Angular
end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
open CyclicForms CyclicForms.Journal PrimeEval.Terminal
variable {m : ℕ} (F : Cell K n) (U : Rankin.Stages.Window (F.Q 1))
    (T : Test K n) (W : Periodic.Window) (L : Arch K n →L[ℝ] V)
    (B : Fin (m+1) → Arc K n V) (P : Fin (m+1) → Window V)
    (d : Ambient K n) {p : Ix.{u} n} (hp : idx p+1=n) {a b : Ambient K n} (ha : Keeps p a)
    (hB : ConstantFinite B) (hT : Nonnegative T)

include hp ha hB hT in
theorem apex_fixture (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x : X.V) (b : Ambient K n) (r : ℝ) :
    Fixture (U.base (Periodic.haar K n)) (apex T W p a b x r) (fun g ↦ a*g)
      (wh (X:=Y)) B d := by
  refine ⟨apex_observable F U T hp ha W r b hT hx hy x,?_⟩
  obtain ⟨N,hN⟩ := run_envelope B d hB
  refine ⟨N * dimRow K n,fun y S hS ↦ ?_⟩
  obtain ⟨C,E,M,hC,hM,hm⟩ := hN _ hS
  obtain ⟨Q,hQ,hq⟩ := apex_bound F U T hp ha W r b hT hx hy x y hC E
  refine ⟨Q*M^(dimRow K n),by positivity,fun t u hu ↦ ?_⟩
  obtain ⟨hc,he,hs⟩ := hm t u hu
  refine (hq _ hc he).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (scale_pos _).le hs (dimRow K n)) hQ).trans_eq ?_)
  rw [pow_mul,mul_pow,mul_assoc]

def folded (p : Ix.{u} n) (a b : Ambient K n) (x : X.V) (y : Y.V) (t : ℝ) (g : Ambient K n) :=
  conj (apex T W p a b x t g * cut B P d wh y (a*g) (center L p g))

lemma folded_formula (p : Ix.{u} n) (a b : Ambient K n) (x : X.V) (y : Y.V) (t : ℝ) (g : Ambient K n) :
    folded T W L B P d p a b x y t g =
    W.lifted (level a + level g - t) * T.eval (g.val p) * wh x (a*(g*b)) *
      conj (cut B P d wh y (a*g) (center L p g)) := by
  simp only [folded,apex,map_mul,starRingEnd_self_apply]

lemma folded_cont (p : Ix.{u} n) (a b : Ambient K n)
    (hy : OnUnitarySpectrum Y) (x : X.V) (y : Y.V) :
    Continuous (Function.uncurry (folded T W L B P d p a b x y)) := by
  have ht : Continuous (fun g : Ambient K n ↦ g.val p) :=
    continuous_pi fun i ↦ Units.continuous_val.matrix_elem p i
  have hs : Continuous (fun g : Ambient K n ↦ (a*g,center L p g)) :=
    (continuous_const.mul continuous_id).prodMk (center_cont L p)
  have hc := ((carrier_wh hy).cut_cont B P d y).comp hs
  have hw : Continuous (fun q : ℝ × Ambient K n ↦ W.lifted (level a + level q.2 - q.1)) :=
    W.weight.1.comp ((continuous_const.add (level_cont.comp continuous_snd)).sub continuous_fst)
  have hx : Continuous (fun q : ℝ × Ambient K n ↦ wh x (a*(q.2*b))) :=
    (wh_stage x).cont.comp (continuous_const.mul (continuous_snd.mul continuous_const))
  change Continuous (fun q : ℝ × Ambient K n ↦ folded T W L B P d p a b x y q.1 q.2)
  simp only [folded_formula]
  exact ((hw.mul (T.continuous_eval.comp (ht.comp continuous_snd))).mul hx).mul
    (Complex.continuous_conj.comp (hc.comp continuous_snd))

include hp ha hB hT in
theorem folded_integrable (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) (b : Ambient K n) (r : ℝ) :
    Integrable (folded T W L B P d p a b x y r) (U.base (Periodic.haar K n)) := by
  have h := apex_fixture F U T W B d hp ha hB hT hx hy x b r
  have hi := (h.exchange (carrier_wh hy) (center_cont L p).measurable P y).1
  have hm := Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have he := hi.mono hm (Eventually.of_forall fun g ↦ (Complex.norm_conj _).le)
  exact he

include hp ha hB hT in
theorem folded_estimate (hb : level b = 0) (A D : IntegralSpace K n) (hg : growth A = growth D)
    (x : (Estimate.normalize A).V) (y : (Estimate.normalize D).V) :
    ∃ (φ : ℝ → ℂ) (c : ℂ), Phase φ ∧
      Oscillatory (fun t ↦ ∫ g, folded T W L B P d p a b x y t g ∂U.base (Periodic.haar K n)) c φ ∧
      (¬Isomorphic ⟨n,A⟩ ⟨n,D⟩ → (∀ t, φ t = 1) → c = 0) := by
  obtain ⟨φ,hφ,h⟩ := tilt_rates T L W F hp U ha hb A D hg x B d
  have hf := apex_fixture F U T W B d hp ha hB hT (Estimate.norm_unitary A) (Estimate.norm_unitary D) x b
  obtain ⟨M,hM,hm⟩ := h.transfer hf (center_cont L p).measurable
    (carrier_wh (Estimate.norm_unitary D)) hφ P y
  obtain ⟨c,hc,he⟩ := hm.oscillatory hM
  exact ⟨φ,c,hφ,by simpa only [folded,integral_conj] using hc,he⟩
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- SCTrace
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter
set_option linter.unusedSectionVars false
open Spectrum BUFM.Capelli
namespace SplitLie


theorem center_trace (X : IntegralSpace K n) (s : Emb K) :
    (localSpectra X s).left.coeff (n-1) = 0 := by
  letI : NeZero n := ⟨X.positive.ne'⟩
  obtain ⟨L,hL⟩ := normalized X s
  have ht := RankOne.sum_project (k:=ℂ) (E:=Ops X.read) (n:=n) (ι:=Emb K)
    (complexDiff X.read) s
  apply BUFM.Capelli.trace_free (k:=ℂ) (E:=Ops X.read) (n:=n) _ ht L hL
  intro t
  change L (centerValue X.read s (t+shift n)) = _
  rw [center_acts,map_smul,hL,smul_eq_mul,mul_one]

theorem roots_centered (X : IntegralSpace K n) (s : Emb K) :
    (localSpectra X s).left.roots.sum = 0 := by
  obtain ⟨hp,hd,-⟩ := scalar_at X s
  have he := Polynomial.sum_roots_eq_nextCoeff_of_monic_of_split hp (IsAlgClosed.splits _)
  have he' : 0 < (localSpectra X s).left.natDegree := hd.symm ▸ X.positive
  rw [Polynomial.nextCoeff_of_natDegree_pos he',hd,center_trace] at he
  exact neg_eq_zero.mp he.symm



theorem paired_data (X : IntegralSpace K n) (hu : OnUnitarySpectrum X.read)
    (s : Emb K) :
    UnitaryData n (localSpectra X s) (CentralColumn.entry X s) := by
  obtain ⟨hp,hd,-⟩ := scalar_at X s
  refine ⟨?_,⟨hp,hd⟩,roots_centered X s,spectral_reflection X hu s⟩
  apply unitary_central
  obtain ⟨ω,hω,he⟩ := hu
  intro w
  rw [CentralColumn.evaluate X hω]
  exact he _

theorem half_integral_spectra (X : IntegralSpace K n) (hu : OnUnitarySpectrum X.read)
    (s : Emb K) (hi : ∀ z ∈ (localSpectra X s).left.roots,
      HalfIntegral (z+(CentralColumn.entry X s).first/n)) :
    ArchCharacter.Realizes (localSpectra X s) (CentralColumn.entry X s) (recover X s) := by
  exact computed ((paired_data X hu s).integral X.positive hi)




end SplitLie
end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SCGenuineWeight
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter
set_option linter.unusedSectionVars false
open Spectrum BUFM.Capelli
namespace SplitLie


theorem factor_mate (s : Emb K) (w : ℂˣ) :
    infiniteFactor (Infinity.mate s) w = infiniteFactor s (LocalType.Logarithm.bar w) := by
  change atWeil (Infinity.mate s) w = atWeil s (LocalType.Logarithm.bar w)
  obtain ⟨z,rfl⟩ := on_all w
  rw [ArchCharacter.bar_cover,at_cover,at_cover]
  apply Subtype.ext
  funext t
  apply Units.ext
  rw [pair_entries,pair_entries,Infinity.twice,Complex.exp_conj,starRingEnd_self_apply]
  exact mul_comm _ _

theorem character_mate (χ : ClassChar K) (s : Emb K) (w : ℂˣ) :
    twistAt χ (Infinity.mate s) w = twistAt χ s (LocalType.Logarithm.bar w) := by
  change (χ.inf (infiniteFactor (Infinity.mate s) w)).val =
    (χ.inf (infiniteFactor s (LocalType.Logarithm.bar w))).val
  rw [factor_mate]

theorem undo_mate (X : ClassicalSpace K n) (s : Emb K) :
    undo X (Infinity.mate s) = reflect (undo X s) := by
  apply ArchCharacter.character_eq
  intro w
  rw [reflect_eval]
  exact character_mate _ s w

theorem entry_mate (X : IntegralSpace K n) (s : Emb K) :
    CentralColumn.entry X (Infinity.mate s) = reflect (CentralColumn.entry X s) := by
  apply ArchCharacter.character_eq
  intro w
  rw [reflect_eval]
  exact character_mate _ s w

/-- Infinitesimal labels read from the monic polynomial on the given embedding.
This test is independent of character matching. -/
def actualLabels (X : ClassicalSpace K n) (s : Emb K) : Multiset ℂ :=
  let Y := unitarized X
  rootLabels n (localSpectra Y s).left (CentralColumn.entry Y s).first (undo X s).first

theorem mate_spectra (Y : IntegralSpace K n) (s : Emb K) :
    (localSpectra Y (Infinity.mate s)).left = (localSpectra Y s).right := by
  unfold localSpectra pairedSpectrum
  simp only [at_mate,germs_mate]

theorem actual_mate (X : ClassicalSpace K n) (s : Emb K) :
    actualLabels X (Infinity.mate s) =
      rootLabels n (localSpectra (unitarized X) s).right
        (CentralColumn.entry (unitarized X) s).second (undo X s).second := by
  unfold actualLabels
  dsimp only
  rw [mate_spectra,entry_mate,undo_mate,reflect_first,reflect_first]

def DirectWeight (X : ClassicalSpace K n) (a : Highest.Weight K n) : Prop :=
  (∀ s, Antitone (a s)) ∧ ∀ s, actualLabels X s = ArchCharacter.spectrum (Highest.infinitesimal (a s))

theorem direct_realizes {X : ClassicalSpace K n} {a : Highest.Weight K n}
    (h : DirectWeight X a) (s : Emb K) :
    let Y := unitarized X
    ArchCharacter.Realizes (localSpectra Y s) (CentralColumn.entry Y s) (recover Y s) := by
  let Y := unitarized X
  have hu : OnUnitarySpectrum Y.read := Unitarize.normalized X
  have he := h.2 (Infinity.mate s)
  rw [actual_mate] at he
  have hi := highest_integral (n:=n) (p:=localSpectra Y s) (c:=CentralColumn.entry Y s)
    (t:=undo X s) (a:=a s) (b:=a (Infinity.mate s)) (h.2 s) he
  exact computed ((paired_data Y hu s).algebraic Y.positive hi)

theorem actual_of_realizes (X : ClassicalSpace K n) (s : Emb K)
    (h : let Y := unitarized X
         let v := base (site s)
         ArchCharacter.Realizes (localSpectra Y v) (CentralColumn.entry Y v) (recover Y v)) :
    actualLabels X s = ArchCharacter.spectrum (fun i ↦ (atEmbedding X s i).first) := by
  let Y := unitarized X
  let v := base (site s)
  let x := recover Y v
  have hl (t : LocalType.Logarithm.Character) :
      (tensor t (undo X s)).first = t.first + (undo X s).first := (tensor_indices _ _).1
  change rootLabels n (localSpectra Y s).left (CentralColumn.entry Y s).first (undo X s).first =
    ArchCharacter.spectrum (fun i ↦ (twistAndOrient x (undo X s) (reversed s) i).first)
  by_cases he : v = s
  · have hr : reversed s = false := decide_eq_false (not_not.mpr he)
    rw [hr]
    simp only [twistAndOrient,Bool.false_eq_true,if_false,hl]
    have h₁ := labels_eq (v:=(undo X s).first) h.left
    change rootLabels n (localSpectra Y v).left (CentralColumn.entry Y v).first _ =
      ArchCharacter.spectrum (fun i ↦ (x i).first + (undo X s).first) at h₁
    rw [he] at h₁
    exact h₁
  · have hr : reversed s = true := decide_eq_true he
    have hv : v = Infinity.mate s := (two s).resolve_left he
    have ht : Infinity.mate v = s := by rw [hv,Infinity.twice]
    have ha : (localSpectra Y v).right = (localSpectra Y s).left := by
      rw [←mate_spectra,ht]
    have hb : (CentralColumn.entry Y v).second = (CentralColumn.entry Y s).first := by
      rw [← reflect_first,←entry_mate,ht]
    rw [hr,←ha,←hb]
    simp only [twistAndOrient,if_true,hl,reflect_first]
    exact labels_eq h.right

theorem actual_of_parameters (X : ClassicalSpace K n) (s : Emb K) (hn : 1 < n)
    (h : let Y := unitarized X
         let v := base (site s)
         ArchCharacter.Realizes (localSpectra Y v) (CentralColumn.entry Y v) (recover Y v)) :
    actualLabels X s = ArchCharacter.spectrum (fun i ↦ ((allParam X s).terms i).first) := by
  rw [actual_of_realizes X s h]
  obtain ⟨e,he⟩ := first_labels X hn s
  exact permute_spectrum e he

/-- For higher rank, the algebraic weight predicate in the attachment
theorem is exactly the test on the differential operators and central character. -/
theorem weight_iff (d : FiniteComparison.Fields.{u}) (Λ : correspondenceAt d)
    (X : ClassicalSpace K n) (hn : 1 < n) (a : Highest.Weight K n) :
    Highest.OfWeight ((CyclicForms.data archLaws d Λ).packets.spectrum.systems K n).classes
      X a ↔ DirectWeight X a := by
  constructor
  · intro h
    refine ⟨h.1,fun s ↦ ?_⟩
    rw [actual_of_parameters X s hn (ofWeight d Λ X hn a h s)]
    obtain ⟨e,he⟩ := h.2 s
    exact (permute_spectrum e he).symm
  · intro h
    refine ⟨h.1,fun s ↦ ?_⟩
    have he := h.2 s
    rw [actual_of_parameters X s hn (direct_realizes h (base (site s)))] at he
    exact permuted he.symm




end SplitLie
end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
