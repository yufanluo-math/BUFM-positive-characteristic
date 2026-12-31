import CoreBatch16114
import Lean
import Verify
import CoreBatch00575
import CoreBatch10459
import CoreBatch00587
import CoreBatch00576


-- CompactMeans
section


/-! # Constant terms and finite sums of translates on the compact quotients -/

noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open MeasureTheory Filter Topology
open scoped Classical BigOperators
universe u
set_option maxHeartbeats 4300000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 500000

namespace CompactMean
variable {G : Type u} [CommGroup G]

/-- Sum of translates, with repetitions, indexed by any finite type. -/
def sample {ι : Type} [Fintype ι] (f : G → ℂ) (b : ι → G) (z : G) : ℂ :=
  ∑ i, f (b i * z)

theorem norm_total {ι : Type} [Fintype ι] (q : ι → ℂ) {C : ℝ} (h : ∀ i, ‖q i‖ ≤ C) :
    ‖∑ i, q i‖ ≤ Fintype.card ι * C := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i ↦ ‖q i‖) C (fun i _ ↦ h i)

section
variable {ι : Type} [Fintype ι] (b : ι → G) (f : G → ℂ)
def expand (y : G) (m : ℕ) (i : Fin m × ι) : G := b i.2 * y ^ i.1.val

theorem sample_expand (y : G) (m : ℕ) (z : G) :
    sample f (expand b y m) z = ∑ i ∈ Finset.range m, sample f b (y^i * z) := by
  unfold sample expand
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  simp only [mul_assoc]

theorem sample_telescope (y : G) (m : ℕ) (z : G) :
    sample f (expand b y m) (y*z) - sample f (expand b y m) z =
      sample f b (y^m*z) - sample f b z := by
  rw [sample_expand,sample_expand,← Finset.sum_sub_distrib]
  simpa only [pow_succ,mul_assoc,pow_zero,one_mul] using
    (Finset.sum_range_sub (fun i ↦ sample f b (y^i*z)) m)

theorem keep_bound (y : G) (m : ℕ) (w : G) (δ : ℝ)
    (h : ∀ z, ‖sample f b (w*z) - sample f b z‖ ≤ Fintype.card ι * δ) (z : G) :
    ‖sample f (expand b y m) (w*z) - sample f (expand b y m) z‖ ≤
      Fintype.card (Fin m × ι) * δ := by
  rw [sample_expand,sample_expand,← Finset.sum_sub_distrib,
    ← Fin.sum_univ_eq_sum_range,Fintype.card_prod,Nat.cast_mul,mul_assoc]
  apply norm_total
  intro i
  rw [mul_left_comm (y^_)]
  exact h _

theorem new_bound (y : G) (m : ℕ) {C δ : ℝ}
    (hf : ∀ z, ‖f z‖ ≤ C) (hm : 2*C ≤ m*δ) (z : G) :
    ‖sample f (expand b y m) (y*z) - sample f (expand b y m) z‖ ≤
      Fintype.card (Fin m × ι) * δ := by
  rw [sample_telescope,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have e (t : G) : ‖sample f b t‖ ≤ Fintype.card ι * C :=
    norm_total _ (fun _ ↦ hf _)
  refine (norm_sub_le _ _).trans ((add_le_add (e _) (e _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]
end

theorem finite_bound (f : G → ℂ) {C δ : ℝ} (hf : ∀ z, ‖f z‖ ≤ C)
    (hδ : 0 < δ) (S : Finset G) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (b : ι → G),
      ∀ w ∈ S, ∀ z, ‖sample f b (w*z) - sample f b z‖ ≤ Fintype.card ι * δ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,inferInstance,fun _ ↦ 1,by simp⟩
  | @insert y S _ ih =>
    obtain ⟨ι,_,_,b,hb⟩ := ih
    obtain ⟨k,hk⟩ := exists_nat_gt (2*C/δ)
    have hk' : 2*C ≤ ((k+1 : ℕ) : ℝ)*δ := by
      rw [Nat.cast_add_one]
      linarith [(div_lt_iff₀ hδ).mp hk]
    refine ⟨Fin (k+1) × ι,inferInstance,inferInstance,expand b y (k+1),?_⟩
    intro w hw z
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact new_bound b f _ (k+1) hf hk' z
    exact keep_bound b f _ (k+1) w δ (hb w hw) z

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem translate_net {f : G → ℂ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset G, ∀ z : G, ∃ w ∈ S, ∀ y, ‖f (y*z) - f (y*w)‖ ≤ δ := by
  let F : C(G × G, ℂ) := ⟨fun p ↦ f (p.2 * p.1),hf.comp (continuous_snd.mul continuous_fst)⟩
  let U (z : G) := F.curry ⁻¹' Metric.ball (F.curry z) δ
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ ↦ Metric.isOpen_ball.preimage F.curry.continuous)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z,Metric.mem_ball_self hδ⟩)
  refine ⟨S,?_⟩
  intro z
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ z))
  obtain ⟨h, hzw⟩ := Set.mem_iUnion.mp hw
  refine ⟨w,h,fun y ↦ ?_⟩
  have hh : dist (F.curry z) (F.curry w) < δ := hzw
  have he := (ContinuousMap.dist_apply_le_dist (f:=F.curry z) (g:=F.curry w) y).trans hh.le
  rw [dist_eq_norm] at he
  exact he

theorem oscillation {f : G → ℂ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (b : ι → G),
      ∀ x y, ‖sample f b x - sample f b y‖ ≤ Fintype.card ι * (4*δ) := by
  obtain ⟨S,hS⟩ := translate_net hf hδ
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨ι,_,_,b,hb⟩ := finite_bound f (fun x ↦ hC x (Set.mem_univ x)) hδ S
  have near (x : G) : ‖sample f b x - sample f b 1‖ ≤ Fintype.card ι * δ * 2 := by
    obtain ⟨w,hw,he⟩ := hS x
    have e : ‖sample f b x - sample f b w‖ ≤ Fintype.card ι * δ := by
      unfold sample
      rw [←Finset.sum_sub_distrib]
      exact norm_total _ (fun _ ↦ he _)
    have e' := hb w hw 1
    rw [mul_one] at e'
    rw [mul_two]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add e e')
  refine ⟨ι,inferInstance,inferInstance,b,fun x y ↦ ?_⟩
  have hy := near y
  rw [norm_sub_rev] at hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sample f b 1) _).trans
    ((add_le_add (near x) hy).trans ?_)
  exact le_of_eq (by ring)

variable [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] in
theorem continuous_sample {f : G → ℂ} (hf : Continuous f) {ι : Type} [Fintype ι] (b : ι → G) :
    Continuous (sample f b) := by
  unfold sample
  exact continuous_finset_sum _ (fun i _ ↦ hf.comp (continuous_const.mul continuous_id))

theorem integral_sample {f : G → ℂ} (hf : Continuous f) {ι : Type} [Fintype ι] (b : ι → G) :
    ∫ z, sample f b z ∂μ = Fintype.card ι • ∫ z, f z ∂μ := by
  have hi (i : ι) : Integrable (fun z ↦ f (b i * z)) μ :=
    (hf.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold sample
  rw [integral_finset_sum _ (fun i _ ↦ hi i)]
  simp only [integral_mul_left_eq_self,Finset.sum_const,Finset.card_univ]

theorem small_sample {f : G → ℂ} (hf : Continuous f) (hz : ∫ z, f z ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ b : Fin (m+1) → G, ∀ z, ‖sample f b z‖ < ε * (m + 1 : ℝ) := by
  obtain ⟨ι,_,_,b,hb⟩ := oscillation hf (show 0 < ε/8 by linarith)
  have H (x : G) : ‖sample f b x‖ < ε * Fintype.card ι := by
    have hi : Integrable (sample f b) μ :=
      (continuous_sample hf b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := norm_integral_le_of_norm_le_const (μ:=μ)
      (f:=fun z ↦ sample f b x - sample f b z) (Filter.Eventually.of_forall (hb x))
    rw [integral_sub (integrable_const _) hi, integral_const,integral_sample hf b,hz,
      smul_zero,sub_zero,show μ.real Set.univ = 1 by simp [Measure.real],one_smul,mul_one] at h
    have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    exact h.trans_lt (by nlinarith [mul_pos hε hp])
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=ι))
  let e := Fintype.equivFinOfCardEq hm
  refine ⟨m, fun i ↦ b (e.symm i),fun z ↦ ?_⟩
  have e' : sample f (fun i ↦ b (e.symm i)) z = sample f b z :=
    e.symm.sum_comp (fun j ↦ f (b j * z))
  rw [e']
  simpa only [hm,Nat.cast_succ] using H z

theorem zero_of_small {f : G → ℂ} (hf : Continuous f)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ m : ℕ, ∃ b : Fin (m+1) → G, ∀ z, ‖sample f b z‖ < ε * (m + 1 : ℝ)) :
    ∫ z, f z ∂μ = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨m,b,hb⟩ := h _ (half_pos hp)
  have he := norm_integral_le_of_norm_le_const (μ:=μ) (f:=sample f b)
    (Filter.Eventually.of_forall (fun z ↦ (hb z).le))
  rw [integral_sample hf b,nsmul_eq_mul,norm_mul,Complex.norm_natCast,Fintype.card_fin,Nat.cast_succ,show μ.real Set.univ = 1 by simp [Measure.real],mul_one] at he
  nlinarith [mul_pos hp (show 0 < (m : ℝ)+1 by positivity)]
end CompactMean
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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

/-- A presentation of a constant term by a compact additive quotient.
The radical is abelian. We use multiplicative notation on its quotient.
Values of the map off the radical are immaterial. -/
structure QuotientTest (s : Set (Ix.{u} n)) (x : Form K n) (g : Point K n) where
  G : Type u
  [group : CommGroup G]
  [topology : TopologicalSpace G]
  [top : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  [measMul : MeasurableMul G]
  μ : Measure G
  [prob : IsProbabilityMeasure μ]
  [haar : μ.IsMulLeftInvariant]
  q : Point K n → G
  onto : ∀ z, ∃ a, Radical s a ∧ q a = z
  f : G → ℂ
  cont : Continuous f
  formula : ∀ a, Radical s a → ∀ b, Radical s b →
    (value x (a*b*g)).down = f (q a * q b)

attribute [instance] QuotientTest.group QuotientTest.topology QuotientTest.top
  QuotientTest.compact QuotientTest.meas QuotientTest.borel QuotientTest.measMul
  QuotientTest.prob QuotientTest.haar

def QuotientTest.integral {s : Set (Ix.{u} n)} {x : Form K n} {g : Point K n}
    (Q : QuotientTest s x g) : ℂ := ∫ z, Q.f z ∂Q.μ

def ZeroMeans (x : Form K n) : Prop :=
  ∀ (s : Set (Ix.{u} n)), s.Nonempty → sᶜ.Nonempty →
    ∀ (g : Point K n) (Q : QuotientTest s x g), Q.integral = 0

theorem Cuspidal.zero {x : Form K n} (h : Cuspidal x) : ZeroMeans x := by
  intro s hs hc g Q
  apply CompactMean.zero_of_small Q.cont
  intro ε hε
  obtain ⟨m,b,hb,ht⟩ := h s hs hc g 1 ε hε
  refine ⟨m,fun i ↦ Q.q (b i),?_⟩
  intro z
  obtain ⟨u,hu,rfl⟩ := Q.onto z
  simpa only [one_mul, CompactMean.sample, Q.formula _ (hb _) _ hu] using ht u hu

theorem criterion {x : Form K n}
    (models : ∀ (s : Set (Ix.{u} n)), s.Nonempty → sᶜ.Nonempty →
      ∀ g : Point K n, Nonempty (QuotientTest s x g)) :
    Cuspidal x ↔ ZeroMeans x := by
  refine ⟨Cuspidal.zero,?_⟩
  intro hz s hs hc g a ε hε
  let Q := (models s hs hc g).some
  have h0 : ∫ z, a * Q.f z ∂Q.μ = 0 := by
    rw [integral_const_mul,show ∫ z, Q.f z ∂Q.μ = 0 from hz s hs hc g Q,mul_zero]
  obtain ⟨m,b,hb⟩ := CompactMean.small_sample (continuous_const.mul Q.cont) h0 hε
  choose r hr he using (fun i ↦ Q.onto (b i))
  refine ⟨m,r,hr,?_⟩
  intro u hu
  simpa only [CompactMean.sample,Q.formula _ (hr _) _ hu,he] using hb (Q.q u)
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- AdelicSpaces
section





/-! # Concrete adelic cusp spaces, rational points and the action on the parameters at infinity -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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

open SinglePlace.Induction.IdeleOrder
abbrev Idelic (K : Type u) [Field K] [NumberField K] :=
  Ideles K × LocalWD.Infinity.components K

def scalar {R : Type u} [CommRing R] (n : ℕ) : Rˣ →* GL (Ix.{u} n) R :=
  Units.map (Matrix.scalar (Ix.{u} n)).toMonoidHom

theorem scalar_image {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (z : Rˣ) :
    GeneralLinearGroup.map f (scalar n z) = scalar n (Units.map f.toMonoidHom z) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change f ((Matrix.scalar (Ix.{u} n) z.val) i j) = Matrix.scalar (Ix.{u} n) (f z.val) i j
  rw [Matrix.scalar_apply,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
  split <;> simp

theorem scalar_central {R : Type u} [CommRing R] (z : Rˣ) (m : GL (Ix.{u} n) R) :
    m * scalar n z = scalar n z * m := by
  apply Units.ext
  exact (Matrix.scalar_commute z.val (fun _ ↦ Commute.all _ _) m.val).eq.symm

variable {V : Piece K n}

/-- One character of the full idele group, initially with no principal relation. -/
structure Central (V : Piece K n) (ω : Idelic K →* ℂˣ) : Prop where
  continuous : Continuous ω
  action : ∀ (a : (realRing K)ˣ) (z : Ideles K) (x : V) (g : Point K n),
    value x.val (g * (scalar n a,scalar n z)) =
      complexLift.{u} (ω (z,coordinates a)).val * value x.val g

theorem nonzero_value (h : Minimal V) : ∃ (x : V) (g : Point K n), value x.val g ≠ 0 := by
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp h.nonzero
  by_contra! hh
  exact hne (funext fun d ↦ funext fun g ↦ hh ⟨x,hx⟩ (d,g))

variable {ω : Idelic K →* ℂˣ}

theorem Central.trivial (c : Central V ω) (h : Discrete V) (z : Kˣ) :
    ω (SinglePlace.Induction.diagonal K z,diagonalPart z) = 1 := by
  obtain ⟨x,g,hg⟩ := nonzero_value h.toMinimal
  let a := Units.map (original K).toMonoidHom z
  let b := Units.map (adele K).toMonoidHom z
  have e : g * (scalar n a,scalar n b) = rational (scalar n z) * g := by
    unfold rational
    rw [scalar_image,scalar_image]
    exact Prod.ext (scalar_central a g.1) (scalar_central b g.2)
  have hv := c.action a b x g
  rw [e,h.left _ x.property] at hv
  have hw : complexLift.{u} (ω (b,coordinates a)).val = 1 :=
    mul_right_cancel₀ hg (hv.symm.trans (one_mul _).symm)
  apply Units.ext
  apply complexLift.{u}.injective
  rw [Units.val_one,map_one]
  exact hw

def Central.split (c : Central V ω) (h : Discrete V) : ClassChar K where
  fin := ω.comp (MonoidHom.inl _ _)
  inf := ω.comp (MonoidHom.inr _ _)
  cont := c.continuous.comp (continuous_id.prodMk continuous_const)
  arch := c.continuous.comp (continuous_const.prodMk continuous_id)
  principal z := by
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,←map_mul]
    change ω ((SinglePlace.Induction.diagonal K z,1)*(1,diagonalPart z)) = 1
    rw [Prod.mk_mul_mk,mul_one,one_mul,c.trivial h]

theorem Central.finite (c : Central V ω) (h : Discrete V) :
    h.toMinimal.space.central (c.split h).fin := by
  intro z x
  apply Subtype.ext
  funext d g
  have he := c.action 1 z x (d,g)
  rw [map_one,map_one,Prod.mk_mul_mk,mul_one] at he
  exact he
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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

abbrev Columns (n : ℕ) := Fin n → ℂ

/-- The restriction of the parameter to the complex Weil group.
No choice of labels or triangularizing basis forms part of the data. -/
structure ArchParameter (n : ℕ) where
  act : ℂˣ →* Module.End ℂ (Columns n)
  continuous : ∀ (v : Columns n) (functional : Columns n →ₗ[ℂ] ℂ),
    Continuous (fun w ↦ functional (act w v))

namespace ArchParameter
variable (r : ArchParameter n)

theorem flag : ∃ b : Basis (Fin n) ℂ (Columns n), Reduction.FlagBasis r.act ⊥ b := by
  apply Reduction.field_flag Density.image_spanning
  · intro g h
    rw [mul_comm g h, inv_mul_cancel]
    exact Subgroup.one_mem _
  · intro g
    have he : (g : ℂˣ) = 1 := Subgroup.mem_bot.mp g.property
    change IsNilpotent (r.act (g : ℂˣ) - 1)
    rw [he,map_one,sub_self]
    exact ⟨1,pow_one _⟩
  · simp [Columns]

def b := r.flag.choose

def matrix (w : ℂˣ) := LinearMap.toMatrix r.b r.b (r.act w)

theorem upper (w : ℂˣ) : Pattern.On (· ≤ ·) (r.matrix w) :=
  fun i j h ↦ r.flag.choose_spec.1 w i j (lt_of_not_ge h)

def diagonalChar (i : Fin n) : ℂˣ →* ℂ where
  toFun w := r.matrix w i i
  map_one' := by
    unfold matrix
    rw [map_one, LinearMap.toMatrix_one, Matrix.one_apply_eq]
  map_mul' w v := by
    unfold matrix
    rw [map_mul, LinearMap.toMatrix_mul]
    exact Reduction.upper_mul_diag (r.upper w) (r.upper v) i

def terms (i : Fin n) : LocalType.Logarithm.Character where
  χ := r.diagonalChar i
  regular := by
    change Continuous (fun w ↦ LinearMap.toMatrix r.b r.b (r.act w) i i)
    simp only [LinearMap.toMatrix_apply]
    exact r.continuous (r.b i) (r.b.coord i)

def trace (w : ℂˣ) := LinearMap.trace ℂ _ (r.act w)

theorem sum (w : ℂˣ) : total r.terms w = r.trace w := by
  unfold trace
  rw [LinearMap.trace_eq_matrix_trace ℂ r.b]
  rfl

theorem product (w : ℂˣ) : (∏ i, (r.terms i).χ w) = LinearMap.det (r.act w) := by
  rw [← LinearMap.det_toMatrix r.b]
  exact (Matrix.det_of_upperTriangular (M:=r.matrix w)
    (fun i j (h : j < i) ↦ r.flag.choose_spec.1 _ _ _ h)).symm

theorem labels {s : ArchParameter n} (e : ∀ w, s.trace w = r.trace w) :
    ∃ a : Equiv.Perm (Fin n), ∀ i w, (r.terms (a i)).χ w = (s.terms i).χ w := by
  obtain ⟨a,ha⟩ := match_characters (character_multiset (fun i ↦ (s.terms i).χ)
    (fun i ↦ (r.terms i).χ) (fun w ↦ (s.sum w).trans ((e w).trans (r.sum w).symm)))
  exact ⟨a,fun i w ↦ DFunLike.congr_fun (ha i) w⟩
end ArchParameter
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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

/-- Analytic regularity of an individual function. In the application
this means smoothness, compact and infinitesimal finiteness, and moderate growth.
Automorphy on rational points, constant terms, the group actions and
irreducibility are tested separately. -/
structure Regularity.{a} where
  ok : ∀ {K : Type a} [Field K] [NumberField K] {n : ℕ}, Form K n → Prop
  constants : ∀ {K : Type a} [Field K] [NumberField K] (z : Coefficient.{a}),
    ok (fun (_ : Factor K 1) (_ : FiniteGL K 1) ↦ z)
  dual : ∀ {K : Type a} [Field K] [NumberField K] {n : ℕ} {x : Form K n}, ok x →
    ok (Change.transpose.pullback x)
  twist : ∀ {K : Type a} [Field K] [NumberField K] {n : ℕ} {x : Form K n}, ok x →
    ∀ χ : ClassChar K, ok ((Change.character χ).pullback x)
  fields : ∀ {K L : Type a} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} {x : Form K n}, ok x → ∀ (f : K ≃ₐ[ℚ] L)
    (hf : ∀ b, f b = algebraMap K L b), ok ((Change.isomorphism f hf).pullback x)

structure Constituent (R : Regularity.{u}) (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  V : Piece K n
  positive : 0 < n
  discrete : Discrete V
  regular : ∀ x ∈ V, R.ok x

namespace Constituent
variable {R : Regularity.{u}} (X : Constituent R K n)

theorem integrals (x : X.V) : ZeroMeans x.val :=
  (X.discrete.cusp _ x.property).zero

def constant (R : Regularity.{u}) (K : Type u) [Field K] [NumberField K] : Constituent R K 1 where
  V := constants K
  positive := Nat.one_pos
  discrete := discrete_line
  regular x hx := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact R.constants (a * 1)

def move {c : Change K L n} (e : Elementary c)
    (hr : ∀ x, R.ok x → R.ok (c.pullback x)) : Constituent R L n where
  V := c.image X.V
  positive := X.positive
  discrete := X.discrete.move e
  regular := by
    rintro _ ⟨x,hx,rfl⟩
    exact hr _ (X.regular x hx)

def dual : Constituent R K n := X.move elementary_dual (fun _ h ↦ R.dual h)

def twist (χ : ClassChar K) : Constituent R K n :=
  X.move (elementary_character χ) (fun _ h ↦ R.twist h χ)

def transport [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) :
    Constituent R L n := X.move (elementary_field f hf) (fun _ h ↦ R.fields h f hf)
end Constituent

structure AnalyticTheory.{a} where
  functions : Regularity.{a}
  parameters : ∀ {K : Type a} [Field K] [NumberField K] {n : ℕ},
    Constituent functions K n → Emb K → ArchParameter n

namespace AnalyticTheory
/-- The analytic results used on the actual subspaces. The parameter comparisons
are trace identities on the complex Weil groups. -/
structure Laws (A : AnalyticTheory.{u}) : Prop where
  admissible : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : Constituent A.functions K n),
    (∀ x : X.V, ZeroMeans x.val) → Admissibility X.discrete.toMinimal
  coefficient : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : Constituent A.functions K n),
    (∀ x : X.V, ZeroMeans x.val) → GlobalCoefficient X.discrete.toMinimal.space
  conjugate : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : Constituent A.functions K n)
    (s : Emb K) (w : ℂˣ), (A.parameters X s).trace (LocalType.Logarithm.bar w) =
      (A.parameters X (mate s)).trace w
  central : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : Constituent A.functions K n),
    ∃ ω : Idelic K →* ℂˣ, Central X.V ω ∧ ∀ s w,
      (ω (1,infiniteFactor s w)).val = LinearMap.det ((A.parameters X s).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : Constituent A.functions K n)
    (χ : ClassChar K) (s : Emb K) (w : ℂˣ), (A.parameters (X.twist χ) s).trace w =
      twistAt χ s w * (A.parameters X s).trace w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : Constituent A.functions K n) (f : K ≃ₐ[ℚ] L)
    (hf : ∀ b, f b = algebraMap K L b) (s : Emb L) (w : ℂˣ),
    (A.parameters (X.transport f hf) s).trace w =
      (A.parameters X (s.comp f.toAlgHom)).trace w

variable (A : AnalyticTheory.{u}) (U : A.Laws)

def atRank (K : Type u) [Field K] [NumberField K] (n : ℕ) (_U : A.Laws) : AtInfinity K n where
  Rep := Constituent A.functions K n
  positive X := X.positive
  arch X s := (A.parameters X s).terms
  conjugate X s w := by rw [ArchParameter.sum,ArchParameter.sum,_U.conjugate]
  domain := Factor K n
  π X := X.discrete.toMinimal.space
  archimedean X := ⟨(_U.admissible _ X.integrals).model⟩

def classes (U : A.Laws) : CuspidalClasses.{u} where
  all K _ _ n := A.atRank K n U

end AnalyticTheory
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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

def archWeight (χ : ClassChar K) (d : Factor K n) :=
  Units.map complexLift.{u}.toMonoidHom (χ.inf (atDet d))

theorem character_weight (χ : ClassChar K) (d : Factor K n) (g : FiniteGL K n) :
    (Change.character χ).factor (d,g) = weight (archWeight (n:=n) χ) χ.fin d g := by
  exact map_mul (Units.map complexLift.{u}.toMonoidHom) _ _

namespace Constituent
variable {R : Regularity.{u}} (X : Constituent R K n)

theorem contains_dual :
    X.discrete.toMinimal.space.contains X.dual.discrete.toMinimal.space
      Hermitian.dual Hermitian.dual (fun _ _ ↦ 1) :=
  fun x hx ↦ ⟨x,hx,rfl⟩

theorem contains_twist (χ : ClassChar K) :
    X.discrete.toMinimal.space.contains (X.twist χ).discrete.toMinimal.space
      id (MulEquiv.refl _) (weight (archWeight χ) χ.fin) := by
  intro x hx
  refine ⟨x,hx,?_⟩
  funext d g
  change ((Change.character χ).factor (d,g)).val * x d g = _
  rw [character_weight]
  rfl

theorem contains_field [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) :
    X.discrete.toMinimal.space.contains (X.transport f hf).discrete.toMinimal.space
      (atField f) (moveGroup f hf n) (fun _ _ ↦ 1) :=
  fun x hx ↦ ⟨x,hx,rfl⟩
end Constituent

namespace AnalyticTheory
variable {A : AnalyticTheory.{u}} (U : A.Laws)

theorem Laws.rules (U : A.Laws) :
    Whittaker (A.classes U).forms.realizations (A.classes U).forms.single.models where
  fourier {K} _ _ {n} X := U.coefficient X (Constituent.integrals X)
  dual {K} _ _ {n} x := by
    let X : Constituent A.functions K n := x
    exact ⟨X.dual,Hermitian.dual.toEquiv,X.contains_dual⟩
  centre {K} _ _ {n} x := by
    let X : Constituent A.functions K n := x
    obtain ⟨ω,hω,hd⟩ := U.central X
    refine ⟨hω.split X.discrete,?_,hω.finite X.discrete⟩
    intro s w
    exact (hd s w).trans ((A.parameters X s).product w).symm
  twist {K} _ _ {n} x χ := by
    let X : Constituent A.functions K n := x
    refine ⟨X.twist χ,archWeight χ,?_,X.contains_twist χ⟩
    intro s w
    exact ((A.parameters (X.twist χ) s).sum w).trans ((U.tensor X χ s w).trans
      (congrArg (twistAt χ s w * ·) ((A.parameters X s).sum w).symm))
  fields {K L} _ _ _ _ _ {n} x f hf := by
    let X : Constituent A.functions K n := x
    refine ⟨X.transport f hf,(atField (n:=n) f).toEquiv,?_,X.contains_field f hf⟩
    intro s
    have he : f.toAlgHom = IsScalarTower.toAlgHom ℚ K L := AlgHom.ext hf
    have e := (A.parameters X (s.comp f.toAlgHom)).labels
      (s:=A.parameters (X.transport f hf) s) (U.places X f hf s)
    rw [he] at e
    exact e
  line {K} _ _ _ := ⟨Constituent.constant A.functions K⟩
end AnalyticTheory
end Adelic
end CuspidalModel
end Published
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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.AnalyticTheory.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.classes U).forms.model U.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromGraded (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (e : RealCohomology.IntegralPencil.EvenFromPrecision.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_adelic_spaces : Boston.Inertial.{u,u} :=
  torsion_from_shared_grading d Λ (Z.classes U) E₁ L T U.rules iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_adelic_spaces : Boston.FiniteImage.{u,u} :=
  away_from_shared_grading d Λ (Z.classes U) E₁ L T U.rules iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_adelic_spaces : Boston.FullResults.{u} :=
  statements_from_shared_grading d Λ (Z.classes U) E₁ L T U.rules iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_adelic_spaces : Deformation.FullWittCorollary.{u} :=
  witt_from_shared_grading d Λ (Z.classes U) E₁ L T U.rules iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end


-- FormTopology
section




/-! # Topology of the archimedean and finite coordinate changes -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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


open SinglePlace.Induction.IdeleOrder

theorem coordinates_continuous :
    Continuous (coordinates (K:=K)) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun s ↦ Units.continuous_iff.mpr ⟨?_,?_⟩
  · exact (continuous_apply s).comp (continuous_subtype_val.comp Units.continuous_val)
  exact (continuous_apply s).comp (continuous_subtype_val.comp Units.continuous_coe_inv)

def fromInfinite : LocalWD.Infinity.components K →* (realRing K)ˣ where
  toFun w :=
    { val := ⟨fun s ↦ (w.val s).val,w.property⟩
      inv := ⟨fun s ↦ (w.val s)⁻¹.val,w⁻¹.property⟩
      val_inv := by apply Subtype.ext; funext s; exact (w.val s).val_inv
      inv_val := by apply Subtype.ext; funext s; exact (w.val s).inv_val }
  map_one' := rfl
  map_mul' _ _ := by apply Units.ext; rfl

theorem from_coordinates (b : (realRing K)ˣ) : fromInfinite (coordinates b) = b :=
  Units.ext (Subtype.ext rfl)

theorem fromInfinite_continuous : Continuous (fromInfinite (K:=K)) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_induced_rng.mpr
    exact continuous_pi fun s ↦ Units.continuous_val.comp
      ((continuous_apply s).comp continuous_subtype_val)
  apply continuous_induced_rng.mpr
  exact continuous_pi fun s ↦ Units.continuous_coe_inv.comp
    ((continuous_apply s).comp continuous_subtype_val)

theorem atDet_continuous : Continuous (atDet (K:=K) (n:=n)) :=
  coordinates_continuous.comp FormTests.gl_det

theorem atField_continuous (f : K ≃ₐ[ℚ] L) :
    Continuous (atField (n:=n) f) := by
  have h : Continuous (restriction f) := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun s ↦ (continuous_apply (toField f s)).comp continuous_subtype_val
  exact FormTests.gl_map (restriction f) h

section
open SinglePlace.Induction.LocalIntegers Specialization

/-- The topology on the completed integer ring is intrinsic. -/
theorem integers_continuous {v : Place K} {w : Place L} (r : O w ≃+* O v) :
    Continuous (fun z : integers w ↦
      FiniteUnits.equiv v (r ((FiniteUnits.equiv w).symm z))) := by
  let t := (FiniteUnits.equiv v).toRingHom.comp r.toRingHom
  have h : Continuous t := by
    apply continuous_induced_rng.mpr
    change Continuous (((D (fieldAt v)).subtype).comp t)
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero]
    intro U hU
    obtain ⟨γ,hγ⟩ := Valued.mem_nhds_zero.mp hU
    obtain ⟨m,hm⟩ := powers_small γ.ne_zero
    obtain ⟨u,hu⟩ := parameter_at v
    apply mem_of_superset (power_neighborhood w m)
    intro a ha
    apply hγ
    exact ((power_iff (π:=u) hu m (t a)).mp (maps_powers v m (map_m r ha))).trans_lt hm
  exact h.comp (FiniteUnits.symm_continuous w)
end

theorem adele_continuous {t : Place K ≃ Place L} (r : Reindex t) :
    Continuous (pullEquiv t r) := by
  let b (z : ∀ w : Place L, integers w) (v : Place K) :=
    FiniteUnits.equiv v (r v (t v) rfl ((FiniteUnits.equiv (t v)).symm (z (t v))))
  have hb : Continuous b := continuous_pi fun v ↦
    (integers_continuous (v:=v) (w:=t v) (r _ _ rfl)).comp (continuous_apply _)
  have e : (pullEquiv t r) ∘ (FiniteUnits.inclusion L) = (FiniteUnits.inclusion K) ∘ b := by
    funext z
    apply FiniteAdeleRing.ext
    intro i
    let v := FiniteUnits.place i
    exact whole (v:=v) (w:=t v) (r _ _ rfl) (z (t v))
  apply continuous_of_continuousAt_zero
  have hz : FiniteUnits.inclusion L 0 = 0 := FiniteAdeleRing.ext L fun _ ↦ rfl
  rw [←hz,← (FiniteUnits.inclusion_open L).continuousAt_iff,e]
  exact ((FiniteUnits.inclusion_open K).continuous.comp hb).continuousAt

theorem move_continuous [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) :
    Continuous (moveGroup f hf n) :=
  FormTests.gl_map (pullEquiv (placeMap f hf) (CuspidalModel.components f hf)).toRingHom
    (adele_continuous _)

def Change.multiplier (c : Change K L n) : Point L n →* ℂˣ :=
  (Units.map (ULift.ringEquiv (R:=ℂ)).toRingHom.toMonoidHom).comp c.factor

def Change.analytic (c : Change K L n) : Prop :=
  FormTests.Transport (Set.range (rational (K:=K) (n:=n))) (unitary K n)
    (Set.range (rational (K:=L) (n:=n))) (unitary L n) c.arch c.fin c.multiplier

theorem analytic_of_continuous {c : Change K L n} (e : Elementary c)
    (ha : Continuous c.arch) (hf : Continuous c.fin)
    (hm : Continuous c.multiplier) (hc : IsLocallyConstant fun g ↦ c.multiplier (1,g)) :
    c.analytic := by
  refine ⟨ha,hf,hm,hc,c.keep.compact,?_⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨he,v,hv⟩ := e.rational u
  exact ⟨(congrArg (Units.map (ULift.ringEquiv (R:=ℂ)).toRingHom.toMonoidHom) he).trans
    (map_one _),v,hv.symm⟩

theorem analytic_dual : (Change.transpose (K:=K) (n:=n)).analytic := by
  apply analytic_of_continuous elementary_dual
  · exact FormTests.gl_dual Hermitian.dual (fun _ ↦ rfl)
  · exact FormTests.gl_dual Hermitian.dual (fun _ ↦ rfl)
  · exact (show Continuous (fun _ : Point K n ↦ (Change.transpose (K:=K) (n:=n)).multiplier 1) from continuous_const)
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

theorem analytic_iso [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) :
    (Change.isomorphism (n:=n) f hf).analytic := by
  apply analytic_of_continuous (elementary_field f hf)
  · exact atField_continuous f
  · exact move_continuous f hf
  · exact (show Continuous (fun _ : Point L n ↦ (Change.isomorphism (n:=n) f hf).multiplier 1) from continuous_const)
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

theorem analytic_twist (χ : ClassChar K) :
    (Change.character (n:=n) χ).analytic := by
  refine analytic_of_continuous (elementary_character χ) continuous_id continuous_id ?_ ?_
  · exact (χ.arch.comp (atDet_continuous.comp continuous_fst)).mul
      (χ.cont.comp (FormTests.gl_det.comp continuous_snd))
  exact (χ.smooth.comp_continuous FormTests.gl_det).comp (fun t ↦ χ.inf (atDet (1 : Factor K n)) * t)

def centreMap (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Idelic K →* Point K n :=
  ((scalar n).comp (fromInfinite.comp (MonoidHom.snd _ _))).prod
    ((scalar n).comp (MonoidHom.fst _ _))

theorem centreMap_continuous : Continuous (centreMap K n) :=
  (FormTests.gl_scalar.comp (fromInfinite_continuous.comp continuous_snd)).prodMk
    (FormTests.gl_scalar.comp continuous_fst)

theorem centreMap_commute (z : Idelic K) (p : Point K n) :
    p * centreMap K n z = centreMap K n z * p :=
  Prod.ext (scalar_central _ p.1) (scalar_central _ p.2)

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ClassicalVectors
section




/-! # A fixed class of adelic functions -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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

/-- Only a finite span of first derivatives is required at a single
vector. No invariant auxiliary space is part of this condition. -/
def RegularVector (x : Form K n) : Prop :=
  FormTests.Regular (Set.range (rational (K:=K) (n:=n))) (unitary K n) x ∧
    ∃ W : Piece K n, FiniteDimensional Coefficient.{u} W ∧
      ∀ r : Arc K n, ∃ y ∈ W, Derivative r x y

theorem RegularVector.pull {x : Form K n} (h : RegularVector x)
    {c : Change K L n} (hc : c.analytic) : RegularVector (c.pullback x) := by
  obtain ⟨ha,W,hw,hd⟩ := h
  haveI := hw
  refine ⟨ha.pull hc c.pullback.toLinearMap (fun _ _ ↦ rfl),
    c.image W,?_,?_⟩
  · unfold Change.image
    infer_instance
  intro r
  obtain ⟨s,hs⟩ := c.keep.arc r
  obtain ⟨y,hy,hxy⟩ := hd s
  exact ⟨_,⟨y,hy,rfl⟩,c.derivative_pull r s hs hxy⟩

def classicalVectors : Regularity.{u} where
  ok := RegularVector
  constants {F} _ _ z := by
    refine ⟨FormTests.constant _ _ z,(⊥ : Piece F 1),inferInstance,fun _ ↦
      ⟨0,Submodule.zero_mem _,fun _ _ ↦ ?_⟩⟩
    exact hasDerivAt_const (0 : ℝ) z.down
  dual h := RegularVector.pull h analytic_dual
  twist h χ := RegularVector.pull h (analytic_twist χ)
  fields h f hf := RegularVector.pull h (analytic_iso f hf)

/-- Clearing the diagonal class gives an actual vector of integral
coordinates, hence a sigma-compact covering by translates. -/
theorem integral_translates (y : FormTests.FinRing K) :
    ∃ x : K, y - algebraMap K (FormTests.FinRing K) x ∈ Set.range (FiniteUnits.inclusion K) := by
  obtain ⟨x,hx⟩ := mod_integers y
  let t := y - adele K x
  have ht (v : Place K) : t (spectrum v) ∈ (spectrum v).adicCompletionIntegers K :=
    (integral_entry t v).mp (hx v)
  exact ⟨x,fun v ↦ ⟨t (spectrum v),ht v⟩,FiniteAdeleRing.ext K (fun _ ↦ rfl)⟩

abbrev ClassicalSpace (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  Constituent classicalVectors K n

namespace ClassicalSpace
variable (X : ClassicalSpace K n)

theorem vector (x : X.V) : RegularVector x.val := X.regular x x.property

theorem countable (x : X.V) :
    (Set.range fun g ↦ X.discrete.toMinimal.space.action g x).Countable := by
  have hc := FormTests.countable_moves (K:=K) integral_translates (X.vector x).1.smooth
  apply (hc.preimage X.V.injective_subtype).mono
  rintro _ ⟨g,rfl⟩
  exact ⟨g,rfl⟩

theorem small : CountableSchur.Small Coefficient.{u} X.V := by
  haveI : Uncountable Coefficient.{u} := CountableSchur.complex_uncountable
  haveI : Nontrivial X.V := Submodule.nontrivial_iff_ne_bot.mpr X.discrete.nonzero
  apply CountableSchur.three (fun g ↦ X.discrete.toMinimal.space.action g)
    (fun k ↦ X.discrete.toMinimal.toInvariant.rotate k)
    X.discrete.toMinimal.toInvariant.direction X.countable
  · intro x
    obtain ⟨Y,hY,hk⟩ := (X.vector x).1.finite
    haveI := hY
    apply CountableSchur.CountablySpanned.pull X.V.subtype X.V.injective_subtype Y
    rintro _ ⟨k,rfl⟩
    exact hk k.val k.property
  · intro x
    obtain ⟨Y,hY,hd⟩ := (X.vector x).2
    haveI := hY
    apply CountableSchur.CountablySpanned.pull X.V.subtype X.V.injective_subtype Y
    rintro _ ⟨d,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hd d
    have e : (X.discrete.toMinimal.toInvariant.direction d x).val = y :=
      uniqueDerivative (X.discrete.toMinimal.toInvariant.derive d x).choose_spec hxy
    change (X.discrete.toMinimal.toInvariant.direction d x).val ∈ Y
    rw [e]
    exact hy
  intro U hg hk hd
  apply X.discrete.toMinimal.joint U hg hk
  rintro _ ⟨d,rfl⟩
  exact hd d

/-- In particular this applies to the derived action of central
elements of the enveloping algebra. -/
def ScalarCommutant : Prop :=
  ∀ A : Module.End Coefficient.{u} X.V,
    (∀ g, Commute A (X.discrete.toMinimal.space.action g)) →
    (∀ k, Commute A (X.discrete.toMinimal.toInvariant.rotate k)) →
    (∀ d, Commute A (X.discrete.toMinimal.toInvariant.direction d)) →
      ∃ c : Coefficient.{u}, A = c • (1 : Module.End Coefficient.{u} X.V)

theorem central : ∃ ω : Idelic K →* ℂˣ, Central X.V ω := by
  obtain ⟨x,q,hq⟩ := nonzero_value X.discrete.toMinimal
  haveI := top_ideles K
  have hx : FormTests.eval x.val q ≠ 0 := fun h ↦ hq (ULift.ext _ _ h)
  obtain ⟨ω,hω,h⟩ := FormTests.character (V:=X.V) (fun y ↦ (X.vector y).1.center)
    hx (X.vector x).1.continuous (centreMap K n) centreMap_continuous centreMap_commute
  refine ⟨ω,hω,?_⟩
  intro a z y g
  apply ULift.ext
  have t := h (z,coordinates a) y g
  change FormTests.eval y.val (g * (scalar n (fromInfinite (coordinates a)),scalar n z)) = _ at t
  rw [from_coordinates] at t
  exact t

theorem scalar : X.ScalarCommutant := by
  letI : IsAlgClosed Coefficient.{u} := LocalWD.copyClosed
  intro A hg hk hd
  apply CountableSchur.scalar A X.small
  intro U hu
  apply X.discrete.toMinimal.joint U
  · exact fun g ↦ hu _ (hg g)
  · exact fun k ↦ hu _ (hk k)
  rintro _ ⟨d,rfl⟩
  exact hu _ (hd d)

theorem compact_finite (x : X.V) :
    FiniteDimensional Coefficient.{u}
      ↥(translates X.discrete.toMinimal.toInvariant.rotate (Submodule.span Coefficient.{u} {x})) := by
  obtain ⟨W,hw,hg⟩ := (X.vector x).1.finite
  exact CountableSchur.finite_translates X.V.subtype X.V.injective_subtype
    X.discrete.toMinimal.toInvariant.rotate x W (fun g ↦ hg g.val g.property)

theorem open_stabilizer (x : X.V) :
    {g : FiniteGL K n | X.discrete.toMinimal.space.action g x = x} ∈ 𝓝 1 := by
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (X.vector x).1.smooth 1] with g hg
  exact (show X.discrete.toMinimal.space.action g x = X.discrete.toMinimal.space.action 1 x from
    Subtype.ext hg).trans (by rw [map_one,Module.End.one_apply])

end ClassicalSpace

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- WhittakerAdeles
section



/-! # The nonzero global integral on the specified cuspidal space -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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

/-- Positive finite trace character. -/
def finitePhase (t : CuspidalModel.FiniteRing K) : ℂ := (psi t).val.down

theorem finitePhase_add (x y : CuspidalModel.FiniteRing K) :
    finitePhase (x+y) = finitePhase x * finitePhase y := by
  unfold finitePhase
  rw [psi_add]
  rfl

theorem finitePhase_integral (z : ∀ v : Place K, FiniteUnits.integers v) :
    finitePhase (FiniteUnits.inclusion K z) = 1 := by
  have h : FiniteUnits.inclusion K z ∈ CuspidalModel.integral K := by
    intro v
    exact (integral_entry _ v).mpr (z v).property
  unfold finitePhase
  rw [psi_integral h]
  rfl

theorem finitePhase_nonzero (x : CuspidalModel.FiniteRing K) : finitePhase x ≠ 0 :=
  fun h ↦ (psi x).ne_zero (ULift.ext _ _ h)

theorem finitePhase_diagonal (x : K) :
    finitePhase (adele K x) =
      Complex.exp ((Algebra.trace ℚ K x : ℂ) * (2 * Real.pi * Complex.I)) := by
  unfold finitePhase
  rw [psi_eq _ (x:=x) (by rw [sub_self]; exact zero_mem _)]
  rfl

def traceCharacter (K : Type u) [Field K] [NumberField K] :
    FormTests.SplitPhase K (realRing K) (CuspidalModel.FiniteRing K) :=
  FormTests.TracePhase.tracePair evalAt (original K) (fun _ _ ↦ rfl)
    (fun s ↦ (continuous_apply s).comp continuous_subtype_val)
    finitePhase finitePhase_add finitePhase_integral finitePhase_nonzero finitePhase_diagonal

namespace ClassicalSpace
variable (X : ClassicalSpace K n)

theorem periods : ((traceCharacter K).unipotent n).Forms X.V :=
  (traceCharacter K).forms (fun x ↦ (X.vector x).1.continuous)
    (fun x γ y ↦ congrArg ULift.down (X.discrete.left x.val x.property γ y))

/-- Nonvanishing of a single Fourier integral with the fixed trace
character on the compact quotient N(K) ∖ N(𝔸). -/
def Nonvanishing : Prop := X.periods.Nonvanishing

theorem whittaker (h : X.Nonvanishing) : GlobalCoefficient X.discrete.toMinimal.space := by
  let a : FiniteGL K n → X.V → X.V := fun b x ↦ X.discrete.toMinimal.space.action b x
  have ha : FormTests.PeriodData.RightAction a := fun _ _ ↦ rfl
  obtain ⟨f,hf,e⟩ := (traceCharacter K).functional X.periods h ha
  refine ⟨f,hf,fun b hb hd x hx y ↦ ?_⟩
  apply ULift.ext
  have eq := e b ⟨hb,hd⟩ y
  change (f (a b y)).down = (psi (firstSuperdiagonal b.val)).val.down * (f y).down at eq
  rw [psi_eq _ hx] at eq
  exact eq

end ClassicalSpace

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- AdelicBoxes
section



/-! # Compact open levels inside open stabilizers -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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

namespace IntegralFamily

abbrev compact (v : Place K) (n : ℕ) := (panel v).hyp (Ix.{u} n)
abbrev Family (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  ∀ v : Place K, ↥(compact v n)

def intoIntegers (v : Place K) : (panel v).O → integers v :=
  fun x ↦ FiniteUnits.equiv v ((panelCopy v).symm x)

theorem intoIntegers_val (v : Place K) (x : (panel v).O) :
    (intoIntegers v x).val = CuspidalModel.component v x.val := by
  obtain ⟨a,rfl⟩ := (panelCopy v).surjective x
  rw [intoIntegers,RingEquiv.symm_apply_apply]
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K:=FractionRing (O v)) (L:=fieldAt v) (FiniteUnits.equiv v) a).symm

theorem intoIntegers_continuous (v : Place K) :
    letI := (placeTopology v).top
    Continuous (intoIntegers v) := by
  letI := (placeTopology v).top
  have h : Continuous (panelCopy v).symm := by
    apply (into_openEmbedding v).isInducing.continuous_iff.mpr
    refine continuous_subtype_val.congr (fun x ↦ ?_)
    obtain ⟨a,rfl⟩ := (panelCopy v).surjective x
    rw [Function.comp_apply,RingEquiv.symm_apply_apply]
    rfl
  exact (FiniteUnits.equiv_continuous v).comp h

def entry (v : Place K) (i j : Ix.{u} n) (x : compact v n) : (panel v).O :=
  ⟨x.val.val i j,Control.Panel.Place.hyp_entry x.property i j⟩

def mat (x : Family K n) :
    Matrix (Ix.{u} n) (Ix.{u} n) (FiniteAdeleRing (𝓞 K) K) :=
  Matrix.of fun i j ↦ FiniteUnits.inclusion K
    (fun v ↦ intoIntegers v (entry v i j (x v)))

theorem slice (x : Family K n) (v : Place K) :
    (atPlace v).mapMatrix (mat x) = (x v).val.val := by
  apply Matrix.ext
  intro i j
  change (CuspidalModel.component v).symm
    (intoIntegers v (entry v i j (x v))).val = (x v).val.val i j
  rw [intoIntegers_val,RingEquiv.symm_apply_apply]
  rfl

def join (x : Family K n) : FiniteGL K n where
  val := mat x
  inv := mat x⁻¹
  val_inv := by
    apply matrix_by_place
    intro v
    rw [map_mul,slice,slice,map_one]
    exact (x v).val.val_inv
  inv_val := by
    apply matrix_by_place
    intro v
    rw [map_mul,slice,slice,map_one]
    exact (x v).val.inv_val

theorem join_projection (x : FiniteGL K n) (h : ∀ v, projection v n x ∈ compact v n) :
    join (fun v ↦ ⟨projection v n x,h v⟩) = x := by
  apply Units.ext
  apply matrix_by_place
  intro v
  exact slice _ _

theorem basis (U : Set (FiniteGL K n)) (hu : U ∈ 𝓝 1) :
    ∃ L : FiniteLevel K n, ∀ g ∈ L.product, g ∈ U := by
  letI : ∀ v : Place K, TopologicalSpace (panel v).F := fun v ↦ (placeTopology v).top
  haveI : ∀ v : Place K, IsTopologicalRing (panel v).F := fun v ↦ (placeTopology v).ring
  haveI : ∀ v : Place K, NonarchimedeanGroup (LocalGL n v) :=
    fun v ↦ (placeTopology v).nonarch_gl _
  have ho (v : Place K) : IsOpen (compact v n : Set (LocalGL n v)) :=
    ((placeTopology v).open_gl (Ix.{u} n)).isOpen_range
  have hk (v : Place K) : IsCompact (compact v n : Set (LocalGL n v)) :=
    (placeTopology v).compact_gl _
  have hm : Continuous (mat (K:=K) (n:=n)) := by
    refine continuous_matrix fun i j ↦ (FiniteUnits.inclusion_open K).continuous.comp ?_
    apply continuous_pi
    intro v
    apply (intoIntegers_continuous v).comp
    apply continuous_induced_rng.mpr
    exact (Units.continuous_val.comp
      (continuous_subtype_val.comp (continuous_apply v))).matrix_elem i j
  have hj : Continuous (join (K:=K) (n:=n)) :=
    Units.continuous_iff.mpr ⟨hm,hm.comp continuous_inv⟩
  obtain ⟨L,hl,hc,hf,hh⟩ := FormTests.compact_boxes (Y:=LocalGL n) (fun v ↦ compact v n)
    ho hk (fun v ↦ projection v n) join hj join_projection U hu
  refine ⟨⟨L,hl,hc,hf⟩,fun g hg ↦ hh g ?_⟩
  exact fun v ↦ Subgroup.mem_iInf.mp hg v
end IntegralFamily

theorem ClassicalSpace.smooth (X : ClassicalSpace K n) (x : X.V) :
    ∃ L : FiniteLevel K n, ∀ g ∈ L.product, X.discrete.toMinimal.space.action g x = x :=
  IntegralFamily.basis _ (X.open_stabilizer x)

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
