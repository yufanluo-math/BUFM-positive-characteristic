import RedITMixed
import RedITSlope
import CoreBatch10066
import Mathlib.Topology.ContinuousMap.Compact
import CoreBatch10057
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension


-- RedITDeriv
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {f g : ℝ → space C} [MeasurableSpace G] [BorelSpace G]
    {I : Type z} [Fintype I] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (X : I → Motion C)

theorem Family.size_tendsto (h : Family f g) (t : ℝ) (k : ℕ) :
    Tendsto (fun d => size μ X k (error f g t d)) (𝓝[≠] 0) (𝓝 0) := by
  induction k generalizing f g with
  | zero => exact h.l1_tendsto μ t
  | succ k ih =>
    have h1 := tendsto_finset_sum (a:=fun _ => (0:ℝ)) Finset.univ (fun i _ => ih (h.D (X i)))
    have h2 := (ih h).add h1
    simpa only [size,error,map_sub,map_smul,Finset.sum_const_zero,add_zero] using h2

variable {μ X} {L : space C →ₗ[ℂ] Y}

theorem Family.apply (h : Family f g) (hL : FiniteOrder (scale μ X) L) (t : ℝ) :
    HasDerivAt (fun s => L (f s)) (L (g t)) t := by
  obtain ⟨k,B,_,hL⟩ := hL
  have h1 : Tendsto (fun d => B * size μ X k (error f g t d)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero] using (h.size_tendsto μ X t k).const_mul B
  have h2 : Tendsto (fun d => L (error f g t d)) (𝓝[≠] 0) (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun d => hL _) h1
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [error,map_sub,map_smul,Complex.coe_smul,norm_zero] using h2.norm

lemma Motion.D_shift (V : Motion C) (t : ℝ) (p : space C) :
    V.D (V.shift t p) = V.shift t (V.D p) := by
  apply Subtype.ext
  funext x
  have h := V.covariance p (q:=V.shift t p) (U:=V.act t) (a:=1) (fun _ => rfl)
    (fun s y => by rw [one_mul,← V.add,← V.add,add_comm]) x
  simpa only [one_smul,shift_apply] using h

theorem Motion.integrate (V : Motion C) (hL : FiniteOrder (scale μ X) L)
    {c : ℂ} (he : ∀ p, L (V.D p) = c • L p) (p : space C) (t : ℝ) :
    L (V.shift t p) = Complex.exp (c * t) • L p := by
  let F := fun _ : Unit => fun t => L (V.shift t p)
  have h : ∀ q t, HasDerivAt (F q) (c • F q t + (0:Y)) t := by
    intro q t
    rw [add_zero]
    have ht := (V.family p).apply hL t
    rw [← V.D_shift,he] at ht
    exact ht
  have hd : ∀ s, HasDerivAt (twist c F ()) 0 s := by
    intro s
    have ht := twist_deriv (f:=F) (g:=0) h () s
    simpa only [twist,Pi.zero_apply,smul_zero] using ht
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [twist,F,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul,V.shift_zero] at hc
  rw [← hc,smul_smul,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_smul]

theorem Motion.differentiate (V : Motion C) (hL : FiniteOrder (scale μ X) L)
    {a : ℝ → ℂ} {c : ℂ} (ha : HasDerivAt a c 0)
    (he : ∀ t p, L (V.shift t p) = a t • L p) (p : space C) :
    L (V.D p) = c • L p := by
  have h := (V.family p).apply hL 0
  rw [V.shift_zero] at h; simp_rw [he] at h
  exact h.unique (ha.smul_const (L p))


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITStratum
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {f g : G → ℂ} {U V : Set G}
    {L : space C →ₗ[ℂ] Y} {J : Type*}

lemma Erases.congr (hf : Smooth C f) (e : Erases L U f) (h : ∀ x ∈ U, f x = g x) :
    Erases L U g := by
  intro hg p hp
  have he : multiply hg p = multiply hf p := by
    apply Subtype.ext
    funext x
    rw [multiply_apply,multiply_apply]
    by_cases h' : x ∈ tsupport p.val
    · rw [h x (hp h')]
    rw [image_eq_zero_of_nmem_tsupport h',mul_zero,mul_zero]
  rw [he]
  exact e _ p hp

lemma Null.congr (e : Null L U f) (hg : Smooth C g) (h : ∀ x ∈ U, f x = g x) :
    Null L U g :=
  ⟨hg,e.kill.congr e.smooth h,e.conjKill.congr e.smooth.conjugate
    (fun x hx => congrArg _ (h x hx))⟩

lemma Erases.vanishes (hf : Smooth C f) (e : Erases L U f) (h : ∀ x ∈ U, f x ≠ 0) :
    Vanishes L U := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := divide hf p (fun x hx => h x (hp hx))
  exact e _ _ (hq.trans hp)

def Eigen (L : space C →ₗ[ℂ] Y) (X : Motion C) (a : ℂ) : Prop :=
  ∀ p, L (X.D p) = a • L p

lemma Eigen.comp {X : Motion C} {a : ℂ} (e : Eigen L X a)
    (hf : Smooth C f) (h : ∀ t x, f (X.act t x) = f x) :
    Eigen (L.comp (multiply hf)) X a := by
  intro p
  have he : X.D (multiply hf p) = multiply hf (X.D p) := by
    rw [X.product_D]
    have h0 : multiply (X.smooth_raw hf) p = 0 := by
      apply Subtype.ext
      funext x
      simp only [multiply_apply,Motion.raw,h,deriv_const',zero_mul]
      rfl
    rw [h0,zero_add]
  exact (congrArg L he.symm).trans (e _)

lemma weighted {X : Motion C} {a : ℂ} (hf : Smooth C f) (e : Eigen L X a ∨ f = 0)
    (hn : Null L U (X.raw f)) (p : space C) (hp : tsupport p.val ⊆ U) :
    L (multiply hf (X.D p)) = a • L (multiply hf p) := by
  rcases e with e|e
  · have he := e (multiply hf p)
    rwa [X.product_D,map_add,hn.kill _ _ hp,zero_add] at he
  subst f
  have hz : ∀ q, multiply hf q = 0 := fun q => Subtype.ext (zero_mul q.val)
  rw [hz,hz,map_zero,smul_zero]

lemma weighted_sum [Fintype J] {X : J → Motion C} {a : J → ℂ} {b : J → G → ℂ}
    (hb : ∀ j, Smooth C (b j)) (e : ∀ j, Eigen L (X j) (a j) ∨ b j = 0)
    (hn : ∀ j, Null L U ((X j).raw (b j))) (p : space C) (hp : tsupport p.val ⊆ U) :
    L (∑ j, multiply (hb j) ((X j).D p)) =
      L (multiply (Smooth.sum (s:=Finset.univ) (fun j _ => (hb j).smul (a j))) p) := by
  have he : multiply (Smooth.sum (s:=Finset.univ) (fun j _ => (hb j).smul (a j))) p =
      ∑ j, a j • multiply (hb j) p := by
    apply Subtype.ext
    funext x
    simp only [multiply_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => (weighted (hb j) (e j) (hn j) p hp).trans (map_smul _ _ _).symm

variable [MeasurableSpace G] [BorelSpace G] {I : Type z} [Fintype I]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {X : I → Motion C}
    {P : (space C →ₗ[ℂ] Y) → Prop}

theorem restrict_complex [Fintype J] {w : J → G → ℂ} (hw : ∀ j, Smooth C (w j))
    (hP : ∀ j (f : ℂ → ℂ) (hf : Smooth C (fun x => f (w j x))) T, P T →
      P (T.comp (multiply hf)))
    (hl : FiniteOrder (scale μ X) L) (hL : P L) (hv : Vanishes L V)
    (hwv : ∀ g ∈ U, ∀ j, w j g ≠ 0 → g ∈ V)
    (hbase : ∀ T, P T → (∀ j, Null T U (w j)) → Vanishes T U) :
    Vanishes L U := by
  let z := fun j : J × Bool => if j.2 then (-Complex.I) • w j.1 else w j.1
  have hz : ∀ j, Smooth C (z j) := by
    intro j
    unfold z
    split
    · exact (hw _).smul _
    exact hw _
  refine restrict_stratum (P:=P) hz ?_ hl hL hv ?_ ?_
  · rintro ⟨j,b⟩
    cases b
    · exact hP j (fun a => (a.re:ℂ)) _
    exact hP j (fun a => (((-Complex.I)*a).re:ℂ)) _
  · rintro g hg ⟨j,b⟩ he
    apply hwv g hg j
    intro hn
    apply he
    cases b <;> simp [z,hn]
  intro T hT ht
  apply hbase T hT
  intro j
  apply Null.of_components (hw j) (ht (j,false))
  simpa only [z,if_true,Pi.smul_apply,smul_eq_mul,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using
    ht (j,true)


end BUFM.Jacquet.Whittaker.Tests
end
#print axioms BUFM.Jacquet.Whittaker.Tests.restrict_complex

end


-- RedIJWords
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {I : Type z}

def words (I : Type z) [Fintype I] : ℕ → Finset (List I)
  | 0 => {[]}
  | k+1 => words I k ∪ Finset.univ.biUnion (fun i => (words I k).image (fun w => w ++ [i]))

variable (D : I → Motion C)

def chain : List I → End ℂ (space C)
  | [] => LinearMap.id
  | i::w => (D i).D.comp (chain w)

lemma chain_support (w : List I) (p : space C) : tsupport (chain D w p).val ⊆ tsupport p.val := by
  induction w with
  | nil => exact subset_rfl
  | cons i w ih => exact ((D i).tsupport_D _).trans ih

lemma chain_append (w : List I) (i : I) (p : space C) :
    chain D (w ++ [i]) p = chain D w ((D i).D p) := by
  induction w with
  | nil => rfl
  | cons j w ih => exact congrArg (D j).D ih

abbrev Fiber (K : Set G) (s : Finset (List I)) := ↥s → ContinuousMap K ℂ

def jet (K : Set G) (s : Finset (List I)) : space C →ₗ[ℂ] Fiber K s where
  toFun p w := ⟨fun x => (chain D w.val p).val x.val,
    (Tests.continuous _).comp continuous_subtype_val⟩
  map_add' p q := by
    funext w
    apply ContinuousMap.ext
    intro x
    change (chain D w.val (p+q)).val x.val = _
    rw [map_add]
    rfl
  map_smul' a p := by
    funext w
    apply ContinuousMap.ext
    intro x
    change (chain D w.val (a • p)).val x.val = _
    rw [map_smul]
    rfl

variable [Fintype I] {K : Set G} [CompactSpace K]

lemma jet_le (s : Finset (List I)) (p : space C) (w : List I) (hw : w ∈ s)
    (x : G) (hx : x ∈ K) : ‖(chain D w p).val x‖ ≤ ‖jet D K s p‖ :=
  ((jet D K s p ⟨w,hw⟩).norm_coe_le_norm ⟨x,hx⟩).trans (norm_le_pi_norm _ _)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

lemma size_control (K : Set G) [CompactSpace K] (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (B : ℝ) (p : space C), tsupport p.val ⊆ K →
      (∀ w ∈ words I k, ∀ x ∈ K, ‖(chain D w p).val x‖ ≤ B) → size μ D k p ≤ A * B := by
  induction k with
  | zero =>
    let u := K.indicator (fun _ => (1:ℝ))
    have hK := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
    have hu : Integrable u μ := (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const.mpr (.inr hK.measure_lt_top))
    refine ⟨∫ x, u x ∂μ,integral_nonneg (fun x => indicator_nonneg (fun _ _ => zero_le_one) _),
      fun B p hp hb => ?_⟩
    rw [size,l1,← integral_mul_const]
    have h := ((Tests.continuous p).integrable_of_hasCompactSupport (μ:=μ) (Tests.compact p)).norm
    refine integral_mono h (hu.mul_const B) (fun x => ?_)
    change ‖p.val x‖ ≤ u x * B
    by_cases hx : x ∈ K
    · rw [show u x = 1 from indicator_of_mem hx _,one_mul]
      exact hb [] (Finset.mem_singleton_self _) x hx
    rw [show u x = 0 from indicator_of_not_mem hx _,zero_mul,
      image_eq_zero_of_nmem_tsupport (mt (@hp x) hx),norm_zero]
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := ih
    refine ⟨A + ∑ _ : I, A,add_nonneg hA (Finset.sum_nonneg fun _ _ => hA),fun B p hp hb => ?_⟩
    rw [size,add_mul,Finset.sum_mul]
    apply add_le_add (ha _ _ hp (fun w hw => hb w (Finset.mem_union_left _ hw)))
    apply Finset.sum_le_sum
    intro i _
    apply ha _ _ (((D i).tsupport_D p).trans hp)
    intro w hw x hx
    rw [← chain_append]
    exact hb _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩)) x hx


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJFamily
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


variable {C : Chart G E} {I : Type z} (D : I → Motion C) {f : G → G → ℂ}

def Kernel (C : Chart G E) (f : G → G → ℂ) : Prop :=
  ∃ F : E × E → ℂ, ContDiff ℝ ∞ F ∧ ∀ y x, F (C.view y,C.view x) = f y x

def iter : List I → (G → ℂ) → G → ℂ
  | [], p => p
  | i::w,p => (D i).raw (iter w p)

lemma iter_chain (w : List I) (p : space C) : iter D w p.val = (chain D w p).val := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [iter,ih]; rfl

namespace Kernel

lemma continuous (h : Kernel C f) : Continuous (fun p : G × G => f p.1 p.2) := by
  obtain ⟨F,hF,hf⟩ := h
  simp_rw [← hf]
  exact hF.continuous.comp ((C.closed.continuous.comp continuous_fst).prodMk
    (C.closed.continuous.comp continuous_snd))

lemma single (h : Kernel C f) (y : G) : Smooth C (f y) := by
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨_,hF.comp (contDiff_const.prodMk contDiff_id),hf y⟩

lemma raw (h : Kernel C f) (X : Motion C) : Kernel C (fun y => X.raw (f y)) := by
  obtain ⟨F,hF,h⟩ := h
  let V := fun p : E × E => ((0:E),X.field p.2)
  have hV : ContDiff ℝ ∞ V := contDiff_const.prodMk (X.smooth_field.comp contDiff_snd)
  refine ⟨_,(hF.fderiv_right (m:=∞) (by simp)).clm_apply hV,?_⟩
  intro y x
  have hd := ((hF.differentiable (by simp)) (C.view y,C.view (X.act 0 x))).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const (0:ℝ) (C.view y)).prodMk (X.velocity x))
  have hh : Smooth C (f y) := ⟨_,hF.comp (contDiff_const.prodMk contDiff_id),h y⟩
  apply HasDerivAt.unique _ (X.deriv_zero hh x)
  simpa only [Function.comp_def,h,X.start,V] using hd

lemma iterated (h : Kernel C f) (w : List I) : Kernel C (fun y => iter D w (f y)) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.raw _

def sample (h : Kernel C f) (K : Set G) (s : Finset (List I)) (y : G) : Fiber K s :=
  fun w => ⟨fun x => iter D w.val (f y) x.val,
    ((h.iterated D w.val).single y).continuous.comp continuous_subtype_val⟩

theorem cont_sample (h : Kernel C f) (K : Set G) (s : Finset (List I)) :
    Continuous (h.sample D K s) := by
  apply continuous_pi
  intro w
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (h.iterated D w.val).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

lemma sample_jet (h : Kernel C f) (K : Set G) (s : Finset (List I)) (y : G) (p : space C)
    (e : ∀ x, f y x = p.val x) : h.sample D K s y = jet D K s p := by
  funext w
  apply ContinuousMap.ext
  intro x
  change iter D w.val (f y) x.val = _
  rw [funext e,iter_chain]
  rfl

end Kernel


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITPolynomial
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open Matrix Pivot
open scoped Matrix
variable {C : Chart G E} {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {M N : G → Matrix ι ι ℂ}

lemma Smooth.prod {J : Type*} {s : Finset J} {a : J → G → ℂ}
    (ha : ∀ j ∈ s, Smooth C (a j)) : Smooth C (fun x => ∏ j ∈ s, a j x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Smooth.const _ _
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (ha _ (Finset.mem_insert_self _ _)).mul
      (ih (fun _ h => ha _ (Finset.mem_insert_of_mem h)))

def SmoothMatrix (C : Chart G E) (M : G → Matrix ι ι ℂ) : Prop :=
  ∀ a b, Smooth C (fun g => M g a b)

namespace SmoothMatrix

lemma trans (h : SmoothMatrix C M) : SmoothMatrix C (fun g => (M g)ᵀ) := fun i j => h j i

lemma det (h : SmoothMatrix C M) : Smooth C (fun g => (M g).det) := by
  simp only [Matrix.det_apply']
  exact Smooth.sum fun σ _ => (Smooth.const _ _).mul (Smooth.prod fun i _ => h (σ i) i)

lemma adj (h : SmoothMatrix C M) : SmoothMatrix C (fun g => (M g).adjugate) := by
  intro i j
  simp only [adjugate_apply]
  apply det
  intro a b
  simp only [updateRow_apply]
  by_cases ha : a = j
  · simp only [if_pos ha];exact Smooth.const _ _
  simp only [if_neg ha];exact h _ _

lemma product (h : SmoothMatrix C M) (k : SmoothMatrix C N) :
    SmoothMatrix C (fun g => M g * N g) := by
  intro a b
  simp only [Matrix.mul_apply]
  exact Smooth.sum fun i _ => (h a i).mul (k i b)

lemma vector (h : SmoothMatrix C M) {x : G → ι → ℂ} (hx : ∀ i, Smooth C (fun g => x g i)) (a : ι) :
    Smooth C (fun g => (M g *ᵥ x g) a) := by
  simp only [mulVec,dotProduct]
  exact Smooth.sum fun i _ => (h _ _).mul (hx _)

lemma mask (h : SmoothMatrix C M) (m : ι) : SmoothMatrix C (fun g => block m (M g)) := by
  intro a b
  simp only [block_apply]
  by_cases ha : m < a ∧ m < b
  · simp only [if_pos ha];exact h _ _
  simp only [if_neg ha];exact Smooth.const _ _

lemma rhs_p (h : SmoothMatrix C M) (m i a : ι) : Smooth C (fun g => rhs m i (M g) a) := by
  simp only [rhs]
  by_cases ha : m < a
  · simp only [if_pos ha]
    simpa only [neg_one_smul] using (h a i).smul (-1)
  simp only [if_neg ha];exact Smooth.const _ _

lemma column (h : SmoothMatrix C M) (m i a : ι) : Smooth C (fun g => col m i (M g) a) :=
  (h.mask m).adj.vector (x:=fun g => rhs m i (M g)) (h.rhs_p m i) a

lemma value (h : SmoothMatrix C M) (m i a : ι) : Smooth C (fun g => vec m i (M g) a) :=
  h.vector (x:=fun g => col m i (M g)) (h.column m i) a

lemma left (h : SmoothMatrix C M) (m j : ι) (z : ℂ) :
    SmoothMatrix C (fun g => Pivot.X m j z (M g)) := by
  intro a b
  simp only [Pivot.X,of_apply]
  by_cases ha : a < j
  · simp only [if_pos ha]
    exact ((h.value m m a).smul z).mul (h.trans.column m j b)
  simp only [if_neg ha];exact Smooth.const _ _

lemma right (h : SmoothMatrix C M) (m j : ι) (z : ℂ) :
    SmoothMatrix C (fun g => Pivot.Y m j z (M g)) := by
  intro a b
  simp only [Pivot.Y,of_apply]
  by_cases hb : b < m
  · simp only [if_pos hb]
    exact ((h.column m m a).smul z).mul (h.trans.value m j b)
  simp only [if_neg hb];exact Smooth.const _ _

end SmoothMatrix


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITResidual
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open Matrix Pivot
open scoped Matrix
variable {C : Chart G E} {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {M N : G → Matrix ι ι ℂ} {U : Set G} {L : space C →ₗ[ℂ] Y} {m j : ι}

structure Transverse (L : space C →ₗ[ℂ] Y) (U : Set G) (M : G → Matrix ι ι ℂ) (m j : ι) : Prop where
  smooth : SmoothMatrix C M
  le : j ≤ m
  regular : ∀ g ∈ U, Pivot.regular m (M g)
  kill : ∀ b, j ≤ b → Null L U (fun g => vec m m (M g) b)

namespace Transverse

lemma other (h : Transverse L U M m j) (b : ι) (hb : m ≤ b) :
    Null L U (fun g => vec m j (M g)ᵀ b) := by
  rcases hb.eq_or_lt with e|e
  · subst b
    exact (h.kill j le_rfl).congr (h.smooth.trans.value m j m)
      (fun g hg => vec_symmetric le_rfl h.le _ (delta_ne (h.regular g hg)))
  exact (Null.zero L U).congr (h.smooth.trans.value m j b)
    (fun _ _ => (vec_large e h.le _).symm)

lemma residual (h : Transverse L U M m j) (z : ℂ) (a b : ι) :
    Null L U (fun g => ((Pivot.X m j z (M g) * M g) - M g * Pivot.Y m j z (M g)) a b) := by
  simp only [Matrix.sub_apply,X_mul,mul_Y]
  rcases lt_or_ge a j with ha|ha <;> rcases lt_or_ge b m with hb|hb
  · simp only [if_pos ha,if_pos hb,sub_self];exact Null.zero _ _
  · simp only [if_pos ha,if_neg (not_lt.mpr hb),sub_zero]
    exact (h.other b hb).mul_left ((h.smooth.value m m a).smul z)
  · simp only [if_neg (not_lt.mpr ha),if_pos hb,zero_sub]
    exact (((h.kill a ha).smul z).mul (h.smooth.trans.value m j b)).neg
  simp only [if_neg (not_lt.mpr ha),if_neg (not_lt.mpr hb),sub_zero]
  exact Null.zero _ _

lemma translated (h : Transverse L U M m j) (hn : SmoothMatrix C N) (z : ℂ) (a b : ι) :
    Null L U (fun g => (N g * (Pivot.X m j z (M g) * M g - M g * Pivot.Y m j z (M g))) a b) := by
  change Null L U (fun g => ∑ k, N g a k * (Pivot.X m j z (M g) * M g - M g * Pivot.Y m j z (M g)) k b)
  exact Null.sum fun k _ => (h.residual z k b).mul_left (hn a k)

lemma divergence_left (h : Transverse L U M m j) {a b : ι} (ha : a < j) (hb : j ≤ b)
    (z c : ℂ) (D : Motion C)
    (hd : ∀ t g, M (D.act t g) = transvection a b ((t:ℂ)*c) * M g) :
    Null L U (D.raw (fun g => Pivot.X m j z (M g) a b)) := by
  let f := fun g => z * vec m m (M g) b * col m j (M g)ᵀ b
  have hf : Null L U f := ((h.kill _ hb).smul z).mul (h.smooth.trans.column m j b)
  have he : D.raw (fun g => Pivot.X m j z (M g) a b) = c • f := by
    funext g
    simp only [Motion.raw,hd,X_shear h.le ha]
    simpa only [Complex.ofReal_one,one_mul] using
      (((((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const c).mul_const (f g)).const_add
        (Pivot.X m j z (M g) a b)).deriv
  rw [he]
  exact hf.smul _

lemma divergence_right (h : Transverse L U M m j) {a b : ι} (ha : m ≤ a) (hb : b < m)
    (z c : ℂ) (D : Motion C)
    (hd : ∀ t g, M (D.act t g) = M g * transvection a b ((t:ℂ)*c)) :
    Null L U (D.raw (fun g => Pivot.Y m j z (M g) a b)) := by
  let f := fun g => z * col m m (M g) a * vec m j (M g)ᵀ a
  have hf : Null L U f := (h.other _ ha).mul_left ((h.smooth.column m m a).smul z)
  have he : D.raw (fun g => Pivot.Y m j z (M g) a b) = c • f := by
    funext g
    simp only [Motion.raw,hd,Y_shear hb]
    simpa only [Complex.ofReal_one,one_mul] using
      (((((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const c).mul_const (f g)).const_add
        (Pivot.Y m j z (M g) a b)).deriv
  rw [he]
  exact hf.smul _

end Transverse


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJCell
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


variable {C : Chart G E} {U : Set G}

structure Cell (C : Chart G E) (U : Set G) where
  open_ : IsOpen U
  one : (1:G) ∈ U
  N : G → G
  B : G → G
  N_one : N 1 = 1
  B_one : B 1 = 1
  decomp : ∀ x ∈ U, N x * B x = x
  stable : ∀ x ∈ U, ∀ y, N x * y * B x ∈ U ↔ y ∈ U
  compN : ∀ x ∈ U, ∀ y ∈ U, N (N x * y * B x) = N x * N y
  compB : ∀ x ∈ U, ∀ y ∈ U, B (N x * y * B x) = B y * B x
  smooth : ∀ K : Set G, IsCompact K → K ⊆ U →
    ∃ N' B' : E → E, ContDiff ℝ ∞ N' ∧ ContDiff ℝ ∞ B' ∧
      ∀ x ∈ K, N' (C.view x) = C.view (N x) ∧ B' (C.view x) = C.view (B x)

namespace Cell
variable (A : Cell C U) {x y s : G}

def move (x y : G) := A.N x * y * A.B x
def undo (x y : G) := (A.N x)⁻¹ * y * (A.B x)⁻¹
def turn (x : G) := A.undo x 1
def pull (x : G) : End ℂ (space C) := (left C (A.N x)⁻¹).comp (right C (A.B x)⁻¹)

lemma pull_apply (x : G) (p : space C) (y : G) : (A.pull x p).val y = p.val (A.undo x y) := rfl

lemma undo_move (x y : G) : A.undo x (A.move x y) = y := by
  simp only [move,undo,← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right]

lemma move_undo (x y : G) : A.move x (A.undo x y) = y := by
  simp only [move,undo,← mul_assoc,mul_inv_cancel,one_mul,inv_mul_cancel_right]

lemma move_one (hx : x ∈ U) : A.move x 1 = x := by rw [move,mul_one,A.decomp x hx]
lemma one_move (x : G) : A.move 1 x = x := by rw [move,A.N_one,A.B_one,one_mul,mul_one]
lemma one_undo (x : G) : A.undo 1 x = x := by rw [← A.one_move x,A.undo_move,A.one_move]
lemma pull_one (p : space C) : A.pull 1 p = p :=
  Subtype.ext (funext fun x => by rw [pull_apply,one_undo])

lemma move_mem (hx : x ∈ U) (hy : y ∈ U) : A.move x y ∈ U := (A.stable x hx y).mpr hy
lemma undo_mem (hx : x ∈ U) (hy : y ∈ U) : A.undo x y ∈ U :=
  (A.stable x hx _).mp (show A.move x (A.undo x y) ∈ U by rw [move_undo];exact hy)

lemma turn_mem (hx : x ∈ U) : A.turn x ∈ U := A.undo_mem hx A.one

lemma combine (hx : x ∈ U) (hy : y ∈ U) (z : G) :
    A.move (A.move x y) z = A.move x (A.move y z) := by
  simp only [move,A.compN x hx y hy,A.compB x hx y hy]
  simp only [mul_assoc]

lemma inverse_shift (hx : x ∈ U) (hy : y ∈ U) (z : G) :
    A.undo (A.move x y) (A.move x z) = A.undo y z := by
  have h := A.combine hx hy (A.undo y z)
  rw [move_undo] at h
  rw [← h,undo_move]

lemma changed (hx : x ∈ U) (hy : y ∈ U) : A.undo (A.move x y) x = A.turn y := by
  simpa only [A.move_one hx,turn] using A.inverse_shift hx hy 1

lemma turn_turn (hx : x ∈ U) : A.turn (A.turn x) = x := by
  have h := A.changed hx (A.turn_mem hx)
  rw [show A.move x (A.turn x) = 1 from A.move_undo _ _,one_undo] at h
  exact h.symm

lemma transitive (hx : x ∈ U) (hy : y ∈ U) : ∃ s ∈ U, A.move s x = y := by
  refine ⟨A.move y (A.turn x),A.move_mem hy (A.turn_mem hx),?_⟩
  rw [combine _ hy (A.turn_mem hx)]
  have h' : A.move (A.turn x) x = 1 := by
    have he := A.move_undo (A.turn x) 1
    change A.move (A.turn x) (A.turn (A.turn x)) = 1 at he
    rwa [A.turn_turn hx] at he
  rw [h',move_one _ hy]

lemma cont_move (x : G) : Continuous (A.move x) :=
  (continuous_const.mul continuous_id).mul continuous_const

lemma cont_undo (x : G) : Continuous (A.undo x) :=
  (continuous_const.mul continuous_id).mul continuous_const

end Cell


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJIntegrate
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory
variable {C : Chart G E} {I : Type z} (D : I → Motion C) {f g : G → G → ℂ}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {w z : G → ℂ}

def avg (μ : Measure G) (w : G → ℂ) (f : G → G → ℂ) (x : G) := ∫ y, w y * f y x ∂μ

namespace Kernel

lemma integrable (h : Kernel C f) (hw : Continuous w) (hc : HasCompactSupport w) (x : G) :
    Integrable (fun y => w y * f y x) μ :=
  (hw.mul (h.continuous.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    hc.mul_right

lemma bound (h : Kernel C f) (hw : Continuous w) (hc : HasCompactSupport w)
    (X : Motion C) (x : G) :
    ∃ B : G → ℝ, Integrable B μ ∧ ∀ y, ∀ t ∈ Metric.ball (0:ℝ) 1,
      ‖w y * f y (X.act t x)‖ ≤ B y := by
  have hcont : Continuous (fun p : G × ℝ => w p.1 * f p.1 (X.act p.2 x)) :=
    (hw.comp continuous_fst).mul
      (h.continuous.comp (continuous_fst.prodMk (X.joint.comp (continuous_snd.prodMk continuous_const))))
  obtain ⟨A,hA⟩ := ((show IsCompact (tsupport w) from hc).prod (isCompact_closedBall (0:ℝ) 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨(tsupport w).indicator (fun _ => A),
    (integrable_indicator_iff (isClosed_tsupport w).measurableSet).mpr
      (integrableOn_const.mpr (.inr hc.measure_lt_top)),fun y t ht => ?_⟩
  by_cases hy : y ∈ tsupport w
  · rw [indicator_of_mem hy]
    exact hA (y,t) ⟨hy,Metric.ball_subset_closedBall ht⟩
  rw [indicator_of_not_mem hy,image_eq_zero_of_nmem_tsupport hy,zero_mul,norm_zero]

lemma raw_avg (h : Kernel C f) (hw : Continuous w) (hc : HasCompactSupport w) (X : Motion C) :
    X.raw (avg μ w f) = avg μ w (fun y => X.raw (f y)) := by
  funext x
  obtain ⟨B,hB,hb⟩ := (h.raw X).bound μ hw hc X x
  let F := fun t y => w y * f y (X.act t x)
  let F' := fun t y => w y * X.raw (f y) (X.act t x)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=F')
    (bound:=B) (x₀:=0) zero_lt_one
    (Eventually.of_forall fun _ => (h.integrable μ hw hc _).aestronglyMeasurable)
    (h.integrable μ hw hc _) ((h.raw X).integrable μ hw hc _).aestronglyMeasurable
    (Eventually.of_forall hb) hB (Eventually.of_forall fun y t _ =>
      (X.deriv (h.single y) x t).const_mul (w y))
  simpa only [Motion.raw,avg,F,F',X.start] using he.2.deriv

lemma iter_avg (h : Kernel C f) (hw : Continuous w) (hc : HasCompactSupport w) (u : List I) :
    iter D u (avg μ w f) = avg μ w (fun y => iter D u (f y)) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [iter,ih]
    exact (h.iterated D u).raw_avg μ hw hc (D i)

end Kernel

lemma iter_eqOn {U : Set G} (hU : IsOpen U) (h : EqOn w z U) (u : List I) :
    EqOn (iter D u w) (iter D u z) U := by
  induction u with
  | nil => exact h
  | cons i u ih =>
    intro x hx
    have ht : Tendsto (fun t => (D i).act t x) (𝓝 0) (𝓝 x) := by
      simpa only [Function.comp_def,id_eq,(D i).start] using
        ((D i).joint.comp (continuous_id.prodMk (continuous_const (y:=x)))).tendsto 0
    exact EventuallyEq.deriv_eq ((ht.eventually (hU.eventually_mem hx)).mono fun t ht => ih ht)


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITComponents
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory
variable {C : Chart G E} {f g : G → ℂ} {U V : Set G}
    {L : space C →ₗ[ℂ] Y}

lemma Motion.raw_point (D : Motion C) (hf : Smooth C f) (A : ℂ →L[ℝ] ℂ) :
    D.raw (fun x => A (f x)) = (fun x => A (D.raw f x)) :=
  funext fun x => (A.hasFDerivAt.comp_hasDerivAt _ (D.deriv_zero hf x)).deriv

lemma Motion.raw_re (D : Motion C) (hf : Smooth C f) :
    D.raw (fun x => ((f x).re:ℂ)) = (fun x => ((D.raw f x).re:ℂ)) :=
  D.raw_point hf (Complex.ofRealCLM.comp Complex.reCLM)

lemma Motion.raw_im (D : Motion C) (hf : Smooth C f) :
    D.raw (fun x => ((f x).im:ℂ)) = (fun x => ((D.raw f x).im:ℂ)) :=
  D.raw_point hf (Complex.ofRealCLM.comp Complex.imCLM)

lemma Motion.raw_zero (D : Motion C) : D.raw (fun _ => 0) = (fun _ => 0) :=
  funext fun _ => (hasDerivAt_const (0:ℝ) (0:ℂ)).deriv

lemma Vanishes.subset (h : Vanishes L U) (hs : V ⊆ U) : Vanishes L V :=
  fun p hp => h p (hp.trans hs)

lemma Vanishes.on_univ (h : Vanishes L univ) : ∀ p, L p = 0 :=
  fun p => h p (subset_univ _)

lemma Erases.smul (e : Erases L U f) (hf : Smooth C f) (a : ℂ) : Erases L U (a • f) := by
  change Erases L U ((fun _ => a) * f)
  rw [mul_comm]
  exact e.mul hf (Smooth.const _ _)

lemma Erases.add_combo (e : Erases L U f) (e' : Erases L U g)
    (hf : Smooth C f) (hg : Smooth C g) (a b : ℂ) : Erases L U (a • f + b • g) :=
  Erases.add (hf.smul a) (hg.smul b) (e.smul hf a) (e'.smul hg b)


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJDomain
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


variable {C : Chart G E} {U : Set G}

namespace Cell
variable (A : Cell C U) {x y s : G} {K H : Set G}

def reverse (p : space C) (y : G) : ℂ := U.indicator (fun t => p.val (A.turn t)) y

lemma reverse_of_mem (p : space C) (hy : y ∈ U) : A.reverse p y = p.val (A.turn y) :=
  indicator_of_mem hy _

lemma reverse_out (p : space C) (hy : y ∉ U) : A.reverse p y = 0 := indicator_of_not_mem hy _

lemma pull_support (x : G) (p : space C) :
    tsupport (A.pull x p).val ⊆ A.move x '' tsupport p.val := by
  refine closure_minimal (fun y hy => ?_) ((Tests.compact p).image (A.cont_move x)).isClosed
  exact ⟨A.undo x y,subset_tsupport _ hy,A.move_undo _ _⟩

def sweep (H K : Set G) := (fun a : G × G => A.move a.1 a.2) '' (H ×ˢ K)

lemma sweep_sub (hH : H ⊆ U) (hK : K ⊆ U) : A.sweep H K ⊆ U := by
  rintro _ ⟨a,ha,rfl⟩
  exact A.move_mem (hH ha.1) (hK ha.2)

lemma sweep_pull (hx : x ∈ H) {p : space C} (hp : tsupport p.val ⊆ K) :
    tsupport (A.pull x p).val ⊆ A.sweep H K := by
  apply (A.pull_support x p).trans
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨(x,y),⟨hx,hp hy⟩,rfl⟩

variable [LocallyCompactSpace G]

lemma lift (hK : IsCompact K) (hk : K ⊆ U) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ∃ N' B' : E → E, ContDiff ℝ ∞ N' ∧ ContDiff ℝ ∞ B' ∧
        ∀ x ∈ W, N' (C.view x) = C.view (A.N x) ∧ B' (C.view x) = C.view (A.B x) := by
  obtain ⟨L,hL,hl,hu⟩ := exists_compact_between hK A.open_ hk
  obtain ⟨n,b,hn,hb,he⟩ := A.smooth _ hL hu
  exact ⟨_,isOpen_interior,hl,interior_subset.trans hu,n,b,hn,hb,
    fun x hx => he x (interior_subset hx)⟩

lemma at_factors (hx : x ∈ U) : ContinuousAt A.N x ∧ ContinuousAt A.B x := by
  obtain ⟨W,hW,hw,_,n,b,hn,hb,he⟩ := A.lift isCompact_singleton (singleton_subset_iff.mpr hx)
  have h := hW.eventually_mem (hw (mem_singleton x))
  constructor
  · apply C.closed.isEmbedding.isInducing.continuousAt_iff.mpr
    exact (hn.continuous.comp C.closed.continuous).continuousAt.congr (h.mono fun _ hy => (he _ hy).1)
  apply C.closed.isEmbedding.isInducing.continuousAt_iff.mpr
  exact (hb.continuous.comp C.closed.continuous).continuousAt.congr (h.mono fun _ hy => (he _ hy).2)

lemma at_turn (hx : x ∈ U) : ContinuousAt A.turn x := by
  obtain ⟨h₁,h₂⟩ := A.at_factors hx
  exact (h₁.inv.mul continuousAt_const).mul h₂.inv

lemma sweep_compact (hh : H ⊆ U) (hH : IsCompact H) (hK : IsCompact K) :
    IsCompact (A.sweep H K) := by
  apply (hH.prod hK).image_of_continuousOn
  intro x hx
  obtain ⟨h₁,h₂⟩ := A.at_factors (hh hx.1)
  exact (((h₁.comp continuous_fst.continuousAt).mul continuous_snd.continuousAt).mul
    (h₂.comp continuous_fst.continuousAt)).continuousWithinAt

lemma reverse_support {p : space C} (hp : tsupport p.val ⊆ U) :
    tsupport (A.reverse p) ⊆ A.turn '' tsupport p.val := by
  have hc : ContinuousOn A.turn (tsupport p.val) := fun x hx => (A.at_turn (hp hx)).continuousWithinAt
  refine closure_minimal (fun x hx => ?_) ((Tests.compact p).image_of_continuousOn hc).isClosed
  by_cases hy : x ∈ U
  · exact ⟨A.turn x,subset_tsupport _ (fun e => hx ((A.reverse_of_mem _ hy).trans e)),A.turn_turn hy⟩
  exact False.elim (hx (A.reverse_out p hy))

lemma reverse_subset {p : space C} (hp : tsupport p.val ⊆ U) : tsupport (A.reverse p) ⊆ U := by
  apply (A.reverse_support hp).trans
  rintro _ ⟨x,hx,rfl⟩
  exact A.turn_mem (hp hx)

lemma reverse_compact {p : space C} (hp : tsupport p.val ⊆ U) : HasCompactSupport (A.reverse p) :=
  ((Tests.compact p).image_of_continuousOn
    (show ContinuousOn A.turn (tsupport p.val) from fun x hx =>
      (A.at_turn (hp hx)).continuousWithinAt)).of_isClosed_subset
      (isClosed_tsupport _) (A.reverse_support hp)

lemma reverse_cont {p : space C} (hp : tsupport p.val ⊆ U) : Continuous (A.reverse p) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact ((Tests.continuous p).continuousAt.comp (A.at_turn hx)).congr
      ((A.open_.eventually_mem hx).mono fun _ hy => (A.reverse_of_mem p hy).symm)
  have h := (isClosed_tsupport (A.reverse p)).isOpen_compl.eventually_mem
    (show x ∉ tsupport (A.reverse p) from fun e => hx (A.reverse_subset hp e))
  exact (continuousAt_const (y:=(0:ℂ))).congr
    (h.mono fun _ hy => (image_eq_zero_of_nmem_tsupport hy).symm)

end Cell


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJIntegral
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory
variable {C : Chart G E} {I : Type z} (D : I → Motion C) {f g : G → G → ℂ}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {w z : G → ℂ} (K : Set G) [CompactSpace K] (s : Finset (List I))

namespace Kernel

lemma sample_integrable (h : Kernel C f) (hw : Continuous w) (hc : HasCompactSupport w) :
    Integrable (fun y => w y • h.sample D K s y) μ :=
  (hw.smul (h.cont_sample D K s)).integrable_of_hasCompactSupport
    (hc.smul_right (f':=h.sample D K s))

lemma sample_integral (h : Kernel C f) (hw : Continuous w) (hc : HasCompactSupport w)
    (j : s) (x : K) :
    (∫ y, w y • h.sample D K s y ∂μ) j x = iter D j.val (avg μ w f) x.val := by
  let A : Fiber K s →L[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.proj j)
  have he := A.integral_comp_comm (h.sample_integrable D μ K s hw hc)
  simp only [map_smul] at he
  rw [h.iter_avg D μ hw hc]
  exact he.symm

variable {K}

theorem sample_exchange {U : Set G} (hU : IsOpen U) (hK : K ⊆ U)
    (hf : Kernel C f) (hw : Continuous w) (hc : HasCompactSupport w)
    (hg : Kernel C g) (hz : Continuous z) (hd : HasCompactSupport z)
    (he : EqOn (avg μ w f) (avg μ z g) U) :
    (∫ y, w y • hf.sample D K s y ∂μ) = (∫ y, z y • hg.sample D K s y ∂μ) := by
  funext j
  apply ContinuousMap.ext
  intro x
  rw [hf.sample_integral D μ K s hw hc,hg.sample_integral D μ K s hz hd]
  exact iter_eqOn D hU he _ (hK x.prop)

theorem exchange {U : Set G} (hU : IsOpen U) (hK : K ⊆ U)
    (hf : Kernel C f) (hw : Continuous w) (hc : HasCompactSupport w)
    (hg : Kernel C g) (hz : Continuous z) (hd : HasCompactSupport z)
    (he : EqOn (avg μ w f) (avg μ z g) U)
    (e : Fiber K s →L[ℂ] ℂ × ℂ) :
    (∫ y, w y • e (hf.sample D K s y) ∂μ) = (∫ y, z y • e (hg.sample D K s y) ∂μ) := by
  have h := congrArg e (sample_exchange D μ s hU hK hf hw hc hg hz hd he)
  simpa only [← e.integral_comp_comm (hf.sample_integrable D μ K s hw hc),
    ← e.integral_comp_comm (hg.sample_integrable D μ K s hz hd),map_smul] using h

end Kernel


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJTransforms
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory
variable {C : Chart G E} {U : Set G}

namespace Cell
variable (A : Cell C U) {x y s : G} {K H : Set G}

lemma pull_kernel (hH : IsCompact H) (hh : H ⊆ U) (p : space C) :
    ∃ f : G → G → ℂ, Kernel C f ∧ ∀ y ∈ H, ∀ x, f y x = (A.pull y p).val x := by
  obtain ⟨N,B,hn,hb,he⟩ := A.smooth _ hH hh
  obtain ⟨F,hF,hf⟩ := Tests.smooth p
  let D := fun z : E × E => C.product
    (C.product (C.inverse (N z.1),z.2),C.inverse (B z.1))
  have hD : ContDiff ℝ ∞ D := C.smooth_mul.comp
    ((C.smooth_mul.comp ((C.smooth_inv.comp (hn.comp contDiff_fst)).prodMk contDiff_snd)).prodMk
      (C.smooth_inv.comp (hb.comp contDiff_fst)))
  refine ⟨fun y x => F (D (C.view y,C.view x)),⟨_,hF.comp hD,fun _ _ => rfl⟩,fun y hy x => ?_⟩
  simp only [D,(he _ hy).1,(he _ hy).2,C.inv,C.mul,hf,pull_apply,undo]

lemma move_kernel [LocallyCompactSpace G] (hK : IsCompact K) (hk : K ⊆ U) (q : space C) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ∃ f : G → G → ℂ, Kernel C f ∧
      ∀ x ∈ W, ∀ s, f s x = q.val (A.move x s) := by
  obtain ⟨W,hW,hw,hu,N,B,hn,hb,he⟩ := A.lift hK hk
  obtain ⟨F,hF,hf⟩ := Tests.smooth q
  let D := fun z : E × E => C.product (C.product (N z.2,z.1),B z.2)
  have hD : ContDiff ℝ ∞ D := C.smooth_mul.comp
    ((C.smooth_mul.comp ((hn.comp contDiff_snd).prodMk contDiff_fst)).prodMk (hb.comp contDiff_snd))
  refine ⟨W,hW,hw,hu,fun y x => F (D (C.view y,C.view x)),
    ⟨_,hF.comp hD,fun _ _ => rfl⟩,fun x hx y => ?_⟩
  simp only [D,(he _ hx).1,(he _ hx).2,C.mul,hf,move]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

lemma move_integral (x : G) (f : G → ℂ) :
    (∫ y, f (A.move x y) ∂μ) = ∫ y, f y ∂μ := by
  simp only [move,mul_assoc]
  exact (integral_mul_right_eq_self (fun y => f (A.N x * y)) (A.B x)).trans
    (integral_mul_left_eq_self f (A.N x))

lemma change_variables {p q : space C} (hq : tsupport q.val ⊆ H) (hh : H ⊆ U)
    {W : Set G} (hw : W ⊆ U) {f g : G → G → ℂ}
    (hf : ∀ y ∈ H, ∀ x, f y x = (A.pull y p).val x)
    (hg : ∀ x ∈ W, ∀ s, g s x = q.val (A.move x s)) :
    EqOn (avg μ q.val f) (avg μ (A.reverse p) g) W := by
  intro x hx
  rw [avg,avg,← A.move_integral μ x (fun y => q.val y * f y x)]
  refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
  dsimp only
  rw [hg _ hx]
  by_cases hy : A.move x s ∈ H
  · have hs := (A.stable x (hw hx) s).mp (hh hy)
    rw [hf _ hy,pull_apply,A.changed (hw hx) hs,A.reverse_of_mem p hs,mul_comm]
  have hz : q.val (A.move x s) = 0 :=
    image_eq_zero_of_nmem_tsupport (fun e => hy (hq e))
  rw [hz,zero_mul,mul_zero]

end Cell


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJBump
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory
variable {C : Chart G E} {U : Set G}

def Bump (w : G → ℂ) (x : G) : Prop := w x = 1 ∧ ∀ y, ∃ r : ℝ, 0 ≤ r ∧ w y = r

theorem exists_bump [FiniteDimensional ℝ E] (C : Chart G E) {x : G} (hU : U ∈ 𝓝 x) :
    ∃ p : space C, Bump p.val x ∧ tsupport p.val ⊆ U := by
  letI := FiniteDimensional.proper ℝ E
  rw [C.closed.isEmbedding.isInducing.nhds_eq_comap] at hU
  obtain ⟨W,hW,hw⟩ := Filter.mem_comap.mp hU
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  let f : ContDiffBump (C.view x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let p := fun y => (f (C.view y):ℂ)
  let K := C.view ⁻¹' Metric.closedBall (C.view x) r
  have hK : IsCompact K := C.closed.isCompact_preimage (isCompact_closedBall _ _)
  have hp : tsupport p ⊆ K := by
    refine closure_minimal (fun y hy => ?_) hK.isClosed
    rw [mem_preimage,Metric.mem_closedBall]
    exact le_of_not_gt fun h => hy (by dsimp only [p]; rw [f.zero_of_le_dist h.le,Complex.ofReal_zero])
  have hs : Smooth C p := ⟨_,Complex.ofRealCLM.contDiff.comp f.contDiff,fun _ => rfl⟩
  refine ⟨⟨p,hs,hK.of_isClosed_subset (isClosed_tsupport _) hp⟩,⟨?_,?_⟩,hp.trans ?_⟩
  · exact (congrArg Complex.ofReal (f.one_of_mem_closedBall (Metric.mem_closedBall_self
      f.rIn_pos.le))).trans Complex.ofReal_one
  · exact fun y => ⟨f (C.view y),f.nonneg,rfl⟩
  exact (preimage_mono hr').trans hw

namespace Cell
variable (A : Cell C U) {x y : G} {p : space C}

lemma pull_bump (h : Bump p.val y) (a : G) : Bump (A.pull a p).val (A.move a y) := by
  constructor
  · rw [pull_apply,undo_move,h.1]
  exact fun x => h.2 _

lemma reverse_bump (hx : x ∈ U) (h : Bump p.val (A.turn x)) : Bump (A.reverse p) x := by
  constructor
  · rw [A.reverse_of_mem _ hx,h.1]
  intro y
  by_cases hy : y ∈ U
  · rw [A.reverse_of_mem _ hy]
    exact h.2 _
  exact ⟨0,le_rfl,(A.reverse_out _ hy).trans Complex.ofReal_zero.symm⟩

end Cell

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {x : G} {w f : G → ℂ}

theorem bump_positive (hw : Bump w x) (hc : Continuous w) (hk : HasCompactSupport w)
    (hf : Continuous f) (hp : ∀ y, w y ≠ 0 → 0 < (f y).re) :
    0 < (∫ y, w y * f y ∂μ).re := by
  have h := hc.mul hf
  have hi := h.integrable_of_hasCompactSupport (μ:=μ) hk.mul_right
  have he := Complex.reCLM.integral_comp_comm hi
  change 0 < Complex.reCLM _
  rw [← he]
  refine integral_pos_of_integrable_nonneg_nonzero (x:=x) (Complex.continuous_re.comp h)
    (Complex.reCLM.integrable_comp hi) ?_ ?_
  · intro y
    change 0 ≤ (w y * f y).re
    by_cases hy : w y = 0
    · rw [hy,zero_mul,Complex.zero_re]
    obtain ⟨a,ha,he⟩ := hw.2 y
    rw [he,Complex.re_ofReal_mul]
    exact mul_nonneg ha (hp _ hy).le
  change (w x * f x).re ≠ 0
  rw [hw.1,one_mul]
  exact (hp _ (hw.1.trans_ne one_ne_zero)).ne'


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJExtend
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {I : Type z} {D : I → Motion C}

def supported (C : Chart G E) (K : Set G) : Submodule ℂ (space C) where
  carrier := {p | tsupport p.val ⊆ K}
  zero_mem' := by
    change tsupport (0:G → ℂ) ⊆ K
    rw [tsupport_eq_empty_iff.mpr rfl]
    exact empty_subset _
  add_mem' := by
    intro p q hp hq
    have hs : tsupport (p+q).val ⊆ tsupport p.val ∪ tsupport q.val :=
      closure_minimal (fun x hx => by
        by_contra hn
        have h := not_or.mp hn
        change p.val x + q.val x ≠ 0 at hx
        exact hx (by rw [image_eq_zero_of_nmem_tsupport h.1,
          image_eq_zero_of_nmem_tsupport h.2,add_zero]))
        ((isClosed_tsupport _).union (isClosed_tsupport _))
    exact hs.trans (union_subset hp hq)
  smul_mem' := by
    intro c p hp
    have hs : tsupport (c • p).val ⊆ tsupport p.val := tsupport_mul_subset_right
    exact hs.trans hp

lemma extend {V : Type*} [AddCommGroup V] [Module ℂ V]
    (J : V →ₗ[ℂ] Y) (F : V →ₗ[ℂ] ℂ) {A : ℝ} (h : ∀ p, ‖F p‖ ≤ A * ‖J p‖) :
    ∃ e : Y →L[ℂ] ℂ, ∀ p, e (J p) = F p := by
  obtain ⟨s,hs⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  have hJ : ∀ y : LinearMap.range J, J (s y) = y.val := fun y =>
    congrArg (fun z : LinearMap.range J => z.val) (DFunLike.congr_fun hs y)
  let f : LinearMap.range J →L[ℂ] ℂ :=
    (F.comp s).mkContinuous A (fun y => (h (s y)).trans_eq (by rw [hJ];rfl))
  obtain ⟨e,he,-⟩ := exists_extension_norm_eq _ f
  refine ⟨e,fun p => ?_⟩
  let u := J.rangeRestrict p
  have h₀ := h (s u - p)
  rw [map_sub,map_sub,hJ,show u.val = J p from rfl,sub_self,norm_zero,mul_zero] at h₀
  exact (he u).trans (sub_eq_zero.mp (norm_le_zero_iff.mp h₀))

theorem extend_pair {V : Type*} [AddCommGroup V] [Module ℂ V] (J : V →ₗ[ℂ] Y)
    (f : V →ₗ[ℂ] ℂ × ℂ) {A : ℝ} (he : ∀ p, ‖f p‖ ≤ A * ‖J p‖) :
    ∃ e : Y →L[ℂ] ℂ × ℂ, ∀ p, e (J p) = f p := by
  obtain ⟨e₁,h₁⟩ := extend J ((LinearMap.fst ℂ ℂ ℂ).comp f) (A:=A)
    (fun p => (le_max_left _ _).trans (show max ‖(f p).1‖ ‖(f p).2‖ ≤ A * ‖J p‖ from he p))
  obtain ⟨e₂,h₂⟩ := extend J ((LinearMap.snd ℂ ℂ ℂ).comp f) (A:=A)
    (fun p => (le_max_right _ _).trans (show max ‖(f p).1‖ ‖(f p).2‖ ≤ A * ‖J p‖ from he p))
  exact ⟨e₁.prod e₂,fun p => Prod.ext (h₁ p) (h₂ p)⟩


theorem extend_submodule {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V)
    (J : V →ₗ[ℂ] Y) (f : V →ₗ[ℂ] ℂ × ℂ) {A : ℝ} (he : ∀ p ∈ S, ‖f p‖ ≤ A * ‖J p‖) :
    ∃ e : Y →L[ℂ] ℂ × ℂ, ∀ p ∈ S, e (J p) = f p := by
  have hh : ∀ p : S, ‖(f.comp S.subtype) p‖ ≤ A * ‖(J.comp S.subtype) p‖ :=
    fun p => he p.val p.prop
  exact (extend_pair (J.comp S.subtype) (f.comp S.subtype) hh).imp (fun _ h p hp => h ⟨p,hp⟩)

variable [Fintype I] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ]
    {F : space C →ₗ[ℂ] ℂ × ℂ}

theorem jet_extension (K : Set G) [CompactSpace K] (h : FiniteOrder (scale μ D) F) :
    ∃ s : Finset (List I), ∃ e : Fiber K s →L[ℂ] ℂ × ℂ,
      ∀ p : space C, tsupport p.val ⊆ K → e (jet D K s p) = F p := by
  obtain ⟨k,B,hB,hk⟩ := h
  obtain ⟨A,_,ha⟩ := size_control D μ K k
  refine ⟨words I k,extend_submodule (supported C K) (jet D K (words I k)) F (A:=B*A) (fun p hp => ?_)⟩
  rw [mul_assoc]
  exact (hk p).trans (mul_le_mul_of_nonneg_left
    (ha _ _ hp (jet_le D (K:=K) (words I k) p)) hB)

end Orbit
end BUFM.Jacquet.Whittaker.Tests
end
#print axioms BUFM.Jacquet.Whittaker.Tests.Orbit.jet_extension

end


-- RedIJDensity
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {U : Set G} {I : Type z}
    {F : space C →ₗ[ℂ] ℂ × ℂ} {K H J : Set G}

def EigenLine (A : Cell C U) (F : space C →ₗ[ℂ] ℂ × ℂ) : Prop :=
  ∀ h ∈ U, ∃ a : ℂ, ∀ p, F (A.pull h p) = a • F p

lemma projection {z : ℂ × ℂ} (hz : z ≠ 0) : ∃ f : ℂ × ℂ →L[ℂ] ℂ, f z ≠ 0 := by
  by_cases e : z.1 = 0
  · exact ⟨ContinuousLinearMap.snd ℂ ℂ ℂ,fun h => hz (Prod.ext e h)⟩
  exact ⟨ContinuousLinearMap.fst ℂ ℂ ℂ,e⟩

namespace Cell
variable {A : Cell C U} [CompactSpace J] {D : I → Motion C}
    {s : Finset (List I)} {e : Fiber J s →L[ℂ] ℂ × ℂ}

theorem character (h : EigenLine A F)
    (hJ : ∀ p : space C, tsupport p.val ⊆ J → e (jet D J s p) = F p)
    (hH : IsCompact H) (hh : H ⊆ U) (h₁ : (1:G) ∈ H)
    {p₀ : space C} (hp : tsupport p₀.val ⊆ K)
    (hs : A.sweep H K ⊆ J) (hn : F p₀ ≠ 0) :
    ∃ f : G → ℂ, Continuous f ∧ f 1 = 1 ∧ ∀ y ∈ H, ∀ p, F (A.pull y p) = f y • F p := by
  obtain ⟨a,ha⟩ := projection hn
  obtain ⟨u,hu,h₀⟩ := A.pull_kernel hH hh p₀
  let f := fun y => a (e (hu.sample D J s y)) / a (F p₀)
  have hf : Continuous f := (a.continuous.comp
    (e.continuous.comp (hu.cont_sample D J s))).div_const _
  have he : ∀ y ∈ H, f y = a (F (A.pull y p₀)) / a (F p₀) := by
    intro y hy
    unfold f
    rw [hu.sample_jet D J s y _ (h₀ y hy),hJ _ ((A.sweep_pull hy hp).trans hs)]
  refine ⟨f,hf,by rw [he _ h₁,A.pull_one,div_self ha],fun y hy p => ?_⟩
  obtain ⟨c,hc⟩ := h y (hh hy)
  rw [he y hy,hc,hc,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ ha]

end Cell

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

def Density (A : Cell C U) (μ : Measure G) (F : space C →ₗ[ℂ] ℂ × ℂ)
    (K : Set G) (c : ℂ) (Z : G → ℂ × ℂ) : Prop :=
  ∀ p : space C, tsupport p.val ⊆ K → c • F p = ∫ y, A.reverse p y • Z y ∂μ

namespace Cell
variable {A : Cell C U} [LocallyCompactSpace G] [FiniteDimensional ℝ E]

lemma density [Fintype I] {D : I → Motion C} (h : EigenLine A F) (ho : FiniteOrder (scale μ D) F)
    (hK : IsCompact K) (hk : K ⊆ U) {p₀ : space C} (hp : tsupport p₀.val ⊆ K)
    (hn : F p₀ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Z : G → ℂ × ℂ, Continuous Z ∧ Density A μ F K c Z := by
  obtain ⟨H,hH,h₁,hh⟩ := exists_compact_between isCompact_singleton A.open_ (singleton_subset_iff.mpr A.one)
  let J := A.sweep H K
  have hJ : IsCompact J := A.sweep_compact hh hH hK
  have hj : J ⊆ U := A.sweep_sub hh hk
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  obtain ⟨s,e,he⟩ := jet_extension J ho
  have hH₁ : H ∈ 𝓝 (1:G) := mem_interior_iff_mem_nhds.mp (h₁ (mem_singleton _))
  obtain ⟨f,hf,hf₁,hχ⟩ := character h he hH hh (mem_of_mem_nhds hH₁) hp (Subset.refl J) hn
  have hgood : {x | 0 < (f x).re} ∈ 𝓝 (1:G) :=
    ((Complex.continuous_re.comp hf).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show 0 < (f 1).re from by simp [hf₁])))
  obtain ⟨q,hq,hq'⟩ := exists_bump C (inter_mem hH₁ hgood)
  have hqH : tsupport q.val ⊆ H := fun _ hx => (hq' hx).1
  let c := ∫ x, q.val x * f x ∂μ
  have hc : c ≠ 0 := by
    have h' : 0 < c.re := bump_positive μ hq (Tests.continuous q) (Tests.compact q) hf
      (fun x hx => (hq' (subset_tsupport _ hx)).2)
    intro h
    simp only [h,Complex.zero_re,lt_self_iff_false] at h'
  obtain ⟨W,hW,hw,hu,g,hg,hg'⟩ := A.move_kernel hJ hj q
  let Z := fun y => e (hg.sample D J s y)
  refine ⟨c,hc,Z,e.continuous.comp (hg.cont_sample D J s),fun p hp' => ?_⟩
  obtain ⟨u,h₁,h₂⟩ := A.pull_kernel hH hh p
  have heq := A.change_variables μ hqH hh hu h₂ hg'
  refine Eq.trans ?_ (Kernel.exchange D μ s hW hw h₁ (Tests.continuous q) (Tests.compact q)
    hg (A.reverse_cont (hp'.trans hk)) (A.reverse_compact (hp'.trans hk)) heq e)
  unfold c
  rw [← integral_smul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  by_cases h₀ : y ∈ H
  · rw [h₁.sample_jet D J s _ _ (h₂ _ h₀),he _ (A.sweep_pull h₀ hp'),hχ y h₀,smul_smul]
  have hz : q.val y = 0 := image_eq_zero_of_nmem_tsupport (fun e => h₀ (hqH e))
  rw [hz,zero_smul,zero_mul,zero_smul]

end Cell


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end
#print axioms BUFM.Jacquet.Whittaker.Tests.Orbit.Cell.density

end


-- RedITCover
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open scoped ComplexConjugate
variable {C : Chart G E} {f g : G → ℂ} {U V : Set G}
    {L : space C →ₗ[ℂ] Y}

lemma Erases.sum {J : Type*} {s : Finset J} {a : J → G → ℂ}
    (ha : ∀ j ∈ s, Smooth C (a j)) (he : ∀ j ∈ s, Erases L U (a j)) :
    Erases L U (fun x => ∑ j ∈ s, a j x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (Null.zero _ _).kill
  | @insert j s hj ih =>
    have hs := fun i (hi : i ∈ s) => ha i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    exact Erases.add (ha _ (Finset.mem_insert_self _ _)) (Smooth.sum hs)
      (he _ (Finset.mem_insert_self _ _)) (ih hs (fun _ h => he _ (Finset.mem_insert_of_mem h)))

lemma Erases.norm_sq (h : Erases L U f) (hf : Smooth C f) :
    Erases L U (fun g => (‖f g‖^2:ℂ)) := by
  simpa only [← Complex.ofReal_pow,Pi.mul_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] using
    h.mul hf hf.conjugate

lemma Erases.cover {J : Type*} {s : Finset J} {a : J → G → ℂ}
    (ha : ∀ j ∈ s, Smooth C (a j)) (he : ∀ j ∈ s, Erases L U (a j))
    (hn : ∀ x ∈ U, ∃ j ∈ s, a j x ≠ 0) : Vanishes L U := by
  have h := Erases.sum (fun j hj => (ha j hj).norm_sq)
    (fun j hj => (he j hj).norm_sq (ha j hj))
  apply h.vanishes (Smooth.sum (fun j hj => (ha j hj).norm_sq))
  intro x hx
  obtain ⟨j,hj,ha⟩ := hn x hx
  simp only [← Complex.ofReal_pow,← Complex.ofReal_sum,Complex.ofReal_ne_zero]
  exact (Finset.sum_pos' (fun i _ => sq_nonneg ‖a i x‖) ⟨j,hj,pow_pos (norm_pos_iff.mpr ha) _⟩).ne'

lemma Erases.cancel (h : Erases L U (f*g)) (hf : Smooth C f) (hg : Smooth C g)
    (h₀ : ∀ x ∈ U, g x ≠ 0) : Erases L U f := by
  intro _ p hp
  obtain ⟨q,hq,he⟩ := divide hg p (fun x hx => h₀ x (hp hx))
  have hh : multiply hf p = multiply (hf.mul hg) q := by
    rw [← he];exact Subtype.ext (mul_assoc ..).symm
  rw [hh]
  exact h _ _ (hq.trans hp)


end BUFM.Jacquet.Whittaker.Tests
end

end
