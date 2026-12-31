import CoreBatch00575
import Mathlib.Analysis.Calculus.ParametricIntegral
import CoreBatch00587
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import CoreBatch10009


-- RedIPeriod
section



/-! # Regularity of bounded Whittaker integrals on the compact unipotent quotient -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.FormTests.PeriodData
open MeasureTheory Filter Topology
universe u
set_option maxHeartbeats 1300000
variable {A G : Type u} [Group A] [Group G]
    [TopologicalSpace A] [TopologicalSpace G] [ContinuousMul A] [ContinuousMul G]
    {D : PeriodData A G} {V : Submodule C.{u} (Fn A G)}
    (h : D.Forms V) [CompactSpace D.Domain] {μ : Measure D.Domain} [IsFiniteMeasure μ]

omit [CompactSpace D.Domain] [ContinuousMul A] [ContinuousMul G] in
theorem Forms.bound_descend (hu : ∀ p, ‖D.χ p‖ = 1)
    (x : V) {B : ℝ} (hx : ∀ p, ‖eval x.val p‖ ≤ B) (g : A × G) (z : D.Domain) :
    ‖h.descend x g z‖ ≤ B := by
  induction z using Quot.inductionOn with
  | _ y =>
    change ‖(D.χ y.val)⁻¹ * eval x.val (y.val*g)‖ ≤ B
    rw [norm_mul,norm_inv,hu,inv_one,one_mul]
    exact hx _

theorem Forms.bound_integral (μ : Measure D.Domain) [IsFiniteMeasure μ]
    (hu : ∀ p, ‖D.χ p‖ = 1) (x : V) {B : ℝ} (hx : ∀ p, ‖eval x.val p‖ ≤ B) (g : A × G) :
    ‖(h.integral μ g x).down‖ ≤ B * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const (f:=h.descend x g)
    (Eventually.of_forall (h.bound_descend hu x hx g))

theorem Forms.continuous_integral [FirstCountableTopology A]
    (μ : Measure D.Domain) [IsFiniteMeasure μ] (hu : ∀ p, ‖D.χ p‖ = 1)
    (x : V) {B : ℝ} (hx : ∀ p, ‖eval x.val p‖ ≤ B) :
    Continuous (fun a : A ↦ (h.integral μ (a,1) x).down) := by
  apply continuous_of_dominated (μ:=μ) (F:=fun a ↦ h.descend x (a,1))
    (fun a ↦ (h.integrable x _).aestronglyMeasurable)
    (fun a ↦ Eventually.of_forall (h.bound_descend hu x hx _)) (integrable_const B)
  apply Eventually.of_forall
  intro z
  induction z using Quot.inductionOn with
  | _ y =>
    exact continuous_const.mul ((h.continuous x).comp
      (continuous_const.mul (continuous_id.prodMk continuous_const)))

theorem Forms.left_equivariant (hi : D.Invariant μ) (x : V)
    (b : A × G) (hb : b ∈ D.U) (g : A × G) :
    (h.integral μ (b*g) x).down = D.χ b * (h.integral μ g x).down := by
  have he : h.descend x (b*g) = fun z ↦ D.χ b * h.descend x g (D.shift b hb z) := by
    funext z
    induction z using Quot.inductionOn with
    | _ y =>
      change D.weight x (b*g) y = D.χ b * D.weight x g ⟨_,D.mul y.property hb⟩
      unfold weight
      rw [D.add y.property hb,mul_inv_rev,← mul_assoc (D.χ b),← mul_assoc (D.χ b),
        mul_inv_cancel₀ (D.nonzero _),one_mul,mul_assoc y.val]
  have eq := integral_map (μ := μ) (D.shift_continuous b hb).measurable.aemeasurable
    (h.continuous_descend x g).aestronglyMeasurable
  rw [hi.right b hb] at eq
  change ∫ z, h.descend x (b*g) z ∂μ = D.χ b * ∫ z, h.descend x g z ∂μ
  rw [he,integral_const_mul,eq]

/-- Tests by one-parameter subgroups suffice for the infinitesimal action.
The derivative at any time is a translate of the same bounded vector. -/
theorem Forms.derive_integral (μ : Measure D.Domain) [IsFiniteMeasure μ]
    (hu : ∀ p, ‖D.χ p‖ = 1) (r : ℝ → A) (hr : r 0 = 1)
    (ha : ∀ s t, r (s+t) = r s * r t)
    (x y : V) (hd : ∀ d g, HasDerivAt (fun t ↦ (x.val (d*r t) g).down) (y.val d g).down 0)
    {B : ℝ} (hy : ∀ p, ‖eval y.val p‖ ≤ B) (d : A) :
    HasDerivAt (fun t ↦ (h.integral μ (d*r t,1) x).down) (h.integral μ (d,1) y).down 0 := by
  let F (t : ℝ) := h.descend x (d*r t,1)
  let P (t : ℝ) := h.descend y (d*r t,1)
  have hd' (p : A) (g : G) (t : ℝ) :
      HasDerivAt (fun s ↦ (x.val (p*r s) g).down) (y.val (p*r t) g).down t := by
    have hc := (hd (p*r t) g).scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simpa only [Function.comp_def,mul_assoc,← ha,add_sub_cancel,one_smul] using hc
  have he (z : D.Domain) (t : ℝ) : HasDerivAt (fun s ↦ F s z) (P t z) t := by
    induction z using Quot.inductionOn with
    | _ a =>
      change HasDerivAt (fun s ↦ (D.χ a.val)⁻¹ * eval x.val (a.val*(d*r s,1)))
        ((D.χ a.val)⁻¹ * eval y.val (a.val*(d*r t,1))) t
      simp only [eval,Prod.fst_mul,Prod.snd_mul,mul_one,← mul_assoc]
      exact (hd' _ _ t).const_mul _
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F) (F':=P) (x₀:=0) (ε:=1) (by norm_num)
    (Eventually.of_forall fun _ ↦ (h.integrable x _).aestronglyMeasurable)
    (h.integrable x _) (h.integrable y _).aestronglyMeasurable
    (Eventually.of_forall fun z t _ ↦ h.bound_descend hu y hy _ z)
    (integrable_const B) (Eventually.of_forall fun z t _ ↦ he z t)).2
  have ep : P 0 = h.descend y (d,1) := by simp [P,hr]
  rw [ep] at ht
  exact ht

theorem Forms.right_scale (μ : Measure D.Domain) [IsFiniteMeasure μ]
    (x y : V) (a : A) (c : ℂ) (he : ∀ p, eval y.val p = c * eval x.val (p*(a,1)))
    (d : A) :
    (h.integral μ (d,1) y).down = c * (h.integral μ (d*a,1) x).down := by
  have h' : h.descend y (d,1) = fun z ↦ c * h.descend x (d*a,1) z := by
    funext z
    induction z using Quot.inductionOn with
    | _ b =>
      change (D.χ b.val)⁻¹ * eval y.val (b.val * (d,1)) =
        c * ((D.χ b.val)⁻¹ * eval x.val (b.val * (d*a,1)))
      rw [he,mul_assoc b.val,show (d,(1:G)) * (a,1) = (d*a,1) by simp,mul_left_comm]
  change ∫ z, h.descend y (d,1) z ∂μ = c * ∫ z, h.descend x (d*a,1) z ∂μ
  rw [h',integral_const_mul]

end BUFM.PositiveBG.FormTests.PeriodData
end


end


-- RedIAMixed
section


/-! # Commuting infinitesimal actions by a two-variable mean-value estimate -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology
set_option maxHeartbeats 3800000

variable {f a b x y : ℝ → ℝ → ℂ} {t ε : ℝ}

theorem one_bound {f g : ℝ → ℂ} (d : ∀ s, HasDerivAt f (g s) s)
    (ht : 0 ≤ t) (v : ℂ) (h : ∀ s ∈ Set.Icc 0 t, ‖g s - v‖ ≤ ε) :
    ‖f t - f 0 - (t:ℂ)*v‖ ≤ ε * t := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ f s - (s:ℂ) * v) (g s - v) s := by
    simpa using (d s).sub (((hasDerivAt_id' s).ofReal_comp).mul_const v)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hd s).hasDerivWithinAt) h (convex_Icc (0:ℝ) t)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simpa only [Complex.ofReal_zero,zero_mul,sub_zero,Real.norm_of_nonneg ht,sub_right_comm]
    using he

def box (f : ℝ → ℝ → ℂ) (t : ℝ) := f t t - f t 0 - (f 0 t - f 0 0)

theorem two_bound (d : ∀ s u, HasDerivAt (fun s ↦ f s u) (a s u) s)
    (d' : ∀ s u, HasDerivAt (a s) (x s u) u) (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc 0 t, ∀ u ∈ Set.Icc 0 t, ‖x s u - x 0 0‖ ≤ ε) :
    ‖box f t - (t:ℂ)*((t:ℂ)*x 0 0)‖ ≤ ε * t * t := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ f s t - f s 0) (a s t - a s 0) s :=
    (d s t).sub (d s 0)
  exact one_bound hd ht _ (fun s hs ↦ one_bound (d' s) ht _ (h s hs))

theorem mixed (dx : ∀ s u, HasDerivAt (fun s ↦ f s u) (a s u) s)
    (dx' : ∀ s u, HasDerivAt (a s) (x s u) u)
    (dy : ∀ u s, HasDerivAt (fun u ↦ f s u) (b u s) u)
    (dy' : ∀ u s, HasDerivAt (b u) (y u s) s)
    (cx : ContinuousAt (fun p : ℝ × ℝ ↦ x p.1 p.2) (0,0))
    (cy : ContinuousAt (fun p : ℝ × ℝ ↦ y p.1 p.2) (0,0)) :
    x 0 0 = y 0 0 := by
  by_contra h
  let δ := ‖x 0 0 - y 0 0‖
  have hp : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have he : 0 < δ/3 := by positivity
  obtain ⟨u,hu,hx⟩ := Metric.continuousAt_iff.mp cx _ he
  obtain ⟨v,hv,hy⟩ := Metric.continuousAt_iff.mp cy _ he
  let t := min u v / 2
  have ht : 0 < t := by unfold t;positivity
  have hs (s : ℝ) (hs : s ∈ Set.Icc 0 t) (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      dist (s,r) ((0,0):ℝ × ℝ) < min u v := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg hs.1,
      abs_of_nonneg hr.1]
    exact (max_le hs.2 hr.2).trans_lt (half_lt_self (lt_min hu hv))
  have hx' := two_bound dx dx' ht.le (ε:=δ/3) (fun s s' r r' ↦ by
    have := hx ((hs _ s' _ r').trans_le (min_le_left ..))
    rw [dist_eq_norm] at this
    exact this.le)
  have hy' := two_bound (f:=fun p q ↦ f q p) dy dy' ht.le (ε:=δ/3) (fun s s' r r' ↦ by
    have := hy ((hs _ s' _ r').trans_le (min_le_right ..))
    rw [dist_eq_norm] at this
    exact this.le)
  rw [show box (fun p q ↦ f q p) t = box f t from by unfold box;abel] at hy'
  have hc : ‖(t:ℂ)*((t:ℂ)*x 0 0) - (t:ℂ)*((t:ℂ)*y 0 0)‖ ≤ δ/3*t*t + δ/3*t*t :=
    (norm_sub_le_norm_sub_add_norm_sub _ (box f t) _).trans (add_le_add
      ((norm_sub_rev _ _).le.trans hx') hy')
  rw [← mul_sub,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le] at hc
  have hz : 0 < t*t*δ := by positivity
  change t*(t*δ) ≤ _ at hc
  linarith

end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedIATangent
section


/-! # Taking every derived direction from one-parameter subgroups and the center -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SmoothTest.AtPlaces
open Filter Topology Matrix
open scoped ContDiff Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 410000
variable {R σ ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : AtPlaces R σ)

theorem common_derivative {V : Submodule ℝ (GL ι R → ℂ)} (H : A.Tests V)
    (f : GL ι R → ℂ) (hf : f ∈ V) (g : GL ι R) :
    ∃ L : Entries ι σ →L[ℝ] ℂ, ∀ (p : ℝ → GL ι R) (v : Entries ι σ), p 0 = 1 →
    HasDerivAt (fun t ↦ A.read (p t)) v 0 →
    HasDerivAt (fun t ↦ f (g * p t)) (L v) 0 := by
  obtain ⟨q,s,hm,h₁,dh,hr⟩ := Coordinates.recover A.project_project A.project_read
    (Coordinates.Direction.lift (A.all H))
  obtain ⟨D,_,hD⟩ := hm.origin _ hf
  refine ⟨D g,fun p v hp hv ↦ ?_⟩
  have hd : HasDerivAt (fun t ↦ s (A.read (p t))) v 0 := by
    have he : HasFDerivAt s (ContinuousLinearMap.id ℝ (Entries ι σ)) (A.read (p 0)) := by
      rw [hp]
      exact dh
    exact he.comp_hasDerivAt 0 hv
  have he : HasFDerivAt (fun t ↦ f (g * q t)) (D g) (s (A.read (p 0))) := by
    rw [hp,show s (A.read 1) = 0 from h₁]
    exact hD _
  apply (he.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
  have ht : Tendsto (fun t ↦ A.read (p t)) (𝓝 0) (𝓝 (A.read 1)) := by
    simpa only [hp] using hv.continuousAt.tendsto
  filter_upwards [ht.eventually hr] with t ht'
  rw [Function.comp_apply,ht' (p t) rfl]

omit [IsTopologicalRing R] [Nonempty ι] in
theorem axis_velocity {p : ℝ → GL ι R} {v : Entries ι σ} (h : A.Axis p v) :
    HasDerivAt (fun t ↦ A.read (p t)) v 0 := by
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_pi''
  intro i
  apply hasFDerivAt_pi''
  intro j
  apply hasFDerivAt_pi''
  intro s
  exact (h.velocity i j s).hasFDerivAt

theorem all_by_axes (P : Entries ι σ → Prop)
    (hz : P 0) (ha : ∀ v w, P v → P w → P (v+w))
    (hs : ∀ p v, A.Axis p v → (∀ t, GeneralLinearGroup.det (p t) = 1) → P v)
    (hc : ∀ p v, A.Axis p v →
      (∀ t, ∃ u : Rˣ, p t = Units.map (Matrix.scalar ι).toMonoidHom u) → P v)
    (v : Entries ι σ) : P (A.project ι v) := by
  have hdiag (z : ι → R) : P (A.diagonalVelocity z) := by
    let d := Fintype.card ι
    have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let a := A.line ((d:ℝ)⁻¹) * ∑ i, z i
    let w (i : ι) := z i - a
    have hw : ∑ i, w i = 0 := by
      apply A.sep
      intro s
      simp only [w,a,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        map_sub,map_zero,map_nsmul,map_mul,line_eval,Complex.ofReal_inv,Complex.ofReal_natCast,
        nsmul_eq_mul,map_natCast]
      change _ - (d:ℂ) * ((d:ℂ)⁻¹ * _) = _
      rw [mul_inv_cancel_left₀ hd,sub_self]
    have he : A.diagonalVelocity z =
        A.diagonalVelocity w + A.diagonalVelocity (fun _ ↦ a) := by
      funext i j s
      simp only [Pi.add_apply,diagonalVelocity,w,map_sub]
      split <;> simp
    rw [he]
    apply ha
    · apply hs _ _ (A.diagonal_axis w)
      intro t
      apply Units.ext
      rw [GeneralLinearGroup.val_det_apply]
      change (Matrix.diagonal (fun i ↦ (A.axisUnit (w i) t).val)).det = 1
      rw [det_diagonal,A.axisUnit_sum w hw]
    exact hc _ _ (A.diagonal_axis _) (fun t ↦ ⟨A.axisUnit a t,Units.ext rfl⟩)
  have add_all (s : Finset ι) (f : ι → Entries ι σ) (h : ∀ i, P (f i)) :
      P (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s he ih => rw [Finset.sum_insert he];exact ha _ _ (h _) ih
  choose z htz using fun i j ↦ A.fill _ (A.project_compatible v i j)
  have he : A.project ι v =
      A.diagonalVelocity (fun i ↦ z i i) + ∑ i, ∑ j, A.off z i j := by
    funext r c s
    simp only [Pi.add_apply,diagonalVelocity,Finset.sum_apply,off_entry,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,htz]
    by_cases h : r = c <;> simp [h]
  rw [he]
  refine ha _ _ (hdiag _) (add_all _ _ fun i ↦ add_all _ _ fun j ↦ ?_)
  unfold off
  split
  · exact hz
  next h =>
    exact hs _ _ (A.elementary_axis i j h (z i j)) fun t ↦
      Units.ext (det_transvection_of_ne i j h (A.line t*z i j))

end BUFM.PositiveBG.SmoothTest.AtPlaces
end


end


-- RedIEMaximum
section





noncomputable section
open Set Filter Topology
namespace BUFM.Jacquet.Whittaker.Energy
universe u v w

/-- A maximum of a twice differentiable real function has nonpositive second derivative. -/
lemma curvature {f g : ℝ → ℝ} {d : ℝ}
    (h : ∀ t, HasDerivAt f (g t) t)
    (k : HasDerivAt g d 0) (maximal : ∀ t, f t ≤ f 0) : d ≤ 0 := by
  by_contra! hpos
  have hm : IsLocalMax f 0 := Eventually.of_forall maximal
  have g0 : g 0 = 0 := hm.hasDerivAt_eq_zero (h 0)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    filter_upwards [k.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos),
      eventually_mem_nhdsWithin] with t ht ht'
    change 0 < t⁻¹ • (g (0 + t) - g 0) at ht
    simpa only [smul_eq_mul, g0, zero_add, sub_zero,
      mul_pos_iff_of_pos_left (inv_pos.mpr (show 0 < t from ht'))] using ht
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  have hmono : StrictMonoOn f (Icc 0 u) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
      (fun x _ => (h x).continuousAt.continuousWithinAt)
      (fun x _ => (h x).hasDerivWithinAt) ?_
    rw [interior_Icc]
    exact fun _ hx => hs hx
  exact not_lt_of_ge (maximal u) (hmono (left_mem_Icc.mpr (le_of_lt hu))
    (right_mem_Icc.mpr (le_of_lt hu)) hu)

variable {I : Type v} [Fintype I]
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

def energy (A : ℝ) (x : E) (y : I → E) (L : E →L[ℝ] ℝ) : ℝ :=
  A * (L x)^2 + ∑ i, (L (y i))^2

lemma attained (A : ℝ) (x : E) (y : I → E) :
    ∃ L : E →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧
      ∀ F : E →L[ℝ] ℝ, ‖F‖ ≤ 1 → energy A x y F ≤ energy A x y L := by
  let D := Submodule.span ℝ (insert x (range y))
  haveI : FiniteDimensional ℝ D := FiniteDimensional.span_of_finite ℝ
    ((finite_range y).insert x)
  let X : D := ⟨x, Submodule.subset_span (mem_insert x _)⟩
  let Y : I → D := fun i => ⟨y i, Submodule.subset_span
    (mem_insert_of_mem _ (mem_range_self i))⟩
  letI := FiniteDimensional.proper_real (D →L[ℝ] ℝ)
  have hc : Continuous (energy A X Y) := by
    unfold energy
    fun_prop
  obtain ⟨f, hf, hmax⟩ := (isCompact_closedBall (0 : D →L[ℝ] ℝ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hc.continuousOn
  obtain ⟨L, hL, hLf⟩ := Real.exists_extension_norm_eq D f
  refine ⟨L, hLf.le.trans ((mem_closedBall_zero_iff (a := f)).mp hf), fun F hF => ?_⟩
  let g := F.comp D.subtypeL
  have hg : g ∈ Metric.closedBall (0 : D →L[ℝ] ℝ) 1 := by
    apply (mem_closedBall_zero_iff (a := g)).mpr
    exact g.opNorm_le_bound zero_le_one fun z =>
      (F.le_opNorm z.val).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg z.val))
  have he : energy A x y L = energy A X Y f := by
    unfold energy
    rw [← hL X]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t^2) (hL (Y i))
  rw [he]
  exact hmax hg

end BUFM.Jacquet.Whittaker.Energy


end
end


-- RedIECurvature
section


noncomputable section
open Set Filter Topology
namespace BUFM.Jacquet.Whittaker.Energy
universe u v w
variable {V : Type u} {I : Type v} [Fintype I]
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The restrictions of the curves of dual translates to the generating directions. -/
def Variation (D : I → V → V) (τ : V → E) : Prop :=
  ∀ (L : E →L[ℝ] ℝ), ‖L‖ ≤ 1 → ∀ j : I,
  ∃ F : ℝ → E →L[ℝ] ℝ, F 0 = L ∧ (∀ t, ‖F t‖ ≤ 1) ∧
    ∀ x t, HasDerivAt (fun s => F s (τ x)) (F t (τ (D j x))) t

lemma directional {D : I → V → V} {τ : V → E}
    (hD : Variation D τ) (A : ℝ) (x : V)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hm : ∀ F : E →L[ℝ] ℝ, ‖F‖ ≤ 1 →
      energy A (τ x) (fun i => τ (D i x)) F ≤ energy A (τ x) (fun i => τ (D i x)) L)
    (j : I) :
    A * ((L (τ (D j x)))^2 + L (τ x) * L (τ (D j (D j x)))) +
      ∑ i, L (τ (D i x)) * L (τ (D j (D j (D i x)))) ≤ 0 := by
  obtain ⟨F, hF0, hF, h⟩ := hD L hL j
  let f := fun (y : V) (t : ℝ) => F t (τ y)
  let g := fun (y : V) (t : ℝ) => 2 * f y t * f (D j y) t
  let d := fun (y : V) => 2 * ((L (τ (D j y)))^2 + L (τ y) * L (τ (D j (D j y))))
  have hsq (y : V) (t : ℝ) : HasDerivAt (fun s => f y s ^ 2) (g y t) t := by
    simpa [g, f] using (h y t).pow 2
  have hp (y : V) : HasDerivAt (g y) (d y) 0 := by
    convert ((h y 0).const_mul 2).mul (h (D j y) 0) using 1
    dsimp [d]
    rw [hF0]
    ring
  have le : A * d x + ∑ i, d (D i x) ≤ 0 := by
    refine curvature (f := fun t => energy A (τ x) (fun i => τ (D i x)) (F t))
      (g := fun t => A * g x t + ∑ i, g (D i x) t) ?_ ?_ ?_
    · intro t
      exact ((hsq x t).const_mul A).add (HasDerivAt.sum
        (A := fun i s => f (D i x) s ^ 2) (u := Finset.univ)
        (fun i _ => hsq (D i x) t))
    · exact ((hp x).const_mul A).add (HasDerivAt.sum
        (A := fun i => g (D i x)) (u := Finset.univ) (fun i _ => hp (D i x)))
    · intro t
      dsimp only
      rw [hF0]
      exact hm _ (hF t)
  dsimp [d] at le
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at le
  have hsq' : 0 ≤ ∑ i, L (τ (D j (D i x))) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [le, hsq']

def lap (D : I → V → V) (τ : V → E) (x : V) : E := ∑ j, τ (D j (D j x))

lemma atMaximum {D : I → V → V} {τ : V → E}
    (hD : Variation D τ) (A : ℝ) (x : V)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hm : ∀ F : E →L[ℝ] ℝ, ‖F‖ ≤ 1 →
      energy A (τ x) (fun i => τ (D i x)) F ≤ energy A (τ x) (fun i => τ (D i x)) L) :
    A * ((∑ j, (L (τ (D j x)))^2) + L (τ x) * L (lap D τ x)) +
      ∑ i, L (τ (D i x)) * L (lap D τ (D i x)) ≤ 0 := by
  have s := Finset.sum_nonpos (s := Finset.univ) fun j _ => directional hD A x L hL hm j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at s
  simpa only [lap, map_sum, ← Finset.mul_sum] using s

end BUFM.Jacquet.Whittaker.Energy


end
end


-- RedIEBernstein
section


noncomputable section
open Set Filter Topology
namespace BUFM.Jacquet.Whittaker.Energy
universe u v w
variable {V : Type u} {I : Type v} [Fintype I]
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma observe {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) (x : E) : |L x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hL
    (norm_nonneg x)).trans_eq (one_mul _))

lemma potential {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1)
    {x y : E} {K B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ K * B) :
    -(K * B^2) ≤ L x * L y := by
  have d := mul_le_mul ((observe hL x).trans hx) ((observe hL y).trans hy)
    (abs_nonneg _) ((norm_nonneg x).trans hx)
  rw [← abs_mul, show B * (K * B) = K * B^2 by ring] at d
  exact (abs_le.mp d).1

def weight (m : ℕ) (K : ℝ) : ℝ := 2 * (m + 1 : ℝ) * K

lemma economize {M B K U T : ℝ} {m : ℕ} (hK : 0 < K)
    (hm : M^2 ≤ weight m K * B^2 + U)
    (hp : -(K * B^2) ≤ T)
    (hs : weight m K * (U + T) + m * (-(K * M^2)) ≤ 0) :
    M^2 ≤ 4 * weight m K * B^2 := by
  have hA : 0 < weight m K := by unfold weight; positivity
  have hK' : K ≤ weight m K := by
    unfold weight
    nlinarith only [hK, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hK.le]
  have h0 : weight m K * (U - weight m K * B^2) + m * (-(K * M^2)) ≤ 0 :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (show U - weight m K * B^2 ≤ U + T by linarith only [hp, mul_le_mul_of_nonneg_right hK' (sq_nonneg B)]) hA.le) _) hs
  have h1 : -(weight m K * M^2) ≤ 2 * (m * (-(K * M^2))) := by
    unfold weight
    linarith only [mul_nonneg hK.le (sq_nonneg M)]
  apply le_of_mul_le_mul_left _ hA
  linarith only [h0, h1, mul_le_mul_of_nonneg_left hm hA.le]

/-- A finite-dimensional maximum principle for a bounded representation on a Banach space. -/
lemma firstEstimate {D : I → V → V} {τ : V → E}
    (hD : Variation D τ) {x : V} {B M K : ℝ} (hK : 0 < K)
    (hx : ‖τ x‖ ≤ B) (hy : ‖lap D τ x‖ ≤ K * B)
    (hGrad : ∀ i, ‖τ (D i x)‖ ≤ M)
    (hLap : ∀ i, ‖lap D τ (D i x)‖ ≤ K * M)
    (j : I) (hj : M = ‖τ (D j x)‖) :
    M^2 ≤ 4 * weight (Fintype.card I) K * B^2 := by
  let A := weight (Fintype.card I) K
  have hA : 0 < A := by dsimp [A, weight]; positivity
  by_cases hz : τ (D j x) = 0
  · rw [hj, hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) hA.le) (sq_nonneg _)
  obtain ⟨L, hL, hm⟩ := attained A (τ x) (fun i => τ (D i x))
  have hlarge : M^2 ≤ energy A (τ x) (fun i => τ (D i x)) L := by
    obtain ⟨F, hF, hFj⟩ := exists_dual_vector ℝ _ hz
    refine le_trans ?_ (hm F hF.le)
    have hj' : F (τ (D j x)) = ‖τ (D j x)‖ := hFj
    rw [hj, ← hj']
    exact le_add_of_nonneg_of_le (mul_nonneg hA.le (sq_nonneg _))
      (Finset.single_le_sum (f := fun i => F (τ (D i x)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  apply economize (m := Fintype.card I)
    (U := ∑ i, L (τ (D i x)) ^ 2) hK _ (potential hL hx hy)
  · have ht : (Fintype.card I : ℝ) * (-(K * M^2)) ≤
        ∑ i, L (τ (D i x)) * L (lap D τ (D i x)) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ)
          (fun i _ => potential hL (hGrad i) (hLap i))
    exact (add_le_add_left ht _).trans (atMaximum hD A x L hL hm)
  · refine hlarge.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hA.le) _)
    exact sq_le_sq' (abs_le.mp ((observe hL _).trans hx)).1
      (abs_le.mp ((observe hL _).trans hx)).2

end BUFM.Jacquet.Whittaker.Energy


end
end


-- RedIEGrowth
section


noncomputable section
open Set Filter Topology
namespace BUFM.Jacquet.Whittaker.Energy
universe u v w
variable {V : Type u} {I : Type v} [Fintype I]
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical

/-- All words of a fixed length applied to a finite set of initial vectors. -/
def words (D : I → V → V) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | n + 1 => Finset.univ.biUnion fun i => (words D S n).image (D i)

lemma mem_succ {D : I → V → V} {S : Finset V} {n : ℕ} {y : V} :
    y ∈ words D S (n+1) ↔ ∃ i x, x ∈ words D S n ∧ D i x = y := by
  simp [words]

def Bound (D : I → V → V) (S : Finset V) (τ : V → E) (n : ℕ) (M : ℝ) : Prop :=
  ∀ x ∈ words D S n, ‖τ x‖ ≤ M

def Control (D : I → V → V) (S : Finset V) (τ : V → E) (C : ℝ) : Prop :=
  ∀ n M, 0 ≤ M → Bound D S τ n M →
    ∀ x ∈ words D S n, ‖lap D τ x‖ ≤ C * (n + 1 : ℝ)^2 * M

def rate (m : ℕ) (C : ℝ) := Real.sqrt (4 * weight m (4 * C))

lemma rate_pos (m : ℕ) {C : ℝ} (h : 0 < C) : 0 < rate m C := by
  unfold rate weight
  positivity

lemma next {D : I → V → V} {τ : V → E} {S : Finset V}
    (hD : Variation D τ) {C : ℝ} (hC : 0 < C) (hc : Control D S τ C)
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hb : Bound D S τ n B) :
    Bound D S τ (n+1) (rate (Fintype.card I) C * (n + 1 : ℝ) * B) := by
  intro y hy
  obtain ⟨z, hz, hmax⟩ := (words D S (n+1)).exists_max_image (fun z => ‖τ z‖) ⟨y, hy⟩
  refine (hmax y hy).trans ?_
  let M := ‖τ z‖
  have hM := norm_nonneg (τ z)
  have hm : Bound D S τ (n+1) M := hmax
  obtain ⟨j,x,hx,rfl⟩ := mem_succ.mp hz
  let K := 4 * C * (n + 1 : ℝ)^2
  have hK : 0 < K := by unfold K; positivity
  have h0 : C * (n + 1 : ℝ)^2 ≤ K :=
    mul_le_mul_of_nonneg_right (by linarith only [hC]) (sq_nonneg _)
  have h1 : C * ((↑(n+1) + 1 : ℝ))^2 ≤ K := by
    rw [Nat.cast_add, Nat.cast_one, show K = C * (2 * (n+1 : ℝ))^2 by unfold K; ring]
    apply mul_le_mul_of_nonneg_left _ hC.le
    gcongr
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hj (i : I) : D i x ∈ words D S (n+1) := mem_succ.mpr ⟨i,x,hx,rfl⟩
  have h := firstEstimate hD hK (hb x hx)
    ((hc _ _ hB hb x hx).trans (mul_le_mul_of_nonneg_right h0 hB))
    (fun i => hm _ (hj i)) (fun i => (hc _ _ hM hm _ (hj i)).trans
      (mul_le_mul_of_nonneg_right h1 hM)) j rfl
  apply le_of_sq_le_sq _
    (mul_nonneg (mul_nonneg (rate_pos _ hC).le (by positivity)) hB)
  refine h.trans_eq ?_
  rw [mul_pow, mul_pow, rate, Real.sq_sqrt (by unfold weight; positivity)]
  unfold weight K
  ring

theorem factorialBound {D : I → V → V} {τ : V → E} {S : Finset V}
    (hD : Variation D τ) {C : ℝ} (hC : 0 < C) (hc : Control D S τ C) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧ ∀ n : ℕ, Bound D S τ n (B * R^n * n.factorial) := by
  let B := ∑ x ∈ S, ‖τ x‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR := rate_pos (Fintype.card I) hC
  refine ⟨_, B, hR, hB, ?_⟩
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    exact fun x hx => Finset.single_le_sum (f := fun y => ‖τ y‖)
      (fun _ _ => norm_nonneg _) (show x ∈ S from hx)
  | succ n ih =>
    convert next hD hC hc n (by positivity) ih using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

end BUFM.Jacquet.Whittaker.Energy


end
end


-- RedIEOrder
section


noncomputable section
open Set Filter Topology
namespace BUFM.Jacquet.Whittaker.Energy
universe u v w
open Module
variable {V : Type u} {I : Type v} [Fintype I]
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V]

def Respects (D : I → End ℝ V) (F : Submodule ℝ V) (T : End ℝ V) : Prop :=
  (∀ x ∈ F, T x ∈ F) ∧ ∀ i, T.comp (D i) - (D i).comp T ∈ Submodule.span ℝ (range D)

def orderTwo (D : I → End ℝ V) (F : Submodule ℝ V) : Submodule ℝ (End ℝ V) :=
  Submodule.span ℝ {A | ∃ P Q, Respects D F P ∧ Respects D F Q ∧ A = P.comp Q}

lemma Respects.linear {D : I → End ℝ V} {F : Submodule ℝ V} {T : End ℝ V}
    (h : Respects D F T) : T ∈ orderTwo D F := by
  have ho : Respects D F LinearMap.id := by
    exact ⟨fun x hx => hx, fun i => by simp⟩
  exact Submodule.subset_span ⟨T, LinearMap.id, h, ho, rfl⟩

lemma Respects.square {D : I → End ℝ V} {F : Submodule ℝ V} {T : End ℝ V}
    (h : Respects D F T) : T.comp T ∈ orderTwo D F :=
  Submodule.subset_span ⟨T, T, h, h, rfl⟩

/-- Every supporting operator has at most linear growth on each layer of the words. -/
theorem Respects.linearBound {D : I → End ℝ V} {S : Finset V} {T : End ℝ V}
    (h : Respects D (Submodule.span ℝ S) T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (τ : V →ₗ[ℝ] E) M, 0 ≤ M →
      Bound (fun i => D i) S τ n M →
      Bound (fun i => D i) S (τ.comp T) n (C * (n+1 : ℝ) * M) := by
  classical
  choose a _ ha using fun x : S => Submodule.mem_span_finset.mp
    (h.1 x (Submodule.subset_span x.property))
  choose b hb using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (h.2 i)
  obtain ⟨A, hA⟩ := (finite_range fun x : S => ∑ y ∈ S, |a x y|).bddAbove
  obtain ⟨B, hB⟩ := (finite_range fun i => ∑ j, |b i j|).bddAbove
  let C := max 1 (max A B)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n
  induction n with
  | zero =>
    intro τ M hM hτ x hx
    let u : S := ⟨x,hx⟩
    change ‖τ (T u)‖ ≤ _
    rw [← ha u, map_sum, Nat.cast_zero, zero_add, mul_one]
    calc
      _ ≤ ∑ y ∈ S, ‖τ (a u y • y)‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ S, |a u y| * M := by
        apply Finset.sum_le_sum
        intro y hy
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hτ y hy) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((hA (mem_range_self u)).trans
          ((le_max_left _ _).trans (le_max_right _ _))) hM
  | succ n ih =>
    intro τ M hM hτ y hy
    obtain ⟨i,x,hx,rfl⟩ := mem_succ.mp hy
    have hm (j : I) : Bound (fun i => D i) S (τ.comp (D j)) n M :=
      fun z hz => hτ _ (mem_succ.mpr ⟨j,z,hz,rfl⟩)
    have hleft : ‖τ (D i (T x))‖ ≤ C * (n + 1 : ℝ) * M :=
      ih (τ.comp (D i)) M hM (hm i) x hx
    have e : T (D i x) = D i (T x) + ∑ j, b i j • D j x := by
      have e' := DFunLike.congr_fun (hb i) x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.comp_apply] at e'
      rw [e', add_sub_cancel]
    change ‖τ (T (D i x))‖ ≤ _
    rw [e, map_add, map_sum, Nat.cast_add, Nat.cast_one,
      show C * ((n : ℝ) + 1 + 1) * M = C * (n + 1 : ℝ) * M + C * M by ring]
    refine (norm_add_le _ _).trans (add_le_add hleft ?_)
    calc
      _ ≤ ∑ j, ‖τ (b i j • D j x)‖ := norm_sum_le _ _
      _ ≤ ∑ j, |b i j| * M := by
        apply Finset.sum_le_sum
        intro j _
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hm j x hx) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((hB (mem_range_self i)).trans
          ((le_max_right _ _).trans (le_max_right _ _))) hM

end BUFM.Jacquet.Whittaker.Energy


end
end


-- RedIEControl
section


noncomputable section
open Set Filter Topology
namespace BUFM.Jacquet.Whittaker.Energy
universe u v w
open Module
variable {V : Type u} {I : Type v} [Fintype I]
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V]

theorem quadraticBound {D : I → End ℝ V} {S : Finset V} {T : End ℝ V}
    (h : T ∈ orderTwo D (Submodule.span ℝ S)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (τ : V →ₗ[ℝ] E) M, 0 ≤ M →
      Bound (fun i => D i) S τ n M →
      Bound (fun i => D i) S (τ.comp T) n (C * (n+1 : ℝ)^2 * M) := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨P,Q,hP,hQ,rfl⟩ := hx
    obtain ⟨A,hA,ha⟩ := hP.linearBound (E := E)
    obtain ⟨B,hB,hb⟩ := hQ.linearBound (E := E)
    refine ⟨A*B, mul_pos hA hB, ?_⟩
    intro n τ M hM hτ x hx
    convert hb n (τ.comp P) _ (by positivity) (ha n τ M hM hτ) x hx using 1
    ring
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro n τ M hM hτ x hx
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, norm_zero]
    positivity
  | add P Q _ _ ip iq =>
    obtain ⟨A,hA,ha⟩ := ip
    obtain ⟨B,hB,hb⟩ := iq
    refine ⟨A+B, add_pos hA hB, ?_⟩
    intro n τ M hM hτ x hx
    rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha n τ M hM hτ x hx) (hb n τ M hM hτ x hx))
  | smul a T _ ih =>
    obtain ⟨A,hA,ha⟩ := ih
    refine ⟨(|a|+1)*A, by positivity, ?_⟩
    intro n τ M hM hτ x hx
    rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, norm_smul, Real.norm_eq_abs,
       show (|a|+1)*A*(n + 1 : ℝ)^2*M = (|a|+1)*(A*(n+1 : ℝ)^2*M) by ring]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (ha n τ M hM hτ x hx) (norm_nonneg _) (by positivity)

def Laplacian (D : I → End ℝ V) : End ℝ V := ∑ i, (D i).comp (D i)

/-- A sufficient algebraic condition for factorial bounds on the pure powers. -/
def Seed (D : I → End ℝ V) (x : V) : Prop :=
  ∃ F : Submodule ℝ V, F.FG ∧ x ∈ F ∧ Laplacian D ∈ orderTwo D F

theorem powers {D : I → End ℝ V} {τ : V →ₗ[ℝ] E}
    (hD : Variation (fun i => D i) τ) (x : V) (h : Seed D x) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧
      ∀ i : I, ∀ n : ℕ, ‖τ ((D i ^ n) x)‖ ≤ B * R^n * n.factorial := by
  classical
  obtain ⟨F,⟨S,rfl⟩,hx,ho⟩ := h
  let S' := insert x S
  have hspan : Submodule.span ℝ (↑S' : Set V) = Submodule.span ℝ (↑S : Set V) := by
    simpa only [S', Finset.coe_insert] using Submodule.span_insert_eq_span hx
  rw [← hspan] at ho
  obtain ⟨C,hC,hc⟩ := quadraticBound (E := E) ho
  have ht : Control (fun i => D i) S' τ C := by
    intro n M hM hb y hy
    simpa only [lap, Laplacian, LinearMap.comp_apply, LinearMap.sum_apply, map_sum] using
      hc n τ M hM hb y hy
  obtain ⟨R,B,hR,hB,hb⟩ := factorialBound hD hC ht
  refine ⟨R,B,hR,hB, ?_⟩
  intro i n
  refine hb n _ ?_
  induction n with
  | zero =>
    rw [pow_zero, End.one_apply]
    exact Finset.mem_insert_self x S
  | succ n ih =>
    rw [pow_succ', End.mul_apply]
    exact mem_succ.mpr ⟨i,_,ih,rfl⟩

end BUFM.Jacquet.Whittaker.Energy


end
end


-- RedIETaylor
section


noncomputable section
open Set Filter Topology
namespace BUFM.Jacquet.Whittaker.Energy
universe u v w

lemma onUnit {f f' g g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : f 0 = 0) (k0 : g 0 = 0) (h : ∀ t ∈ Icc (0 : ℝ) 1, f' t ≤ g' t) :
    f 1 ≤ g 1 := by
  have hm : MonotoneOn (fun t => g t - f t) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => ((hg x).sub (hf x)).continuousAt.continuousWithinAt)
      (fun x _ => ((hg x).sub (hf x)).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (h x (interior_subset hx)))
  have hz := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [k0, h0, sub_zero, sub_nonneg] using hz

lemma fromPowerDerivative {f f' : ℝ → ℝ} {a C : ℝ} {n : ℕ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (h0 : f a = 0) (h : ∀ t, |f' t| ≤ (n+1 : ℝ) * C * |t-a|^n) (b : ℝ) :
    |f b| ≤ C * |b-a|^(n+1) := by
  let d := b-a
  let H := fun t => f (a + t*d)
  let H' := fun t => f' (a + t*d)*d
  let G := fun t => (C * |d|^(n+1)) * t^(n+1)
  let G' := fun t => (C * |d|^(n+1)) * ((n+1 : ℝ)*t^n)
  have hH (t : ℝ) : HasDerivAt H (H' t) t := by
    simpa only [H, H', Function.comp_def, one_mul, id] using
      (hf (a+t*d)).comp t (((hasDerivAt_id t).mul_const d).const_add a)
  have hG (t : ℝ) : HasDerivAt G (G' t) t := by
    simpa [G,G'] using (((hasDerivAt_id t).pow (n+1)).const_mul (C * |d|^(n+1)))
  have hH0 : H 0 = 0 := by simp [H, h0]
  have hG0 : G 0 = 0 := by simp [G]
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |H' t| ≤ G' t := by
    rw [show H' t = _ from rfl, abs_mul]
    refine (mul_le_mul_of_nonneg_right (h _) (abs_nonneg d)).trans_eq ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1, mul_pow]
    dsimp [G']
    ring
  have he : |H 1| ≤ G 1 := by
    refine abs_le.mpr ⟨neg_le.mp ?_, onUnit hH hG hH0 hG0 (fun t ht => (le_abs_self _).trans
      (hh t ht))⟩
    exact onUnit (fun t => (hH t).neg) hG (by rw [hH0,neg_zero]) hG0
      (fun t ht => (neg_le_abs _).trans (hh t ht))
  simpa [H,G,d] using he

lemma remainder {f : ℕ → ℝ → ℝ} {a C : ℝ}
    (h : ∀ n t, HasDerivAt (f n) (f (n+1) t) t) (h0 : ∀ n, f n a = 0)
    (n : ℕ) (hn : ∀ t, |f n t| ≤ C * n.factorial) :
    ∀ b, |f 0 b| ≤ C * |b-a|^n := by
  induction n generalizing f C with
  | zero => simpa using hn
  | succ n ih =>
    apply fromPowerDerivative (h 0) (h0 0)
    apply ih (f := fun k => f (k+1)) (fun k => h (k+1)) (fun k => h0 (k+1))
    intro t
    refine (hn t).trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

theorem unique {f : ℕ → ℝ → ℝ} {R B : ℝ} (hR : 0 < R)
    (h : ∀ n t, HasDerivAt (f n) (f (n+1) t) t)
    (h0 : ∀ n, f n 0 = 0) (hb : ∀ n t, |f n t| ≤ B * R^n * n.factorial) :
    ∀ t, f 0 t = 0 := by
  let S := {a : ℝ | ∀ n, f n a = 0}
  have closed : IsClosed S := by
    change IsClosed {a | ∀ n, f n a = 0}
    rw [setOf_forall]
    exact isClosed_iInter fun n => isClosed_eq
      (continuous_iff_continuousAt.mpr fun t => (h n t).continuousAt) continuous_const
  have opened : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro a ha
    let D := {b : ℝ | R * |b-a| < 1}
    have hd : IsOpen D := isOpen_lt (by fun_prop) continuous_const
    have hD : a ∈ D := by simp [D]
    have he : ∀ n b, b ∈ D → f n b = 0 := by
      intro n
      induction n with
      | zero =>
        intro b hb'
        have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
          (mul_nonneg hR.le (abs_nonneg _)) (show R*|b-a| < 1 from hb')).const_mul B
        rw [mul_zero] at hlim
        apply abs_nonpos_iff.mp
        apply ge_of_tendsto hlim
        exact Eventually.of_forall fun k => by
          rw [mul_pow, ← mul_assoc]
          exact remainder h (show ∀ n, f n a = 0 from ha) k (hb k) b
      | succ n ih =>
        intro b hb'
        have eq : (fun _ => (0:ℝ)) =ᶠ[𝓝 b] f n := by
          filter_upwards [hd.mem_nhds hb'] with t ht
          exact (ih t ht).symm
        exact ((h n b).congr_of_eventuallyEq eq).unique (hasDerivAt_const _ _)
    exact mem_of_superset (hd.mem_nhds hD) (fun b hb' n => he n b hb')
  have hu := (show IsClopen S from ⟨closed,opened⟩).eq_univ ⟨0,h0⟩
  intro t
  have ht : t ∈ S := hu.symm ▸ mem_univ _
  exact ht 0

end BUFM.Jacquet.Whittaker.Energy


end
end


-- RedIEIntegrate
section



noncomputable section
open Set Filter Topology
namespace BUFM.Jacquet.Whittaker.Energy
universe u v w
open Module
variable {V : Type u} {I : Type v} [Fintype I]
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V]

structure Model (D : I → End ℝ V) (τ : V →ₗ[ℝ] E)
    (ρ : I → ℝ → E →L[ℝ] E) : Prop where
  origin : ∀ i y, ρ i 0 y = y
  norm : ∀ i t y, ‖ρ i t y‖ = ‖y‖
  generator : ∀ i x t, HasDerivAt (fun s => ρ i s (τ x)) (ρ i t (τ (D i x))) t

variable {D : I → End ℝ V} {τ : V →ₗ[ℝ] E} {ρ : I → ℝ → E →L[ℝ] E}

omit [Fintype I] in
lemma Model.scalar (h : Model D τ ρ) (L : E →L[ℝ] ℝ) (i : I) (x : V) (t : ℝ) :
    HasDerivAt (fun s => L (ρ i s (τ x))) (L (ρ i t (τ (D i x)))) t :=
  L.hasFDerivAt.comp_hasDerivAt t (h.generator i x t)

lemma Model.variation (h : Model D τ ρ) : Variation (fun i => D i) τ := by
  intro L hL i
  refine ⟨fun t => L.comp (ρ i t), ?_, ?_, h.scalar L i⟩
  · ext y
    rw [ContinuousLinearMap.comp_apply,h.origin]
  · intro t
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y =>
      (L.le_opNorm (ρ i t y)).trans (by rw [h.norm]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg _))

theorem Model.flat (h : Model D τ ρ) (x : V) (hx : Seed D x)
    (L : E →L[ℝ] ℝ) (hL : ∀ z, L (τ z) = 0) (i : I) (t : ℝ) :
    L (ρ i t (τ x)) = 0 := by
  obtain ⟨R,B,hR,hB,hb⟩ := powers (τ:=τ) (D:=D) h.variation x hx
  let f := fun (n : ℕ) (s : ℝ) => L (ρ i s (τ ((D i ^ n) x)))
  have hd : ∀ n s, HasDerivAt (f n) (f (n+1) s) s := by
    intro n s
    dsimp only [f]
    rw [pow_succ', End.mul_apply]
    exact h.scalar L i _ s
  have h0 : ∀ n, f n 0 = 0 := by
    intro n
    dsimp [f]
    rw [h.origin, hL]
  have hbound : ∀ n s, |f n s| ≤ (‖L‖ * B) * R^n * n.factorial := by
    intro n s
    dsimp only [f]
    rw [← Real.norm_eq_abs]
    refine (L.le_opNorm _).trans ?_
    rw [h.norm, mul_assoc ‖L‖, mul_assoc ‖L‖]
    exact mul_le_mul_of_nonneg_left (hb i n) (norm_nonneg _)
  simpa only [f, pow_zero, End.one_apply] using unique hR hd h0 hbound t

/-- The infinitesimal orbit of a finite seed generates a closed space invariant
under each of the corresponding one-parameter groups. -/
theorem Model.integrate (h : Model D τ ρ) (x : V) (hx : Seed D x)
    (i : I) (t : ℝ) : ρ i t (τ x) ∈ τ.range.topologicalClosure := by
  let U := τ.range.topologicalClosure
  letI : IsClosed (U : Set E) := τ.range.isClosed_topologicalClosure
  let q : E →L[ℝ] E ⧸ U := U.mkQ.mkContinuous 1 fun y => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le _ _
  let y := ρ i t (τ x)
  by_contra hn
  have hy : q y ≠ 0 := fun e => hn ((Submodule.Quotient.mk_eq_zero U).mp e)
  obtain ⟨L,_,hL⟩ := exists_dual_vector ℝ _ hy
  have hq : ∀ z, (L.comp q) (τ z) = 0 := by
    intro z
    change L (q (τ z)) = 0
    rw [show q (τ z) = 0 from (Submodule.Quotient.mk_eq_zero U).mpr
      (τ.range.le_topologicalClosure ⟨z,rfl⟩), map_zero]
  have he : L (q y) = 0 := h.flat x hx _ hq i t
  exact (norm_ne_zero_iff.mpr hy) (hL.symm.trans he)

end BUFM.Jacquet.Whittaker.Energy


end
end


-- RedIEOrbit
section


noncomputable section
open Set Filter Topology
namespace BUFM.Jacquet.Whittaker.Energy
universe u v w

open TopologicalSpace
open scoped Pointwise

variable {G : Type u} {E : Type w} [MetricSpace E]

def Tame (π : G → E → E) (Q : Set E) (S : Set G) : Prop :=
  ∀ x ∈ Q, (fun g => π g x) '' S ⊆ closure Q ∧ IsSeparable ((fun g => π g x) '' S)

variable {π : G → E → E} {Q : Set E} {S T : Set G}

theorem Tame.extend (hπ : ∀ g, Continuous (π g)) (h : Tame π Q S)
    (x : E) (hx : x ∈ closure Q) :
    (fun g => π g x) '' S ⊆ closure Q ∧ IsSeparable ((fun g => π g x) '' S) := by
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  let F (n : ℕ) := (fun g => π g (a n)) '' S
  have he : (fun g => π g x) '' S ⊆ closure (⋃ n, F n) := by
    rintro _ ⟨g,hg,rfl⟩
    exact mem_closure_iff_seq_limit.mpr ⟨fun n => π g (a n),
      fun n => mem_iUnion.mpr ⟨n,g,hg,rfl⟩,
      ((hπ g).tendsto _).comp hlim⟩
  exact ⟨he.trans (closure_minimal (iUnion_subset fun n => (h _ (ha n)).1)
      isClosed_closure),
    (IsSeparable.iUnion (s := F) fun n => (h _ (ha n)).2).closure.mono he⟩

lemma Tame.union (h : Tame π Q S) (k : Tame π Q T) : Tame π Q (S ∪ T) := by
  intro x hx
  rw [image_union]
  exact ⟨union_subset (h x hx).1 (k x hx).1, (h x hx).2.union (k x hx).2⟩

lemma Tame.iUnion {J : Type*} [Countable J] {A : J → Set G}
    (h : ∀ j, Tame π Q (A j)) : Tame π Q (⋃ j, A j) := by
  intro x hx
  rw [image_iUnion]
  exact ⟨iUnion_subset fun j => (h j x hx).1, IsSeparable.iUnion fun j => (h j x hx).2⟩

variable [Group G]

lemma Tame.mul (hm : ∀ g k x, π (g*k) x = π g (π k x))
    (hπ : ∀ g, Continuous (π g)) (h : Tame π Q S) (k : Tame π Q T) :
    Tame π Q (S * T) := by
  intro x hx
  obtain ⟨u,hu,hu',hcl⟩ := (k x hx).2.exists_countable_dense_subset
  letI := hu'.to_subtype
  let F (z : u) := (fun g => π g z.val) '' S
  have hF (z : u) : F z ⊆ closure Q ∧ IsSeparable (F z) :=
    h.extend hπ _ ((k x hx).1 (hu z.prop))
  have he : (fun g => π g x) '' (S*T) ⊆ closure (⋃ z, F z) := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨g,hg,l,hl,rfl⟩ := mem_mul.mp ha
    dsimp only
    rw [hm]
    apply (closure_mono (show π g '' u ⊆ ⋃ z, F z from ?_))
    · exact closure_subset_preimage_closure_image (hπ g) (hcl ⟨l,hl,rfl⟩)
    rintro _ ⟨b,hb,rfl⟩
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,g,hg,rfl⟩
  exact ⟨he.trans (closure_minimal (iUnion_subset fun z => (hF z).1) isClosed_closure),
    (IsSeparable.iUnion (s := F) fun z => (hF z).2).closure.mono he⟩

theorem Tame.generate (ho : ∀ x, π 1 x = x) (hm : ∀ g k x, π (g*k) x = π g (π k x))
    (hπ : ∀ g, Continuous (π g)) (h : Tame π Q S) (hgen : Submonoid.closure S = ⊤) :
    Tame π Q univ := by
  have cover : ⋃ n : ℕ, S^n = univ := by
    apply eq_univ_of_forall
    intro g
    have hg : g ∈ Submonoid.closure S := by rw [hgen]; trivial
    induction hg using Submonoid.closure_induction with
    | mem x hx => exact mem_iUnion.mpr ⟨1,by rwa [pow_one]⟩
    | one => exact mem_iUnion.mpr ⟨0,by simp⟩
    | mul x y hx hy ix iy =>
      obtain ⟨a,ha⟩ := mem_iUnion.mp ix
      obtain ⟨b,hb⟩ := mem_iUnion.mp iy
      exact mem_iUnion.mpr ⟨a+b,by rw [pow_add]; exact mul_mem_mul ha hb⟩
  rw [← cover]
  apply Tame.iUnion
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, show (1 : Set G) = {1} from rfl, image_singleton, ho]
    exact ⟨singleton_subset_iff.mpr (subset_closure hx),
      ⟨{x}, countable_singleton _, subset_closure⟩⟩
  | succ n ih =>
    rw [pow_succ]
    exact Tame.mul hm hπ ih h

variable [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]

theorem strong (hm : ∀ g k x, π (g*k) x = π g (π k x))
    (hi : ∀ g, Isometry (π g)) {x : E} (hx : IsSeparable (range (fun g => π g x)))
    (hc : ∀ z r, 0 < r → IsClosed {g | dist (π g x) z ≤ r}) :
    Continuous (fun g => π g x) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A, hA, hcov⟩ := hx
  letI := hA.to_subtype
  let U (a : A) := {k | dist (π k x) a.val ≤ ε / 3}
  have hδ : 0 < ε / 3 := by positivity
  have cover : ⋃ a, U a = univ := by
    apply eq_univ_of_forall
    intro k
    obtain ⟨z,hz,d⟩ := Metric.mem_closure_iff.mp (hcov (mem_range_self k)) (ε/3) hδ
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,d.le⟩
  obtain ⟨a,k,hk⟩ := nonempty_interior_of_iUnion_of_closed
    (f := U) (fun a => hc _ _ hδ) cover
  have ht : Tendsto (fun y => k*g⁻¹*y) (𝓝 g) (𝓝 k) := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      (continuous_const.mul continuous_id : Continuous (fun y => k*g⁻¹*y)).tendsto g
  filter_upwards [ht (mem_interior_iff_mem_nhds.mp hk)] with y hy
  have h1 : dist (π (k*g⁻¹*y) x) a.val ≤ ε/3 := hy
  have h2 : dist (π k x) a.val ≤ ε/3 := show k ∈ U a from interior_subset hk
  have d : dist (π (k*g⁻¹*y) x) (π k x) = dist (π y x) (π g x) := by
    rw [← (hi (k*g⁻¹)).dist_eq (π y x) (π g x), ← hm, ← hm,
      mul_assoc k g⁻¹ g, inv_mul_cancel, mul_one]
  change dist (π y x) (π g x) < ε
  rw [← d]
  exact lt_of_le_of_lt (dist_triangle_right _ _ a.val) (by linarith only [h1,h2,hε])

end BUFM.Jacquet.Whittaker.Energy


end
end


-- RedIRContinue
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


/-- Holomorphic on a neighborhood of each point of the indicated real ray. -/
def Along (f : ℂ → ℂ) (b : ℝ) : Prop := ∀ x : ℝ, x < b → AnalyticAt ℂ f (x:ℂ)

namespace Along
variable {f g : ℂ → ℂ} {x a b : ℝ}

lemma add (hf : Along f b) (hg : Along g b) : Along (f+g) b :=
  fun x hx => (hf x hx).add (hg x hx)

lemma sub (hf : Along f b) (hg : Along g b) : Along (f-g) b :=
  fun x hx => (hf x hx).sub (hg x hx)

lemma mul (hf : Along f b) (hg : Along g b) : Along (f*g) b :=
  fun x hx => (hf x hx).mul (hg x hx)

lemma exp (hf : Along f b) : Along (Complex.exp ∘ f) b :=
  fun x hx => (hf x hx).cexp

lemma derivative (hf : Along f b) (n : ℕ) : Along (iteratedDeriv n f) b := by
  induction n with
  | zero => rwa [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact fun x hx => (ih x hx).deriv

lemma eq (hf : Along f b) (hg : Along g b) (ha : a < b) (he : f =ᶠ[𝓝 (a:ℂ)] g)
    (hx : x < b) : f x = g x := by
  let U := Complex.ofReal '' Iio b
  have hu : IsPreconnected U := isPreconnected_Iio.image _ Complex.continuous_ofReal.continuousOn
  have fa : AnalyticOnNhd ℂ f U := by rintro _ ⟨t,ht,rfl⟩;exact hf _ ht
  have ga : AnalyticOnNhd ℂ g U := by rintro _ ⟨t,ht,rfl⟩;exact hg _ ht
  exact fa.eqOn_of_preconnected_of_eventuallyEq ga hu ⟨a,ha,rfl⟩ he ⟨x,hx,rfl⟩

def absolute (f : ℂ → ℂ) : Set ℝ := {x | ∀ n : ℕ, 0 ≤ iteratedDeriv n f (x:ℂ)}

lemma closed (hf : Along f b) (hx : x < b) (a : ℝ) :
    IsClosed (absolute f ∩ Icc a x) := by
  let S (n : ℕ) := {t : ℝ | 0 ≤ iteratedDeriv n f (t:ℂ)}
  have eqn : absolute f ∩ Icc a x = ⋂ n, Icc a x ∩ S n := by
    ext t
    simp only [absolute,S,mem_inter_iff,mem_iInter,mem_setOf_eq]
    exact ⟨fun h n => ⟨h.2,h.1 n⟩,fun h => ⟨fun n => (h n).2,(h 0).1⟩⟩
  rw [eqn]
  apply isClosed_iInter
  intro n
  have hc : ContinuousOn (fun t : ℝ => iteratedDeriv n f (t:ℂ)) (Icc a x) := by
    intro t ht
    exact ((hf.derivative n t (ht.2.trans_lt hx)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

lemma later (hf : Along f b) (hx : x < b) (hn : x ∈ absolute f) :
    absolute f ∈ 𝓝[>] x := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hf x hx).eventually_analyticAt
  have hd (m : ℕ) : DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball (x:ℂ) r) := by
    induction m with
    | zero =>
      rw [iteratedDeriv_zero]
      exact fun _ hz => (h hz).differentiableAt.differentiableWithinAt
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv Metric.isOpen_ball
  have hu : ∀ᶠ y : ℝ in 𝓝[>] x, (y:ℂ) ∈ Metric.ball (x:ℂ) r :=
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Metric.ball_mem_nhds _ hr)
  filter_upwards [hu,self_mem_nhdsWithin] with y hy he
  intro m
  apply (hd m).nonneg_of_iteratedDeriv_nonneg _ (Complex.real_le_real.mpr (le_of_lt he)) hy
  intro n
  simp only [iteratedDeriv_eq_iterate]
  simpa only [iteratedDeriv_eq_iterate,Function.iterate_add_apply] using hn (n+m)

lemma propagate (hf : Along f b) (ha : a ∈ absolute f) (hax : a ≤ x) (hx : x < b) :
    x ∈ absolute f := by
  apply (hf.closed hx a).Icc_subset_of_forall_mem_nhdsWithin ha _ (right_mem_Icc.mpr hax)
  exact fun y hy => hf.later (hy.2.2.trans hx) hy.1

end Along


end BUFM.PositiveBG.Rankin
end

end


-- RedIRSeries
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


namespace Laplace
variable {I : Type u} {w : I → ℝ} {a : I → ℂ} {x y : ℝ}

def term (a : I → ℂ) (w : I → ℝ) (z : ℂ) (i : I) : ℂ :=
  a i * Complex.exp (w i * z)

def series (a : I → ℂ) (w : I → ℝ) (z : ℂ) : ℂ := ∑' i, term a w z i

def part (a : I → ℂ) (w : I → ℝ) (S : Finset I) (z : ℂ) : ℂ := ∑ i ∈ S, term a w z i

def half (x : ℝ) : Set ℂ := {z | z.re < x}

lemma half_open (x : ℝ) : IsOpen (half x) := isOpen_lt Complex.continuous_re continuous_const
lemma half_mem (h : x < y) : (x:ℂ) ∈ half y := h

lemma term_analytic (a : I → ℂ) (w : I → ℝ) (i : I) (z : ℂ) :
    AnalyticAt ℂ (fun t => term a w t i) z :=
  analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)

lemma term_norm (a : I → ℂ) (w : I → ℝ) (i : I) (z : ℂ) :
    ‖term a w z i‖ = ‖a i‖ * Real.exp (w i * z.re) := by
  simp [term,norm_mul,Complex.norm_exp]

lemma term_le (hw : 0 ≤ w) (a : I → ℂ) (i : I) (z : ℂ) (hz : z ∈ half y) :
    ‖term a w z i‖ ≤ ‖term a w (y:ℂ) i‖ := by
  rw [term_norm,term_norm,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (le_of_lt hz) (hw i))) (norm_nonneg _)

lemma summable (hw : 0 ≤ w) (ha : Summable (term a w (y:ℂ))) {z : ℂ} (hz : z ∈ half y) :
    Summable (term a w z) :=
  Summable.of_norm_bounded _ ha.norm (fun i => term_le hw a i z hz)

lemma partial_analytic (a : I → ℂ) (w : I → ℝ) (S : Finset I) (z : ℂ) :
    AnalyticAt ℂ (part a w S) z :=
  Finset.analyticAt_sum (f:=fun i t => term a w t i) S (fun i _ => term_analytic a w i _)

lemma local_uniform (hw : 0 ≤ w) (ha : Summable (term a w (y:ℂ))) :
    TendstoLocallyUniformlyOn (part a w) (series a w) atTop (half y) :=
  (tendstoUniformlyOn_tsum (f:=fun i z => term a w z i) ha.norm (term_le hw a)).tendstoLocallyUniformlyOn

lemma analytic (hw : 0 ≤ w) (ha : Summable (term a w (y:ℂ))) {z : ℂ} (hz : z ∈ half y) :
    AnalyticAt ℂ (series a w) z := by
  apply DifferentiableOn.analyticAt _ ((half_open y).mem_nhds hz)
  exact (local_uniform hw ha).differentiableOn (Eventually.of_forall fun S t _ =>
    (partial_analytic a w S t).differentiableAt.differentiableWithinAt) (half_open y)

lemma along (hw : 0 ≤ w) (ha : ∀ x : ℝ, x < y → Summable (term a w (x:ℂ))) :
    Along (series a w) y := by
  intro x hx
  obtain ⟨t,ht,ht'⟩ := exists_between hx
  exact analytic hw (ha t ht') (half_mem ht)

lemma uniform_deriv (hw : 0 ≤ w) (ha : Summable (term a w (y:ℂ))) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun S => iteratedDeriv n (part a w S))
      (iteratedDeriv n (series a w)) atTop (half y) := by
  have hd (n : ℕ) (S : Finset I) :
      DifferentiableOn ℂ (iteratedDeriv n (part a w S)) (half y) := by
    induction n with
    | zero =>
      rw [iteratedDeriv_zero]
      exact fun z _ => (partial_analytic a w S z).differentiableAt.differentiableWithinAt
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv (half_open y)
  induction n with
  | zero => simp only [iteratedDeriv_zero];exact local_uniform hw ha
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall (hd n)) (half_open y)

end Laplace


end BUFM.PositiveBG.Rankin
end

end


-- RedIRSign
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


namespace Laplace
variable {I : Type u} {w : I → ℝ} {a : I → ℂ} {x y : ℝ}

lemma term_sign (hw : 0 ≤ w) (ha : 0 ≤ a) (x : ℝ) (i : I) (m : ℕ) :
    PositiveJet (fun z => term a w z i) (x:ℂ) m := by
  refine ⟨term_analytic _ _ _ _,fun n _ => ?_⟩
  unfold term
  have h : AnalyticAt ℂ (fun z : ℂ => Complex.exp (w i * z)) (x:ℂ) :=
    (analyticAt_const.mul analyticAt_id).cexp
  rw [iteratedDeriv_const_mul h.contDiffAt,iteratedDeriv_cexp_const_mul]
  dsimp only
  rw [← Complex.ofReal_mul,← Complex.ofReal_exp]
  exact mul_nonneg (ha i) (mul_nonneg (pow_nonneg (Complex.zero_le_real.mpr (hw i)) _)
    (Complex.zero_le_real.mpr (Real.exp_pos _).le))

lemma part_sign (hw : 0 ≤ w) (ha : 0 ≤ a) (x : ℝ) (S : Finset I) (m : ℕ) :
    PositiveJet (part a w S) (x:ℂ) m := by
  induction S using Finset.induction_on with
  | empty =>
    have hz (n : ℕ) : iteratedDeriv n (fun _ : ℂ => (0:ℂ)) = fun _ => 0 := by
      induction n with
      | zero => rw [iteratedDeriv_zero]
      | succ n ih => rw [iteratedDeriv_succ,ih];funext t; exact deriv_const _ _
    rw [show part a w ∅ = fun _ => 0 by funext z; simp [part]]
    exact ⟨analyticAt_const,fun n _ => by rw [hz n]⟩
  | @insert i S hi ih =>
    apply ((term_sign hw ha x i m).add ih).congr
    exact Eventually.of_forall fun t => (Finset.sum_insert hi).symm

lemma series_sign (hw : 0 ≤ w) (ha : 0 ≤ a) (hs : Summable (term a w (y:ℂ))) (hxy : x < y)
    (m : ℕ) : PositiveJet (series a w) (x:ℂ) m := by
  refine ⟨analytic hw hs (half_mem hxy),fun n hn => ?_⟩
  apply ge_of_tendsto ((uniform_deriv hw hs n).tendsto_at (half_mem hxy))
  exact Eventually.of_forall fun S => (part_sign hw ha x S m).good n hn

lemma tail_sign (hw : 0 ≤ w) (ha : 0 ≤ a) (hs : Summable (term a w (y:ℂ))) (hxy : x < y)
    (S : Finset I) (m : ℕ) : PositiveJet (series a w - part a w S) (x:ℂ) m := by
  let T : Set I := (S:Set I)ᶜ
  have h := series_sign (w:=w ∘ (Subtype.val : T → I)) (a:=a ∘ (Subtype.val : T → I))
    (fun i => hw i.val) (fun i => ha i.val) (hs.subtype T) hxy m
  apply h.congr
  filter_upwards [(half_open y).mem_nhds (half_mem hxy)] with t ht
  exact eq_sub_of_add_eq' ((summable hw hs ht).sum_add_tsum_compl (s:=S))

lemma exp_sign (hw : 0 ≤ w) (ha : 0 ≤ a) (hs : Summable (term a w (y:ℂ))) (hxy : x < y)
    (S : Finset I) (m : ℕ) :
    PositiveJet (Complex.exp ∘ series a w - part a w S) (x:ℂ) m := by
  have h := (series_sign hw ha hs hxy m).exp_sub.add (tail_sign hw ha hs hxy S m)
  rwa [sub_add_sub_cancel] at h

end Laplace


end BUFM.PositiveBG.Rankin
end

end


-- RedIRLandau
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


namespace Laplace
variable {I : Type u} {w : I → ℝ} {a d : I → ℂ} {f g : ℂ → ℂ} {x y b : ℝ}

/-- An exponential Dirichlet series identity in some left half-plane. The
coordinate is minus the usual complex variable of a Dirichlet series. -/
def Initial (f : ℂ → ℂ) (a : I → ℂ) (w : I → ℝ) : Prop :=
  ∃ y : ℝ, ∀ z ∈ half y, Summable (term a w z) ∧ f z = Complex.exp (series a w z)

namespace Initial

lemma add (hf : Initial f a w) (hg : Initial g d w) : Initial (f*g) (a+d) w := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine ⟨min r s,fun z hz => ?_⟩
  obtain ⟨ha,hf⟩ := hr z (lt_of_lt_of_le (show z.re < min r s from hz) (min_le_left r s))
  obtain ⟨hd,hg⟩ := hs z (lt_of_lt_of_le (show z.re < min r s from hz) (min_le_right r s))
  have hm : term (a+d) w z = term a w z + term d w z := by funext i;simp [term,add_mul]
  rw [hm]
  refine ⟨ha.add hd,?_⟩
  rw [Pi.mul_apply,hf,hg,← Complex.exp_add]
  unfold series
  rw [hm]
  exact congrArg Complex.exp (ha.hasSum.add hd.hasSum).tsum_eq.symm

lemma congr (h : Initial f a w) (he : ∀ᶠ x in atBot, ∀ z ∈ half x, f z = g z) :
    Initial g a w := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs,h⟩ := (he.and (eventually_le_atBot r)).exists
  exact ⟨s,fun z hz => by rw [← hs z hz];exact hr z (lt_of_lt_of_le hz h)⟩

lemma left (h : Initial f a w) (x : ℝ) :
    ∃ y : ℝ, y < x ∧ ∃ t : ℝ, y < t ∧ Summable (term a w (t:ℂ)) ∧
      f =ᶠ[𝓝 (y:ℂ)] Complex.exp ∘ series a w := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨y,hy⟩ := exists_lt (min r x)
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_of_lt_of_le hy (min_le_left _ _))
  exact ⟨y,lt_of_lt_of_le hy (min_le_right _ _),t,ht,(hr _ (half_mem ht')).1,
    Eventually.mono ((half_open r).mem_nhds (half_mem (ht.trans ht'))) fun z hz => (hr z hz).2⟩

lemma eq_series (h : Initial f a w) (hf : Along f b) (hw : 0 ≤ w)
    (hs : ∀ y : ℝ, y < b → Summable (term a w (y:ℂ))) (hx : x < b) :
    f x = Complex.exp (series a w (x:ℂ)) := by
  obtain ⟨r,hr,_,_,_,he⟩ := h.left x
  exact hf.eq (along hw hs).exp (hr.trans hx) he hx

lemma bound (h : Initial f a w) (hf : Along f b) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hx : x < b) (S : Finset I) : part a w S (x:ℂ) ≤ f x := by
  obtain ⟨r,hr,t,ht,hs,he⟩ := h.left x
  have h₀ : r ∈ Along.absolute (f - part a w S) := by
    intro n
    have h' := (exp_sign hw ha hs ht S n).congr (he.symm.sub (EventuallyEq.refl _ _))
    exact h'.good n le_rfl
  have h₁ := (hf.sub (fun z _ => partial_analytic a w S _)).propagate h₀ hr.le hx
  have h₂ := h₁ 0
  rw [iteratedDeriv_zero,Pi.sub_apply] at h₂
  exact sub_nonneg.mp h₂

/-- Landau's continuation principle applied directly to the logarithmic
coefficients. They need only be nonnegative in the original expansion. -/
theorem landau (h : Initial f a w) (hf : Along f b) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hx : x < b) : Summable (term a w (x:ℂ)) := by
  apply summable_norm_iff.mp
  apply summable_of_sum_le (c:=(f x).re) (fun i => norm_nonneg _)
  intro S
  refine le_trans ?_ (Complex.le_def.mp (h.bound hf hw ha hx S)).1
  rw [part,Complex.re_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  have ht : 0 ≤ term a w (x:ℂ) i := (term_sign hw ha x i 0).value
  exact (congrArg norm (Complex.eq_re_of_ofReal_le ht)).trans
    (Complex.norm_of_nonneg (Complex.nonneg_iff.mp ht).1)

end Initial
end Laplace


end BUFM.PositiveBG.Rankin
end

end
