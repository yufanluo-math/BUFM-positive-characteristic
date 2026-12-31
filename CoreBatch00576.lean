import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.RestrictedProduct
import Mathlib.Topology.ContinuousMap.StoneWeierstrass


-- MovingBase
section





/-! # A uniform first derivative when the base point varies -/
noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The point where we begin the increment need only vary continuously.
This permits products of flows without any a priori differentiability of
the function as a function of several variables. -/
theorem increment (f : E → E → F) (D : E × E → E →L[ℝ] F)
    (hD : ContinuousAt D (0,0))
    (hf : ∀ u v, HasFDerivAt (f u) (D (u,v)) v) :
    HasFDerivAt (fun u ↦ f u u - f u 0) (D (0,0)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hD ε hε
  filter_upwards [Metric.ball_mem_nhds (0:E) hδ] with u hu
  let φ : ℝ → F := fun t ↦ f u (t • u) - t • D (0,0) u
  let S : ℝ → F := fun t ↦ (D (u,t • u) - D (0,0)) u
  have hh (t : ℝ) : HasDerivAt φ (S t) t := by
    have ht : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
      simpa using (hasDerivAt_id' t).smul_const u
    have hs : HasDerivAt (fun s : ℝ ↦ s • D (0,0) u) (D (0,0) u) t := by
      simpa using (hasDerivAt_id' t).smul_const (D (0,0) u)
    exact ((hf u (t • u)).comp_hasDerivAt t ht).sub hs
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖S t‖ ≤ ε * ‖u‖ := by
    have hlt : ‖u‖ < δ := by simpa [Metric.mem_ball] using hu
    have hs : ‖t • u‖ ≤ ‖u‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have hw : ‖D (u,t • u) - D (0,0)‖ ≤ ε := by
      rw [← dist_eq_norm]
      apply le_of_lt
      apply hd
      rw [Prod.dist_eq,dist_zero_right,dist_zero_right]
      exact max_lt hlt (lt_of_le_of_lt hs hlt)
    exact ((D (u,t • u) - D (0,0)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=φ) (f':=S) (fun t _ ↦ (hh t).hasDerivWithinAt) hb
  simpa only [φ,one_smul,zero_smul,sub_zero,sub_self,zero_add,sub_right_comm] using he

end BUFM.PositiveBG.SmoothTest
end

end


-- MovingProducts
section

/-! # Differentiating products of one-parameter subgroups at the origin -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : Submodule ℝ (G → ℂ))

/-- The derivative of every function in the space along this motion is
represented by vectors in the same space. The estimate is valid at every
continuously moving initial point. -/
def Moves (p : E → G) : Prop :=
  ∀ f ∈ V, ∃ D : G → E →L[ℝ] ℂ, (∀ v : E, (fun g ↦ D g v) ∈ V) ∧
    ∀ a : E → G, ContinuousAt a 0 →
      HasFDerivAt (fun t ↦ f (a t * p t) - f (a t)) (D (a 0)) 0

variable {V}

omit [IsTopologicalGroup G] in
theorem Moves.origin {p : E → G} (hp : Moves V p) (f : G → ℂ) (h : f ∈ V) :
    ∃ D : G → E →L[ℝ] ℂ, (∀ v, (fun g ↦ D g v) ∈ V) ∧
      ∀ g : G, HasFDerivAt (fun t ↦ f (g * p t)) (D g) 0 := by
  obtain ⟨D,hD,hd⟩ := hp f h
  refine ⟨D,hD,fun g ↦ ?_⟩
  have ht := (hd (fun _ ↦ g) continuousAt_const).add_const (f g)
  simpa only [sub_add_cancel] using ht

theorem Moves.mul {p q : E → G} (hp : Moves V p) (hq : Moves V q)
    (h₀ : p 0 = 1) (hc : ContinuousAt p 0) : Moves V (fun t ↦ p t * q t) := by
  intro f h
  obtain ⟨D,hD,dD⟩ := hp f h
  obtain ⟨L,hL,dL⟩ := hq f h
  refine ⟨fun g ↦ L g + D g,fun v ↦ V.add_mem (hL v) (hD v),?_⟩
  intro a ha
  have ht := (dL (fun t ↦ a t * p t) (ha.mul hc)).add (dD a ha)
  simpa only [h₀,mul_one,sub_add_sub_cancel,mul_assoc] using ht

omit [IsTopologicalGroup G] in
theorem Moves.constant : Moves V (fun _ : E ↦ (1 : G)) := by
  intro f _
  refine ⟨fun _ ↦ 0,fun _ ↦ V.zero_mem,?_⟩
  intro a _
  simp only [mul_one,sub_self]
  exact hasFDerivAt_const _ _

/-- A direction acts on every vector by differentiating right translation. -/
def Acts (V : Submodule ℝ (G → ℂ)) (p : ℝ → G) : Prop :=
  ∀ f ∈ V, ∃ y ∈ V, ∀ g : G, HasDerivAt (fun t ↦ f (g * p t)) (y g) 0

theorem Acts.moves (hc : ∀ f ∈ V, Continuous f)
    {p : ℝ → G} (hp : Acts V p) (hp₀ : p 0 = 1)
    (ha : ∀ t s, p (t+s) = p t * p s) (hpc : Continuous p) (b : E →L[ℝ] ℝ) :
    Moves V (fun t ↦ p (b t)) := by
  intro f h
  obtain ⟨y,hy,hd⟩ := hp f h
  let D : G → E →L[ℝ] ℂ := fun g ↦ b.smulRight (y g)
  refine ⟨D,fun v ↦ V.smul_mem (b v) hy,?_⟩
  have hyc := hc y hy
  have hd' (g : G) (s : ℝ) : HasDerivAt (fun t ↦ f (g*p t)) (y (g*p s)) s := by
    have hr : HasDerivAt (fun t : ℝ ↦ t - s) 1 s := (hasDerivAt_id' s).sub_const _
    have he := (hd (g*p s)).scomp_of_eq s hr (sub_self s).symm
    simpa only [Function.comp_def,mul_assoc,← ha,add_sub_cancel,
      add_sub_cancel_left,add_sub_cancel_right,add_sub_assoc,one_smul] using he
  intro a ac
  let F : E → E → ℂ := fun u t ↦ f (a u * p (b t))
  let B : E × E → E →L[ℝ] ℂ := fun z ↦ D (a z.1 * p (b z.2))
  have hb : ContinuousAt B (0,0) := by
    have hc' : ContinuousAt (fun z : E × E ↦ a z.1) (0,0) :=
      ac.comp_of_eq (show ContinuousAt (@Prod.fst E E) (0,0) from continuousAt_fst) rfl
    have he : ContinuousAt (fun z : E × E ↦ y (a z.1 * p (b z.2))) (0,0) :=
      hyc.continuousAt.comp (hc'.mul
        ((hpc.comp (b.continuous.comp continuous_snd)).continuousAt))
    exact (ContinuousLinearMap.smulRightL ℝ E ℂ b).continuous.continuousAt.comp he
  have hdF (u v : E) : HasFDerivAt (F u) (B (u,v)) v :=
    (hd' (a u) (b v)).hasFDerivAt.comp v b.hasFDerivAt
  have hin := increment F B hb hdF
  simpa only [B,F,map_zero,hp₀,mul_one] using hin

end BUFM.PositiveBG.SmoothTest
end

end


-- LinearizedCharts
section

/-! # The linear terms in local coordinates of products of motions -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : Submodule ℝ (G → ℂ))

structure Coordinates (G : Type*) [Group G] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  read : G → E
  inj : Function.Injective read
  prod : E →L[ℝ] E →L[ℝ] E
  mul : ∀ g h, read (g*h) = prod (read g) (read h)
  left : ∀ v, prod (read 1) v = v
  right : ∀ v, prod v (read 1) = v

namespace Coordinates
variable (C : Coordinates G E)

def Attains (L : E →L[ℝ] E) : Prop :=
  ∃ p : E → G, p 0 = 1 ∧ Continuous p ∧ ContDiff ℝ ∞ (fun x ↦ C.read (p x)) ∧
    HasFDerivAt (fun x ↦ C.read (p x)) L 0 ∧ Moves V p

variable {V C}

omit [IsTopologicalGroup G] in
theorem Attains.zero : C.Attains V 0 := by
  exact ⟨fun _ ↦ 1,rfl,continuous_const,contDiff_const,hasFDerivAt_const _ _,Moves.constant⟩

theorem Attains.sum {L M : E →L[ℝ] E}
    (h : C.Attains V L) (k : C.Attains V M) : C.Attains V (L+M) := by
  obtain ⟨p,hp,cp,sp,dp,hp'⟩ := h
  obtain ⟨q,hq,cq,sq,dq,hq'⟩ := k
  refine ⟨fun t ↦ p t * q t,by simp only [hp,hq,one_mul],cp.mul cq,?_,?_,
    hp'.mul hq' hp cp.continuousAt⟩
  · simp_rw [C.mul]
    exact (C.prod.contDiff.comp sp).clm_apply sq
  · simp_rw [C.mul]
    have ht := (C.prod.hasFDerivAt.comp (0 : E) dp).clm_apply dq
    convert ht using 1
    ext v
    simp [hp,hq,Function.comp_def,C.left,C.right,add_comm]

theorem Attains.finite {ι : Type*} {L : ι → E →L[ℝ] E} (s : Finset ι)
    (h : ∀ i ∈ s, C.Attains V (L i)) : C.Attains V (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Attains.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).sum (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

def Direction (V : Submodule ℝ (G → ℂ)) (C : Coordinates G E) (v : E) : Prop :=
  ∀ b : E →L[ℝ] ℝ, C.Attains V (b.smulRight v)

theorem Direction.flow (hc : ∀ f ∈ V, Continuous f)
    {p : ℝ → G} (hp : Acts V p) (h₀ : p 0 = 1) (ha : ∀ t s, p (t+s) = p t * p s)
    (hc' : Continuous p) (hs : ContDiff ℝ ∞ (fun t ↦ C.read (p t)))
    {v : E} (hd : HasDerivAt (fun t ↦ C.read (p t)) v 0) : C.Direction V v := by
  intro b
  refine ⟨fun t ↦ p (b t),by simp only [map_zero,h₀],hc'.comp b.continuous,hs.comp b.contDiff,?_,
    hp.moves hc h₀ ha hc' b⟩
  have ht : HasDerivAt (fun t ↦ C.read (p t)) v (b 0) := by rw [map_zero]; exact hd
  exact ht.hasFDerivAt.comp 0 b.hasFDerivAt

theorem Direction.sum {v w : E} (h : C.Direction V v) (k : C.Direction V w) :
    C.Direction V (v+w) := by
  intro b
  rw [show b.smulRight (v+w) = b.smulRight v + b.smulRight w from by ext; simp [smul_add]]
  exact (h b).sum (k b)

theorem Direction.finite {ι : Type*} {v : ι → E} (s : Finset ι)
    (h : ∀ i ∈ s, C.Direction V (v i)) : C.Direction V (∑ i ∈ s, v i) := by
  intro b
  have he : b.smulRight (∑ i ∈ s, v i) = ∑ i ∈ s, b.smulRight (v i) := by
    ext z
    simp [Finset.smul_sum,ContinuousLinearMap.sum_apply]
  rw [he]
  exact Attains.finite s (fun i hi ↦ h i hi b)

end Coordinates
end BUFM.PositiveBG.SmoothTest
end

end


-- ProjectedChart
section



/-! # Coordinates on a real form inside a larger vector space -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Submodule ℝ (G → ℂ)}
namespace Coordinates
variable {C : Coordinates G E}

variable [FiniteDimensional ℝ E]

theorem Direction.lift {P : E →L[ℝ] E}
    (h : ∀ v : E, C.Direction V (P v)) : C.Attains V P := by
  let b := Module.finBasis ℝ E
  let L (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] E :=
    (b.coord i).toContinuousLinearMap.smulRight (P (b i))
  have he : (∑ i, L i) = P := by
    ext v
    rw [ContinuousLinearMap.sum_apply]
    change ∑ i, b.repr v i • P (b i) = _
    simpa only [map_sum,map_smul] using congrArg P (b.sum_repr v)
  rw [← he]
  exact Attains.finite _ (fun i _ ↦ h (b i) (b.coord i).toContinuousLinearMap)

/-- The derivative of the local word is a projection, since the entries
include conjugate pairs. Add the identity on its kernel before inverting. -/
theorem recover {P : E →L[ℝ] E}
    (hP : ∀ v, P (P v) = P v) (hp : ∀ g, P (C.read g) = C.read g)
    (ha : C.Attains V P) :
    ∃ (p : E → G) (s : E → E), Moves V p ∧ s (C.read 1) = 0 ∧
      HasFDerivAt s (ContinuousLinearMap.id ℝ E) (C.read 1) ∧
      ∀ᶠ y in 𝓝 (C.read 1), ∀ g : G, C.read g = y → p (s y) = g := by
  obtain ⟨p,h₀,_,hq,hd,hm⟩ := ha
  let Q := fun x ↦ C.read (p x) + (x-P x)
  have hQ : ContDiff ℝ ∞ Q := hq.add (contDiff_id.sub P.contDiff)
  have he : Q 0 = C.read 1 := by simp [Q,h₀]
  have dQ : HasFDerivAt Q (ContinuousLinearMap.id ℝ E) 0 := by
    simpa only [add_sub_cancel] using hd.add ((hasFDerivAt_id (0:E)).sub P.hasFDerivAt)
  letI := FiniteDimensional.complete ℝ E
  let e := ContinuousLinearEquiv.refl ℝ E
  have ds : HasStrictFDerivAt Q (e : E →L[ℝ] E) 0 :=
    hQ.contDiffAt.hasStrictFDerivAt' dQ (by simp)
  let s := HasStrictFDerivAt.localInverse Q e 0 ds
  refine ⟨p,s,hm,?_,?_,?_⟩
  · rw [← he]
    exact ds.localInverse_apply_image
  · rw [← he]
    exact ds.to_localInverse.hasFDerivAt
  · rw [← he]
    filter_upwards [ds.eventually_right_inverse] with y hy
    rintro g rfl
    apply C.inj
    have hx : P (Q (s (C.read g))) = P (C.read g) := congrArg P hy
    simpa only [Q,map_add,map_sub,hP,hp,sub_self,add_zero] using hx

end Coordinates
end BUFM.PositiveBG.SmoothTest
end

end


-- SmoothCoordinates
section

/-! # From derivatives of right translates to ordinary smoothness -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Submodule ℝ (G → ℂ)}
namespace Coordinates
variable {C : Coordinates G E}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : E →L[ℝ] E} {c : F → G}

omit [FiniteDimensional ℝ F] in
/-- A formula for the differential on a test family in terms of vectors
in the original space and the right increment of the argument. -/
theorem derivative (hP : ∀ v, P (P v) = P v) (hp : ∀ g, P (C.read g) = C.read g)
    (ha : C.Attains V P) (hs : ContDiff ℝ ∞ (fun x ↦ C.read (c x)))
    (f : G → ℂ) (hf : f ∈ V) :
    ∃ D : G → E →L[ℝ] ℂ, (∀ v, (fun g ↦ D g v) ∈ V) ∧
      ∀ x, HasFDerivAt (fun y ↦ f (c y))
        ((D (c x)).comp ((C.prod (C.read ((c x)⁻¹))).comp
          (fderiv ℝ (fun y ↦ C.read (c y)) x))) x := by
  obtain ⟨p,s,hm,h₁,dh,hr⟩ := recover hP hp ha
  obtain ⟨D,hD,dD⟩ := hm.origin _ hf
  refine ⟨D,hD,?_⟩
  intro x
  let a (y : F) := C.read ((c x)⁻¹ * c y)
  have h0 : a x = C.read 1 := by simp [a]
  have hd : HasFDerivAt a
      ((C.prod (C.read ((c x)⁻¹))).comp (fderiv ℝ (fun y ↦ C.read (c y)) x)) x := by
    simp_rw [a,C.mul]
    exact (C.prod _).hasFDerivAt.comp x ((hs.differentiable (by simp)) x).hasFDerivAt
  have hdh : HasFDerivAt s (ContinuousLinearMap.id ℝ E) (a x) := h0.symm ▸ dh
  have hd' := dD (c x)
  rw [← h₁,← h0] at hd'
  apply (hd'.comp x (hdh.comp x hd)).congr_of_eventuallyEq
  have ht : Tendsto a (𝓝 x) (𝓝 (C.read 1)) := h0 ▸ hd.continuousAt
  filter_upwards [ht.eventually hr] with y hy
  simp only [Function.comp_apply,hy ((c x)⁻¹ * c y) rfl,mul_inv_cancel_left]

/-- Smoothness on every smooth family, in any finite number of real
parameters. The test uses only the entries of the matrix and its inverse. -/
theorem smooth (hP : ∀ v, P (P v) = P v) (hp : ∀ g, P (C.read g) = C.read g)
    (ha : ∀ v, C.Direction V (P v)) (hs : ContDiff ℝ ∞ (fun x ↦ C.read (c x)))
    (hi : ContDiff ℝ ∞ (fun x ↦ C.read ((c x)⁻¹))) (f : G → ℂ) (hf : f ∈ V) :
    ContDiff ℝ ∞ (fun x ↦ f (c x)) := by
  have hb := Direction.lift ha
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    obtain ⟨D,_,hd⟩ := derivative hP hp hb hs f hf
    simpa only [Nat.cast_zero,contDiff_zero] using
      (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt)
  | succ n ih =>
    obtain ⟨D,hD,hd⟩ := derivative hP hp hb hs f hf
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x ↦ (hd x).differentiableAt,by simp,?_⟩
    intro v
    simp_rw [fun x ↦ (hd x).fderiv]
    have hd' : ContDiff ℝ (n : WithTop ℕ∞) (fun x ↦ D (c x)) :=
      contDiff_clm_apply_iff.mpr (fun u ↦ ih _ (hD u))
    have ha' : ContDiff ℝ (n : WithTop ℕ∞)
        (fun x ↦ (C.prod (C.read ((c x)⁻¹))).comp (fderiv ℝ (fun y ↦ C.read (c y)) x)) :=
      (C.prod.contDiff.comp (contDiff_infty.mp hi n)).clm_comp
        ((contDiff_infty.mp hs (n+1)).fderiv_right (by rw [Nat.cast_succ]))
    exact (hd'.clm_comp ha').clm_apply contDiff_const

end Coordinates
end BUFM.PositiveBG.SmoothTest
end

end


-- ScalarFlow
section


/-! # Differentiability of the action of a central one-parameter subgroup -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


open MeasureTheory intervalIntegral
theorem character {χ : ℝ → ℂ} (hc : Continuous χ) (h0 : χ 0 = 1)
    (h : ∀ s t, χ (s+t) = χ s * χ t) : Differentiable ℝ χ := by
  classical
  let B : ℝ → ℂ := fun t ↦ ∫ x in (0 : ℝ)..t, χ x
  have hB (t : ℝ) : HasDerivAt B (χ t) t :=
    integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  obtain ⟨a,ha⟩ : ∃ a : ℝ, B a ≠ 0 := by
    by_contra! he
    have hw := hB 0
    rw [show B = fun _ ↦ 0 by exact funext he,h0] at hw
    exact one_ne_zero (hw.unique (hasDerivAt_const _ _))
  have he : χ = fun t : ℝ ↦ (B (t+a)-B t) / B a := by
    funext t
    apply (eq_div_iff ha).mpr
    unfold B
    rw [integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    simpa only [h,add_zero] using integral_comp_add_left (a:=0) (b:=a) χ t
  rw [he]
  have hd : Differentiable ℝ B := fun t ↦ (hB t).differentiableAt
  exact ((hd.comp (differentiable_id.add_const a)).sub hd).div_const _

variable {G : Type*} [Group G] (V : Submodule ℝ (G → ℂ))

theorem acts_of_character (hV : ∀ f ∈ V, ∀ z : ℂ, (fun g ↦ z * f g) ∈ V)
    {p : ℝ → G} {χ : ℝ → ℂ} (hc : Continuous χ) (h0 : χ 0 = 1)
    (h : ∀ s t, χ (s+t) = χ s * χ t)
    (e : ∀ f ∈ V, ∀ g t, f (g * p t) = χ t * f g) : Acts V p := by
  intro f hf
  refine ⟨_,hV f hf (deriv χ 0),?_⟩
  intro g
  simp_rw [e f hf]
  exact ((character hc h0 h 0).hasDerivAt).mul_const (f g)

end BUFM.PositiveBG.SmoothTest
end

end


-- CountableSchur
section



/-! # Scalar endomorphisms on a countably spanned irreducible space -/
noncomputable section
namespace BUFM.PositiveBG.CountableSchur
open Module Submodule Cardinal
universe u
variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

def Small (F V : Type u) [Field F] [AddCommGroup V] [Module F V] : Prop :=
  ∀ f : F → V, ¬ LinearIndependent F f

theorem small_of_countable [Uncountable F] (S : Set V) (hs : S.Countable)
    (h : span F S = ⊤) : Small F V := by
  intro f hi
  exact (not_le.mpr (aleph0_lt_mk (α:=F))) ((linearIndependent_le_span'' hi S h).trans
    (le_aleph0_iff_set_countable.mpr hs))

theorem Small.pull (h : Small F W) (i : V →ₗ[F] W) (hi : Function.Injective i) :
    Small F V := fun _ ha ↦ h _ (ha.map' i (LinearMap.ker_eq_bot.mpr hi))

variable [IsAlgClosed F] {T : End F V} {x : V} {v : F → V}

/-- If the operator has no eigenvectors, even the original vector is
outside each finite span of its resolvent vectors. -/
theorem outside (h : ∀ a : F, ∀ w : V, T w = a • w → w = 0)
    (hx : x ≠ 0) (hv : ∀ a : F, T (v a) = x + a • v a) (s : Finset F) :
    x ∉ span F (v '' (s : Set F)) := by
  intro hin
  let U := span F (v '' (s : Set F))
  haveI : FiniteDimensional F U := Module.Finite.span_of_finite F (s.finite_toSet.image v)
  haveI : Nontrivial U := nontrivial_iff_ne_bot.mpr fun hU ↦
    hx (show x ∈ (⊥ : Submodule F V) from (hU ▸ (show x ∈ U from hin)))
  have ht : ∀ y ∈ U, T y ∈ U := by
    intro y hy
    induction hy using span_induction with
    | mem z hz =>
      obtain ⟨a,ha,rfl⟩ := hz
      rw [hv]
      exact U.add_mem hin (U.smul_mem _ (subset_span ⟨a,ha,rfl⟩))
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ hu hw => rw [map_add]; exact U.add_mem hu hw
    | smul b _ _ hu => rw [map_smul]; exact U.smul_mem b hu
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (T.restrict ht)
  obtain ⟨w,hw⟩ := ha.exists_hasEigenvector
  exact hw.2 (Subtype.ext (h a w (congrArg Subtype.val hw.apply_eq_smul)))

theorem resolvents (h : ∀ a : F, ∀ w : V, T w = a • w → w = 0)
    (hx : x ≠ 0) (hv : ∀ a : F, T (v a) = x + a • v a) : LinearIndependent F v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    intro f hsum
    have eq : (∑ i ∈ insert b s, f i) • x +
        ∑ i ∈ s, ((i - b) * f i) • v i = 0 := by
      let D : End F V := T - b • (1 : End F V)
      have d (i : F) : D (f i • v i) = f i • x + ((i-b)*f i) • v i := by
        rw [map_smul]
        change f i • (T (v i) - b • v i) = _
        rw [hv,add_sub_assoc,←sub_smul,smul_add,smul_smul,mul_comm (f i)]
      have ht : (∑ i ∈ insert b s, D (f i • v i)) = 0 := by
        rw [←map_sum,hsum,map_zero]
      simp only [d,Finset.sum_add_distrib,←Finset.sum_smul] at ht
      have he : (∑ i ∈ insert b s, ((i-b)*f i) • v i) =
          ∑ i ∈ s, ((i-b)*f i) • v i := by
        rw [Finset.sum_insert hb,sub_self,zero_mul,zero_smul,zero_add]
      rwa [he] at ht
    have hz : (∑ i ∈ insert b s, f i) = 0 := by
      apply Classical.byContradiction; intro hn
      let U := span F (v '' (s : Set F))
      apply outside h hx hv s
      apply (U.smul_mem_iff hn).mp
      rw [eq_neg_of_add_eq_zero_left eq]
      exact U.neg_mem (U.sum_mem fun i hi ↦ U.smul_mem _ (subset_span ⟨i,hi,rfl⟩))
    rw [hz,zero_smul,zero_add] at eq
    have hall (i) (hi : i ∈ s) : f i = 0 := by
      have he := ih (fun i ↦ (i-b)*f i) eq i hi
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (ne_of_mem_of_not_mem hi hb))
    rw [Finset.sum_insert hb,Finset.sum_eq_zero hall,add_zero] at hz
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hz
    exact hall _ hi

/-- Schur's lemma without a finite-dimensionality condition on the
ambient space. It is enough to test invariant subspaces for operators
commuting with T. -/
theorem scalar (T : End F V) (small : Small F V)
    (simple : ∀ U : Submodule F V,
      (∀ A : End F V, Commute T A → ∀ x ∈ U, A x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ a : F, T = a • (1 : End F V) := by
  classical
  apply Classical.byContradiction; intro hn
  let D (a : F) := T - a • (1 : End F V)
  have nz (a) : D a ≠ 0 := fun h ↦ hn ⟨a,sub_eq_zero.mp h⟩
  have exchange (a : F) (A : End F V) (h : Commute T A) (x : V) :
      D a (A x) = A (D a x) := by
    change T (A x) - a • A x = A (T x - a • x)
    rw [map_sub,map_smul]
    exact congrArg (fun y ↦ y - a • A x) (DFunLike.congr_fun h.eq x)
  have inj (a : F) : LinearMap.ker (D a) = ⊥ := by
    apply Or.resolve_right (simple _ ?_) (fun h ↦ nz a (LinearMap.ker_eq_top.mp h))
    intro A h x hx
    rw [LinearMap.mem_ker,exchange a A h,LinearMap.mem_ker.mp hx,map_zero]
  have onto (a : F) : Function.Surjective (D a) := by
    apply LinearMap.range_eq_top.mp
    apply Or.resolve_left (simple _ ?_) (fun h ↦ nz a (LinearMap.range_eq_bot.mp h))
    rintro A h _ ⟨y,rfl⟩
    exact ⟨A y, exchange a A h y⟩
  obtain ⟨x,hx⟩ : ∃ x : V, x ≠ 0 := by
    apply Classical.byContradiction; intro h
    apply nz 0
    apply LinearMap.ext; intro y
    exact of_not_not fun hh ↦ h ⟨D 0 y,hh⟩
  choose v hv using fun a ↦ onto a x
  apply small v
  apply resolvents (T:=T) _ hx
  · intro a; exact sub_eq_iff_eq_add.mp (hv a)
  intro a w hw
  have hw' : w ∈ LinearMap.ker (D a) := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hw)
  rwa [inj,Submodule.mem_bot] at hw'

end BUFM.PositiveBG.CountableSchur
end

end


-- VectorTorus
section




/-! # Compact vector quotients and the normalized measure on them -/
noncomputable section
namespace BUFM.VectorQuotient
open MeasureTheory TopologicalSpace
universe u
set_option maxHeartbeats 1400000
variable {K A I : Type u} [AddCommGroup K] [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] (d : K →+ A)

def diagonal (I : Type u) : (I → K) →+ (I → A) where
  toFun x i := d (x i)
  map_add' _ _ := funext fun _ ↦ map_add d _ _
  map_zero' := funext fun _ ↦ map_zero d

abbrev Space (I : Type u) := (I → A) ⧸ (diagonal d I).range

def project (x : I → A) : Space d I := QuotientAddGroup.mk x

theorem equal_iff (x y : I → A) :
    project d x = project d y ↔ ∃ t : I → K, diagonal d I t + x = y := by
  rw [project,project,QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨-u,?_⟩
    rw [map_neg,hu,neg_sub,sub_add_cancel]
  · rintro ⟨t,ht⟩
    refine ⟨-t,?_⟩
    rw [map_neg,← ht,← neg_sub,add_sub_cancel_right]

theorem compact {B : Set A} (hb : IsCompact B) (h : ∀ x, ∃ k, x + d k ∈ B)
    (I : Type u) : CompactSpace (Space d I) := by
  let C := Set.univ.pi (fun _ : I ↦ B)
  have he : project d '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
    choose t ht using fun i ↦ h (x i)
    refine ⟨x + diagonal d I t, fun i _ ↦ ht i,Eq.symm ?_⟩
    exact (equal_iff d _ _).mpr ⟨t,add_comm _ _⟩
  have hc : IsCompact C := isCompact_univ_pi fun _ ↦ hb
  have hp : Continuous (project d : (I → A) → _) := QuotientAddGroup.continuous_mk
  exact isCompact_univ_iff.mp (he ▸ hc.image hp : IsCompact Set.univ)

theorem separated (hc : IsClosed (d.range : Set A)) (I : Type u) :
    T2Space (Space d I) := by
  have hi : ((diagonal d I).range : Set (I → A)) =
      ⋂ i : I, (fun x : I → A ↦ x i) ⁻¹' (d.range : Set A) := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨t,rfl⟩ i
      exact ⟨t i,rfl⟩
    intro h
    choose a ha using fun i ↦ show ∃ k, d k = x i from h i
    exact ⟨a,funext ha⟩
  haveI : IsClosed ((diagonal d I).range : Set (I → A)) :=
    hi.symm ▸ isClosed_iInter (fun i ↦ hc.preimage (continuous_apply i))
  infer_instance

theorem descend (f : (I → A) → ℂ) (hf : Continuous f)
    (h : ∀ t x, f (diagonal d I t + x) = f x) :
    ∃ F : Space d I → ℂ, Continuous F ∧ ∀ x, F (project d x) = f x := by
  obtain ⟨r,hr⟩ := (show Function.Surjective (project d : (I → A) → _) from
    QuotientAddGroup.mk_surjective).hasRightInverse
  have he (x : I → A) : f (r (project d x)) = f x := by
    obtain ⟨t,ht⟩ := (equal_iff d x _).mp (hr (project d x)).symm
    rw [← ht,h]
  refine ⟨fun y ↦ f (r y),?_,he⟩
  apply (QuotientAddGroup.isQuotientMap_mk (diagonal d I).range).continuous_iff.mpr
  exact (funext he : (fun y ↦ f (r y)) ∘ project d = f).symm ▸ hf

variable (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def whole : PositiveCompacts G := ⟨⟨Set.univ,isCompact_univ⟩,by
  rw [interior_univ]; exact Set.univ_nonempty⟩

def probability : Measure G := Measure.haarMeasure (whole G)

theorem prob : IsProbabilityMeasure (probability G) :=
  ⟨Measure.haarMeasure_self (K₀:=whole G)⟩

theorem invariant : (probability G).IsMulLeftInvariant := by
  unfold probability
  infer_instance

end BUFM.VectorQuotient
end

end


-- TorusPairing
section




/-! # A perfect scalar test and its compact vector quotients -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open MeasureTheory Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}

structure Data (K A : Type u) [Field K] [CommRing A] [TopologicalSpace A] where
  ι : K →+* A
  box : ∃ B : Set A, IsCompact B ∧ ∀ x, ∃ k, x + ι k ∈ B
  closed : IsClosed (Set.range ι)
  χ : A → ℂ
  cont : Continuous χ
  one : ∀ k, χ (ι k) = 1
  add : ∀ x y, χ (x+y) = χ x * χ y
  unit : ∀ x, ‖χ x‖ = 1
  separates : ∀ x, (∀ a, χ (ι a * x) = 1) → ∃ b, ι b = x

namespace Data
variable (D : Data K A)

theorem zero : D.χ 0 = 1 := by simpa using D.one 0

theorem nz (x : A) : D.χ x ≠ 0 :=
  norm_pos_iff.mp (by rw [D.unit]; exact one_pos)

theorem neg (x : A) : D.χ (-x) = (D.χ x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← D.add,neg_add_cancel,D.zero]

abbrev embedded (t : I → K) : I → A := fun i ↦ D.ι (t i)

abbrev Torus (I : Type u) := VectorQuotient.Space D.ι.toAddMonoidHom I

instance compact (I : Type u) : CompactSpace (D.Torus I) := by
  obtain ⟨B,hB,he⟩ := D.box
  exact VectorQuotient.compact _ hB he I

instance separated (I : Type u) : T2Space (D.Torus I) :=
  VectorQuotient.separated D.ι.toAddMonoidHom D.closed I

instance measurable (I : Type u) : MeasurableSpace (D.Torus I) := borel _
instance borelSpace (I : Type u) : BorelSpace (D.Torus I) := ⟨rfl⟩

def mass (I : Type u) : Measure (D.Torus I) :=
  Measure.addHaarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by
    rw [interior_univ]; exact Set.univ_nonempty⟩ : TopologicalSpace.PositiveCompacts (D.Torus I))

instance prob (I : Type u) : IsProbabilityMeasure (D.mass I) := by
  unfold mass
  exact ⟨Measure.addHaarMeasure_self⟩

instance haar (I : Type u) : (D.mass I).IsAddHaarMeasure := by
  unfold mass
  infer_instance

def q (x : I → A) : D.Torus I := QuotientAddGroup.mk x

theorem qcont (I : Type u) : Continuous (D.q (I:=I)) := QuotientAddGroup.continuous_mk
theorem qopen (I : Type u) : IsOpenMap (D.q (I:=I)) := QuotientAddGroup.isOpenMap_coe
theorem qonto (I : Type u) : Function.Surjective (D.q (I:=I)) := QuotientAddGroup.mk_surjective

theorem qadd (x y : I → A) : D.q (x+y) = D.q x + D.q y := QuotientAddGroup.mk_add _ _ _

theorem qeq (x y : I → A) : D.q x = D.q y ↔ ∃ t, D.embedded t + x = y :=
  VectorQuotient.equal_iff _ x y

def rep (u : D.Torus I) : I → A := (D.qonto I u).choose
theorem section_eq (u : D.Torus I) : D.q (D.rep u) = u := (D.qonto I u).choose_spec

def Periodic (f : (I → A) → ℂ) : Prop := ∀ t x, f (D.embedded t + x) = f x
variable {D}

theorem Periodic.eval {f : (I → A) → ℂ} (h : D.Periodic f) (x : I → A) :
    f (D.rep (D.q x)) = f x := by
  obtain ⟨t,ht⟩ := (D.qeq _ _).mp (D.section_eq (D.q x)).symm
  rw [← ht,h t]

theorem Periodic.descend {f : (I → A) → ℂ} (h : D.Periodic f) (hf : Continuous f) :
    Continuous fun t ↦ f (D.rep t) := by
  apply ((D.qopen I).isQuotientMap (D.qcont I) (D.qonto I)).continuous_iff.mpr
  simp only [Function.comp_def,h.eval]
  exact hf

end Data

end BUFM.Fourier
end

end


-- PeriodicAverages
section


/-! # Parameterized Haar averages of continuous periodic functions -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open MeasureTheory Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}
namespace Data
variable (D : Data K A)

def avg (f : (I → A) → ℂ) : ℂ := ∫ t, f (D.rep t) ∂D.mass I

theorem avg_const (c : ℂ) : D.avg (I:=I) (fun _ ↦ c) = c := by
  simp [avg]

theorem avg_factor (c : ℂ) (f : (I → A) → ℂ) :
    D.avg (fun x ↦ c * f x) = c * D.avg f :=
  integral_const_mul _ _

theorem avg_congr {f g : (I → A) → ℂ} (h : ∀ x, f x = g x) : D.avg f = D.avg g :=
  congrArg D.avg (funext h)

variable {D}

theorem Periodic.translate {f : (I → A) → ℂ} (h : D.Periodic f) (v : I → A) :
    D.avg (fun x ↦ f (v+x)) = D.avg f := by
  have e (u : D.Torus I) : f (v + D.rep u) = f (D.rep (D.q v + u)) := by
    rw [← h.eval (v+D.rep u),D.qadd,D.section_eq]
  unfold avg
  simp only [e]
  exact integral_add_left_eq_self (fun u ↦ f (D.rep u)) (D.q v)

theorem Periodic.param {X : Type v} [TopologicalSpace X]
    {f : X → (I → A) → ℂ} (hp : ∀ x, D.Periodic (f x))
    (hc : Continuous f.uncurry) :
    Continuous (fun p : X × D.Torus I ↦ f p.1 (D.rep p.2)) := by
  apply ((show IsOpenMap (id : X → X) from (Homeomorph.refl X).isOpenMap).prodMap (D.qopen I) |>.isQuotientMap
    (continuous_id.prodMap (D.qcont I)) (Function.surjective_id.prodMap (D.qonto I))).continuous_iff.mpr
  convert hc using 1
  funext p
  exact (hp p.1).eval p.2

theorem Periodic.average {X : Type v} [TopologicalSpace X]
    {f : X → (I → A) → ℂ} (hp : ∀ x, D.Periodic (f x))
    (hc : Continuous f.uncurry) : Continuous (fun x ↦ D.avg (f x)) := by
  apply continuous_iff_continuousOn_univ.mpr
  exact continuousOn_integral_of_compact_support (μ:=D.mass I) (k:=Set.univ)
    (f:=fun x t ↦ f x (D.rep t)) isCompact_univ
    (param hp hc).continuousOn (fun _ y _ hy ↦ (hy (Set.mem_univ y)).elim)

theorem Periodic.swap {f : (I → A) → (J → A) → ℂ}
    (hi : ∀ y, D.Periodic (fun x ↦ f x y)) (hj : ∀ x, D.Periodic (f x))
    (hc : Continuous f.uncurry) :
    D.avg (fun x ↦ D.avg (f x)) = D.avg (fun y ↦ D.avg (fun x ↦ f x y)) := by
  refine integral_integral_swap_of_hasCompactSupport
    (f:=fun x y ↦ f (D.rep x) (D.rep y)) ?_ (HasCompactSupport.of_compactSpace _)
  apply ((D.qopen I).prodMap (D.qopen J) |>.isQuotientMap
    ((D.qcont I).prodMap (D.qcont J)) ((D.qonto I).prodMap (D.qonto J))).continuous_iff.mpr
  change Continuous fun p : (I → A) × (J → A) ↦ f (D.rep (D.q p.1)) (D.rep (D.q p.2))
  convert hc using 1
  funext p
  exact ((hi _).eval p.1).trans ((hj _).eval p.2)

end Data
end BUFM.Fourier
end

end


-- RationalSubstitution
section


/-! # Substitution by a surjection preserving the period lattice -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open MeasureTheory Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}
namespace Data
variable (D : Data K A)

variable {D}

theorem Periodic.change {f : (J → A) → ℂ} (hp : D.Periodic f) (hc : Continuous f)
    (P : (I → A) → (J → A)) (hP : Continuous P) (hs : Function.Surjective P)
    (ha : ∀ x y, P (x+y) = P x + P y)
    (hr : ∀ s, ∃ t, P (D.embedded s) = D.embedded t) :
    D.avg (fun x ↦ f (P x)) = D.avg f := by
  let H := fun (x : I → A) (y : J → A) ↦ f (P x + y)
  have hi (y) : D.Periodic (fun x ↦ H x y) := by
    intro s x
    obtain ⟨t,ht⟩ := hr s
    dsimp only [H]
    rw [ha,ht,add_assoc,hp t]
  have hj (x) : D.Periodic (H x) := by
    intro s y
    unfold H
    rw [add_left_comm,hp s]
  have h := Periodic.swap hi hj (hc.comp ((hP.comp continuous_fst).add continuous_snd))
  have hl (x) : D.avg (H x) = D.avg f := hp.translate _
  have he : (fun y ↦ D.avg (fun x ↦ H x y)) = fun _ : J → A ↦ D.avg (fun x ↦ f (P x)) := by
    funext y
    obtain ⟨v,rfl⟩ := hs y
    have h₀ := hi 0
    simp only [H,add_zero] at h₀
    exact (D.avg_congr (fun x ↦ congrArg f ((add_comm (P x) (P v)).trans (ha v x).symm))).trans
      (h₀.translate v)
  rw [he,D.avg_const] at h
  exact h.symm.trans ((D.avg_congr hl).trans (D.avg_const _))

theorem Periodic.bounded {f : (I → A) → ℂ} (hp : D.Periodic f) (hc : Continuous f)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) : ‖D.avg f‖ ≤ B := by
  unfold avg
  have h := norm_integral_le_of_norm_le_const (μ:=D.mass I)
    (f:=fun t ↦ f (D.rep t)) (Filter.Eventually.of_forall (fun t ↦ hb _))
  simpa using h

theorem avg_add {f g : (I → A) → ℂ} (hf : D.Periodic f) (hg : D.Periodic g)
    (cf : Continuous f) (cg : Continuous g) : D.avg (f+g) = D.avg f + D.avg g :=
  integral_add ((hf.descend cf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.descend cg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end Data
end BUFM.Fourier
end

end


-- AdditiveFlows
section


/-! # Weighted averaging along an additive family of translations -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open MeasureTheory Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
namespace Data
variable {D : Data K A}

/-- An additive group in a rational coordinate chart. The coordinates may
be redundant. A constant character gives the unweighted average. -/
structure Flow (D : Data K A) (I G : Type u) [Group G] [TopologicalSpace G] where
  u : (I → A) → G
  θ : (I → A) → ℂ
  cont : Continuous u
  cθ : Continuous θ
  add : ∀ v w, u (v+w) = u v * u w
  zero : u 0 = 1
  mult : ∀ v w, θ (v+w) = θ v * θ w
  trivial : ∀ t, θ (D.embedded t) = 1
  nz : ∀ v, θ v ≠ 0

namespace Flow
variable (P : D.Flow I G) (f : G → ℂ)

def Allowed : Prop :=
  Continuous f ∧ ∀ t g, f (P.u (D.embedded t) * g) = f g

def Fixed : Prop := ∀ v g, f (P.u v * g) * P.θ v = f g

def apply (g : G) := D.avg (fun x ↦ f (P.u x * g) * P.θ x)

variable {P f}

theorem Allowed.period (h : P.Allowed f) (g : G) :
    D.Periodic (fun x ↦ f (P.u x * g) * P.θ x) := by
  intro t x
  dsimp only
  rw [P.add,P.mult,P.trivial,one_mul,mul_assoc,h.2]

theorem Allowed.continuous (h : P.Allowed f) : Continuous (P.apply f) := by
  apply Periodic.average (D:=D) (f:=fun g x ↦ f (P.u x * g) * P.θ x) h.period
  exact (h.1.comp ((P.cont.comp continuous_snd).mul continuous_fst)).mul
    (P.cθ.comp continuous_snd)

theorem Allowed.fixed (h : P.Allowed f) : P.Fixed (P.apply f) := by
  intro v g
  have he := (h.period g).translate v
  unfold Flow.apply
  rw [mul_comm,← D.avg_factor,← he]
  apply D.avg_congr
  intro x
  rw [add_comm v,P.add,P.mult,mul_assoc]
  ring

theorem Fixed.apply (h : P.Fixed f) : P.apply f = f := by
  funext g
  exact (D.avg_congr (fun x ↦ h x g)).trans (D.avg_const _)

theorem Fixed.rational (h : P.Fixed f) (t : I → K) (g : G) :
    f (P.u (D.embedded t) * g) = f g := by
  simpa only [P.trivial,mul_one] using h (D.embedded t) g

theorem commute {Q : D.Flow J G} (h : P.Allowed f) (k : Q.Allowed f)
    (hc : ∀ x y g, f (P.u x * (Q.u y * g)) = f (Q.u y * (P.u x * g))) :
    P.apply (Q.apply f) = Q.apply (P.apply f) := by
  funext g
  let H := fun (x : I → A) (y : J → A) ↦ f (P.u x * (Q.u y * g)) * P.θ x * Q.θ y
  have hi (y) : D.Periodic (fun x ↦ H x y) := by
    intro t x
    exact congrArg (· * Q.θ y) (h.period (Q.u y * g) t x)
  have hj (x) : D.Periodic (H x) := by
    intro t y
    unfold H
    rw [hc,hc x y,Q.add,Q.mult,Q.trivial,one_mul,mul_assoc (Q.u _),k.2]
  have ht : Continuous H.uncurry :=
    ((h.1.comp ((P.cont.comp continuous_fst).mul
      ((Q.cont.comp continuous_snd).mul continuous_const))).mul
        (P.cθ.comp continuous_fst)).mul (Q.cθ.comp continuous_snd)
  refine Eq.trans ?_ ((Periodic.swap hi hj ht).trans ?_)
  · apply D.avg_congr
    intro x
    rw [mul_comm,Flow.apply,← D.avg_factor]
    apply D.avg_congr
    intro y
    unfold H
    rw [hc]
    ring
  · apply D.avg_congr
    intro y
    rw [mul_comm _ (Q.θ y),Flow.apply,← D.avg_factor]
    apply D.avg_congr
    intro x
    exact mul_comm _ _

end Flow

end Data
end BUFM.Fourier
end

end


-- FlowProducts
section


/-! # Factoring and absorbing compatible projections -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open MeasureTheory Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
namespace Data
variable {D : Data K A}

namespace Flow
variable {L : Type u} {P : D.Flow I G} {Q : D.Flow J G} {R : D.Flow L G} {f : G → ℂ}

def Included (P : D.Flow I G) (Q : D.Flow J G) : Prop :=
  ∀ x, ∃ y, Q.u y = P.u x ∧ Q.θ y = P.θ x

theorem comm (h : P.Included Q) (x y) : P.u x * Q.u y = Q.u y * P.u x := by
  obtain ⟨v,hv,_⟩ := h x
  rw [← hv,← Q.add,add_comm,Q.add]

theorem Fixed.restrict (h : Q.Fixed f) (k : P.Included Q) : P.Fixed f := by
  intro x g
  obtain ⟨y,hy,he⟩ := k x
  rw [← hy,← he,h]

theorem absorb (hq : Q.Allowed f) (hp : P.Allowed f) (k : P.Included Q) :
    Q.apply (P.apply f) = Q.apply f := by
  rw [commute hq hp (fun x y g ↦ by rw [← mul_assoc,← mul_assoc,comm k])]
  exact (hq.fixed.restrict k).apply

theorem preserve {g : G} {a : ℂ} (e : ∀ t, P.u t * g = g * P.u t)
    (h : ∀ z, f (g*z) * a = f z) (y : G) :
    P.apply f (g*y) * a = P.apply f y := by
  unfold apply
  rw [mul_comm,← D.avg_factor]
  apply D.avg_congr
  intro x
  rw [← mul_assoc (P.u x),e,mul_assoc g,← mul_assoc a,mul_comm a,h]

theorem preserve_allowed (h : P.Allowed f) (k : Q.Allowed f)
    (e : ∀ x y, P.u x * Q.u y = Q.u y * P.u x) : Q.Allowed (P.apply f) := by
  refine ⟨h.continuous,fun t g ↦ ?_⟩
  simpa only [mul_one] using preserve (f:=f) (a:=1) (fun x ↦ e x (D.embedded t))
    (fun z ↦ (mul_one _).trans (k.2 _ z)) g

theorem commute_inside (a : P.Included R) (b : Q.Included R) (x y) :
    P.u x * Q.u y = Q.u y * P.u x := by
  obtain ⟨z,hz,_⟩ := b y
  rw [← hz,comm a]

theorem split (hp : P.Allowed f) (hq : Q.Allowed f) (hr : R.Allowed f)
    (a : P.Included R) (b : Q.Included R)
    (e : ∀ z, ∃ x y, R.u z = P.u x * Q.u y ∧ R.θ z = P.θ x * Q.θ y) :
    P.apply (Q.apply f) = R.apply f := by
  have h₁ := preserve_allowed hq hp (commute_inside b a)
  have h₂ := preserve_allowed hq hr (comm b)
  have hr' : R.Fixed (P.apply (Q.apply f)) := by
    intro z g
    obtain ⟨x,y,hxy,he⟩ := e z
    rw [hxy,he,mul_assoc,← mul_assoc,h₁.fixed]
    exact preserve (fun t ↦ commute_inside a b t y) (hq.fixed y) g
  rw [← hr'.apply,absorb h₂ h₁ a,absorb hr hq b]

end Flow

end Data
end BUFM.Fourier
end

end


-- OrbitAverages
section


/-! # Averaging over a second compact quotient -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open MeasureTheory Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}
namespace Data
variable (D : Data K A)

open MeasureTheory Topology
variable {D} {Y : Type w} [TopologicalSpace Y]
    {X : Type v} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The parameter space Y need not be compact. Only X and the torus
enter Fubini. Joint continuity is tested before passing to either quotient. -/
theorem orbit_mean {π : Y → X} (hπ : IsQuotientMap π) {F : X → (I → A) → ℂ}
    (hp : ∀ y, D.Periodic (F (π y)))
    (hc : Continuous (fun p : Y × (I → A) ↦ F (π p.1) p.2))
    (hz : ∀ x, (∫ z, F z x ∂μ) = 0) :
    Continuous (fun z ↦ D.avg (F z)) ∧ (∫ z, D.avg (F z) ∂μ) = 0 := by
  let T := fun z (a : D.Torus I) ↦ F z (D.rep a)
  have ht : Continuous T.uncurry :=
    hπ.continuous_lift_prod_left
      (Periodic.param (f:=fun y ↦ F (π y)) hp hc)
  constructor
  · apply continuous_iff_continuousOn_univ.mpr
    exact continuousOn_integral_of_compact_support (μ:=D.mass I) (f:=T) isCompact_univ
      ht.continuousOn (fun _ x _ h ↦ (h (Set.mem_univ x)).elim)
  · have he := integral_integral_swap_of_hasCompactSupport (μ:=μ) (ν:=D.mass I)
      (f:=T) ht (HasCompactSupport.of_compactSpace _)
    exact he.trans (by simp only [T,hz,integral_zero])

end Data
end BUFM.Fourier
end

end


-- CompactBoxes
section



/-! # Factored compact open subgroups in a neighbourhood of the identity -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Filter Topology
universe u

variable {I X : Type u} [Group X] [TopologicalSpace X] {Y : I → Type u}
    [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, NonarchimedeanGroup (Y i)]

theorem compact_boxes (K : ∀ i, Subgroup (Y i))
    (ho : ∀ i, IsOpen (K i : Set (Y i))) (hk : ∀ i, IsCompact (K i : Set (Y i)))
    (p : ∀ i, X →* Y i) (assemble : (∀ i, K i) → X) (hc : Continuous assemble)
    (compatible : ∀ (x : X) (h : ∀ i, p i x ∈ K i),
      assemble (fun i ↦ ⟨p i x,h i⟩) = x) (U : Set X) (hu : U ∈ 𝓝 1) :
    ∃ L : ∀ i, Subgroup (Y i), (∀ i, IsOpen (L i : Set (Y i))) ∧
      (∀ i, IsCompact (L i : Set (Y i))) ∧ (∀ᶠ i in cofinite, L i = K i) ∧
      ∀ x, (∀ i, p i x ∈ L i) → x ∈ U := by
  classical
  have h1 : assemble 1 = 1 := by
    have h := compatible 1 (fun i ↦ by rw [map_one]; exact (K i).one_mem)
    refine Eq.trans (congrArg assemble ?_) h
    funext i; exact Subtype.ext (map_one (p i)).symm
  have hm : assemble ⁻¹' U ∈ 𝓝 1 := (hc.tendsto 1) (by rwa [h1])
  rw [nhds_pi,Filter.mem_pi'] at hm
  obtain ⟨s,t,ht,hs⟩ := hm
  have hn (i : I) : Subtype.val '' t i ∈ 𝓝 (1 : Y i) :=
    (ho i).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr (ht i)
  choose V hv using fun i ↦ NonarchimedeanGroup.is_nonarchimedean _ (hn i)
  let L i := if i ∈ s then K i ⊓ (V i).toSubgroup else K i
  have hle (i) : L i ≤ K i := by dsimp only [L]; split <;> simp
  refine ⟨L,?_,?_,?_,?_⟩
  · intro i
    unfold L
    split
    · exact (ho i).inter (V i).isOpen
    exact ho i
  · intro i
    unfold L
    split
    · exact (hk i).inter_right (V i).isClosed
    exact hk i
  · apply eventually_cofinite.mpr
    exact s.finite_toSet.subset (fun i h ↦ by
      change L i ≠ K i at h
      by_contra he
      exact h (if_neg he))
  intro x hx
  let g (i : I) : K i := ⟨p i x,hle i (hx i)⟩
  have hg : g ∈ (s : Set I).pi t := by
    intro i hi
    have hi' := hx i
    rw [show L i = K i ⊓ (V i).toSubgroup from if_pos hi] at hi'
    obtain ⟨a,ha,he⟩ := hv i hi'.2
    rwa [← show a = g i from Subtype.ext he]
  have hh : assemble g ∈ U := hs hg
  rwa [show assemble g = x from compatible x _] at hh
end BUFM.PositiveBG.FormTests
end

end


-- SeparatingCharacters
section



/-! # Density of the span of a separating group of characters -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}

variable {X : Type v} [TopologicalSpace X] {B : Type w}

inductive Poly (e : B → C(X,ℂ)) : C(X,ℂ) → Prop
  | atom (b : B) : Poly e (e b)
  | scalar (a : ℂ) (f : C(X,ℂ)) (h : Poly e f) : Poly e (a • f)
  | sum (f g : C(X,ℂ)) (h : Poly e f) (k : Poly e g) : Poly e (f + g)

structure Characters (e : B → C(X,ℂ)) : Prop where
  one : ∃ b, e b = 1
  prod : ∀ b c, ∃ a, e a = e b * e c
  dual : ∀ b, ∃ c, e c = star (e b)
  separates : ∀ x y, x ≠ y → ∃ b, e b x ≠ e b y

namespace Characters
variable {e : B → C(X,ℂ)} (E : Characters e) {f g : C(X,ℂ)}
include E

theorem times (h : Poly e f) (k : Poly e g) : Poly e (f * g) := by
  induction h with
  | atom b =>
    induction k with
    | atom c =>
      obtain ⟨a,ha⟩ := E.prod b c
      rw [← ha]
      exact .atom a
    | scalar a x _ ih => rw [mul_smul_comm]; exact .scalar a _ ih
    | sum x y _ _ hx hy => rw [mul_add]; exact .sum _ _ hx hy
  | scalar a x _ ih => rw [smul_mul_assoc]; exact .scalar a _ ih
  | sum x y _ _ hx hy => rw [add_mul]; exact .sum _ _ hx hy

theorem conjugate (h : Poly e f) : Poly e (star f) := by
  induction h with
  | atom b =>
    obtain ⟨a,ha⟩ := E.dual b
    rw [← ha]
    exact .atom a
  | scalar a x _ ih => rw [star_smul]; exact .scalar _ _ ih
  | sum x y _ _ hx hy => rw [star_add]; exact .sum _ _ hx hy

theorem scalar (a : ℂ) : Poly e (algebraMap ℂ C(X,ℂ) a) := by
  obtain ⟨b,hb⟩ := E.one
  rw [Algebra.algebraMap_eq_smul_one,← hb]
  exact .scalar _ _ (.atom b)

def algebra (E : Characters e) : StarSubalgebra ℂ C(X,ℂ) where
  carrier := {f | Poly e f}
  algebraMap_mem' := E.scalar
  zero_mem' := by simpa only [map_zero] using E.scalar 0
  one_mem' := by simpa only [map_one] using E.scalar 1
  mul_mem' := E.times
  add_mem' := .sum _ _
  star_mem' := E.conjugate

variable [CompactSpace X]

theorem dense : Dense {f | Poly e f} := by
  have h : E.algebra.toSubalgebra.SeparatesPoints := by
    intro x y hxy
    obtain ⟨b,hb⟩ := E.separates x y hxy
    exact ⟨_,⟨e b,Poly.atom b,rfl⟩,hb⟩
  intro f
  change f ∈ closure (E.algebra : Set C(X,ℂ))
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints E.algebra h]
  exact StarSubalgebra.mem_top

end Characters

end BUFM.Fourier
end

end
