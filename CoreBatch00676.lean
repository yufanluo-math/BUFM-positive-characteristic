import ExponentialTail
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.LinearCombination
import CoreBatch00667
import CoreBatch00668
import CoreBatch00660
import CoreBatch00621
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


-- AnalyticRoot
section



/-! # Analytic scalar square roots near the positive real ray -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000

def root (z : ℂ) := z ^ ((2:ℂ)⁻¹)

theorem root_sq (z : ℂ) : (root z)^2 = z := by
  simpa [root] using Complex.cpow_nat_inv_pow z (n:=2) (by decide)

theorem root_one : root 1 = 1 := Complex.one_cpow _

theorem root_ne {z : ℂ} (h : z ≠ 0) : root z ≠ 0 := by
  intro e
  apply h
  rw [← root_sq z,e]
  norm_num

theorem root_smooth {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℂ 1 root z := by
  have h : z ≠ 0 := fun e ↦ Complex.zero_not_mem_slitPlane (e ▸ hz)
  have H : ContDiffAt ℂ 1 (fun t : ℂ ↦ Complex.exp (Complex.log t * (2:ℂ)⁻¹)) z :=
    Complex.contDiff_exp.contDiffAt.comp z ((Complex.contDiffAt_log hz).mul contDiffAt_const)
  apply H.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds (x:=z) h] with t ht
  exact Complex.cpow_def_of_ne_zero ht _

theorem plus_ne (z : ℂ) : 1 + root z ≠ 0 := by
  intro h
  have e : root z = -1 := by rw [eq_neg_iff_add_eq_zero,add_comm];exact h
  have he : z = 1 := by rw [← root_sq z,e];norm_num
  rw [he,root_one] at h
  norm_num at h

def scalar (z : ℂ) := root (2 * tail z)

theorem scalar_zero : scalar 0 = 1 := by simp [scalar,tail_zero,root_one]

theorem scalar_smooth : ContDiffAt ℂ 1 scalar 0 := by
  have h : 2 * tail 0 ∈ Complex.slitPlane := by simp [tail_zero]
  exact (root_smooth h).comp 0 (contDiffAt_const.mul tail_smooth)

theorem expanded (z : ℂ) : (scalar z * z)^2 = 2 * (Complex.exp z - 1 - z) := by
  rw [scalar,mul_pow,root_sq,expansion]
  ring


end BUFM.Singular.Pencil.LogChart
end

end


-- CoordinateJets
section




/-! # First derivatives of the two logarithmic coordinate changes -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
variable {D : Type u} [Fintype D]

def Jet (f l : (D → ℂ) → ℂ) : Prop :=
  ∃ L : (D → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt f L 0 ∧ ∀ v, L v = l v

namespace Jet
variable {f g l k : (D → ℂ) → ℂ}

theorem coord (i : D) : Jet (fun v ↦ v i) (fun v ↦ v i) :=
  ⟨_,hasStrictFDerivAt_apply i _,fun _ ↦ rfl⟩

theorem add (a : Jet f l) (b : Jet g k) :
    Jet (fun v ↦ f v + g v) (fun v ↦ l v + k v) := by
  obtain ⟨_,h₁,e₁⟩ := a
  obtain ⟨_,h₂,e₂⟩ := b
  exact ⟨_,h₁.add h₂,fun v ↦ by rw [ContinuousLinearMap.add_apply,e₁,e₂]⟩

theorem factor (a : Jet f l) (h : f 0 = 0) (hg : ContDiffAt ℂ 1 g 0) :
    Jet (fun v ↦ g v * f v) (fun v ↦ g 0 * l v) := by
  obtain ⟨L,d,e⟩ := a
  refine ⟨_,(hg.hasStrictFDerivAt le_rfl).mul d,fun v ↦ ?_⟩
  simp [h,e]

theorem left (a : Jet f l) (c : ℂ) : Jet (fun v ↦ c * f v) (fun v ↦ c * l v) := by
  obtain ⟨L,d,e⟩ := a
  refine ⟨_,d.const_mul c,fun v ↦ ?_⟩
  simp [e]

theorem exponential (a : Jet f l) (h : f 0 = 0) : Jet (fun v ↦ Complex.exp (f v)) l := by
  obtain ⟨L,d,e⟩ := a
  refine ⟨_,(Complex.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt _ d,fun v ↦ ?_⟩
  simp [h,e]

theorem total : Jet (fun v : D → ℂ ↦ ∑ i, v i) (fun v ↦ ∑ i, v i) := by
  refine ⟨_,HasStrictFDerivAt.sum (u:=Finset.univ) (A:=fun i (v : D → ℂ) ↦ v i)
    (A':=fun i ↦ ContinuousLinearMap.proj i) (fun i _ ↦ hasStrictFDerivAt_apply i _),?_⟩
  intro v
  simp [ContinuousLinearMap.sum_apply]

theorem rewrite (a : Jet f l) (h : ∀ v, l v = k v) : Jet f k := (funext h) ▸ a

end Jet

end BUFM.Singular.Pencil.LogChart
end

end


-- QuadraticCorrection
section


/-! # An explicit correction for the missing coordinate of the hyperplane -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
variable {D : Type u} [Fintype D]

def divisor (a : D → ℂ) := 1 + root (1 + ∑ i, (a i)^2)

theorem divisor_nonzero (a : D → ℂ) : divisor a ≠ 0 := plus_ne _

theorem divisor_sq (a : D → ℂ) : divisor a ^ 2 = 2 * divisor a + ∑ i, (a i)^2 := by
  unfold divisor
  rw [add_sq,root_sq]
  ring

theorem correction (a u : D → ℂ) {t : ℂ} (h : ∑ i, a i * u i = t) :
    ∑ i, (u i + a i / divisor a * t)^2 = (∑ i, (u i)^2) + t^2 := by
  let c := t / divisor a
  have ht : t = c * divisor a := (div_mul_cancel₀ _ (divisor_nonzero _)).symm
  have he (i : D) : (u i + a i / divisor a * t)^2 =
      (u i)^2 + 2*c*(a i * u i) + c^2*(a i)^2 := by
    unfold c
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,h]
  rw [ht,mul_pow,divisor_sq]
  ring

def total (v : D → ℂ) := ∑ i, v i

def ratio (v : D → ℂ) (i : D) := scalar (-total v) / scalar (v i)

def adjusted (v : D → ℂ) (i : D) :=
  scalar (v i) * v i + (ratio v i / divisor (ratio v) * scalar (-total v)) * total v

theorem adjusted_sq {v : D → ℂ} (h : ∀ i, scalar (v i) ≠ 0) :
    ∑ i, (adjusted v i)^2 =
      2 * ((Complex.exp (-total v) + ∑ i, Complex.exp (v i)) - (↑(Fintype.card D):ℂ) - 1) := by
  have he (i : D) : ratio v i * (scalar (v i) * v i) = scalar (-total v) * v i := by
    rw [ratio,←mul_assoc,div_mul_cancel₀ _ (h i)]
  have hd : ∑ i, ratio v i * (scalar (v i) * v i) = scalar (-total v) * total v := by
    simp_rw [he,←Finset.mul_sum]
    rfl
  have hv : (scalar (-total v) * total v)^2 = 2 * (Complex.exp (-total v) - 1 - -total v) := by
    simpa only [mul_neg,neg_sq] using expanded (-total v)
  unfold adjusted
  simp only [mul_assoc (ratio v _ / _) (scalar _) (total v)]
  rw [correction (ratio v) (fun i ↦ scalar (v i) * v i) hd,hv]
  simp_rw [expanded,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]
  unfold total
  ring


end BUFM.Singular.Pencil.LogChart
end

end


-- JetInverse
section





/-! # A local inverse for a scalar plus a rank-one derivative -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
variable {D : Type u} [Fintype D]

def InvertibleAtZero (F : (D → ℂ) → D → ℂ) : Prop :=
  ∃ e : PartialHomeomorph (D → ℂ) (D → ℂ), (e : (D → ℂ) → D → ℂ) = F ∧ 0 ∈ e.source

theorem local_inverse {F : (D → ℂ) → D → ℂ} {a b : ℂ}
    (ha : a ≠ 0) (hb : 1 + (↑(Fintype.card D):ℂ) * b ≠ 0)
    (h : ∀ i : D, Jet (fun v ↦ F v i) (fun v ↦ a * (v i + b * ∑ j, v j))) :
    InvertibleAtZero F := by
  unfold Jet at h
  choose L hd he using h
  let A := ContinuousLinearMap.pi L
  have d : HasStrictFDerivAt F A 0 :=
    hasStrictFDerivAt_pi.mpr hd
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    have hz (i : D) : v i + b * ∑ j, v j = 0 := by
      have ht := congrFun hv i
      change (L i) v = 0 at ht
      rw [he] at ht
      exact (mul_eq_zero.mp ht).resolve_left ha
    have hc : (1 + (↑(Fintype.card D):ℂ) * b) * ∑ j, v j = 0 := by
      have eq := Finset.sum_eq_zero (s:=Finset.univ) (fun i _ ↦ hz i)
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at eq
      rwa [add_mul,one_mul,mul_assoc]
    have ht := (mul_eq_zero.mp hc).resolve_left hb
    exact funext fun i ↦ by simpa [ht] using hz i
  let e := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have d' : HasStrictFDerivAt F (e : _ →L[ℂ] _) 0 := d
  exact ⟨d'.toPartialHomeomorph F,rfl,d'.mem_toPartialHomeomorph_source⟩


end BUFM.Singular.Pencil.LogChart
end

end


-- QuadraticParameter
section


/-! # Normalization of the quadratic parameter on the logarithmic chart -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
variable {D : Type u} [Fintype D]
variable {m : ℕ} [NeZero m]

def factor (m : ℕ) : ℂ := Complex.I / root (2 * (m:ℂ))

theorem factor_ne (m : ℕ) [NeZero m] : factor m ≠ 0 :=
  div_ne_zero Complex.I_ne_zero (root_ne (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne m))))

theorem factor_sq (m : ℕ) : (factor m)^2 = (-1:ℂ)/(2 * m) := by
  rw [factor,div_pow,Complex.I_sq,root_sq]

def Q (m : ℕ) (v : D → ℂ) (i : D) := factor m * adjusted v i

def average (m : ℕ) (v : D → ℂ) :=
  (Complex.exp (-total v) + ∑ i, Complex.exp (v i)) / (m : ℂ)

theorem transformed (hc : Fintype.card D + 1 = m) {v : D → ℂ}
    (h : ∀ i, scalar (v i) ≠ 0) :
    1 - ∑ i, (Q m v i)^2 = average m v := by
  simp only [Q,mul_pow,← Finset.mul_sum,factor_sq,adjusted_sq h]
  let z := Complex.exp (-total v) + ∑ i, Complex.exp (v i)
  have h₀ : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h₁ : (↑(Fintype.card D) : ℂ) + 1 = m := by exact_mod_cast hc
  change 1 - -1/(2*(m:ℂ)) * (2*(z - _ - 1)) = z / m
  rw [sub_sub,h₁]
  field_simp
  ring

theorem at_zero (m : ℕ) : Q (D:=D) m 0 = 0 := by
  ext1 i
  simp [Q,adjusted,total]

theorem generic :
    ∀ᶠ v : D → ℂ in 𝓝 0, ∀ i, scalar (v i) ≠ 0 := by
  refine eventually_all.mpr (fun i ↦ ?_)
  have h : ContinuousAt (fun v : D → ℂ ↦ scalar (v i)) 0 :=
    scalar_smooth.continuousAt.comp (f:=fun v : D → ℂ ↦ v i) (x:=(0:D → ℂ)) (continuous_apply i).continuousAt
  exact h.eventually_ne (by simp [scalar_zero])


end BUFM.Singular.Pencil.LogChart
end

end


-- LogarithmicRay
section



/-! # The logarithmic parametrization of the affine pencil -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
variable {D : Type u} [Fintype D]
variable {m : ℕ} [NeZero m]

def height (m : ℕ) (u : D → ℂ) :=
  (1 + ∑ i, (u i)^m) / ((m:ℂ) * ∏ i, u i)

def ray (m : ℕ) (v : D → ℂ) (i : D) := Complex.exp ((m:ℂ)⁻¹ * (v i + total v))

theorem ray_zero (m : ℕ) : ray (D:=D) m 0 = (fun _ ↦ 1) := by
  ext1 i
  simp [ray,total]

theorem ray_product (hc : Fintype.card D + 1 = m) (v : D → ℂ) :
    ∏ i, ray m v i = Complex.exp (total v) := by
  unfold ray
  rw [←Complex.exp_sum,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  congr 1
  change (m:ℂ)⁻¹ * (total v + _ * total v) = total v
  rw [←one_add_mul, add_comm (1:ℂ), show (↑(Fintype.card D):ℂ) + 1 = m by exact_mod_cast hc]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)) _

theorem ray_power (v : D → ℂ) (j : D) :
    (ray m v j)^m = Complex.exp (v j) * Complex.exp (total v) := by
  rw [ray,←Complex.exp_nat_mul,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)),
    Complex.exp_add]

theorem height_ray (hc : Fintype.card D + 1 = m) (v : D → ℂ) :
    height m (ray m v) = average m v := by
  unfold height average
  rw [ray_product hc,Complex.exp_neg]
  simp only [ray_power,← Finset.sum_mul]
  have h := Complex.exp_ne_zero (total v)
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp
  exact Or.inl (mul_comm _ _)

theorem ray_inverse : InvertibleAtZero (ray (D:=D) m) := by
  refine local_inverse (b:=1) (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))) ?_ (fun i ↦ ?_)
  · rw [mul_one]
    exact_mod_cast (show 1 + Fintype.card D ≠ 0 by omega)
  · have h := ((Jet.coord i).add Jet.total).left (m:ℂ)⁻¹
    have e := h.exponential (by simp)
    exact e.rewrite (by intro v;rw [one_mul])


end BUFM.Singular.Pencil.LogChart
end

end


-- QuadraticDerivative
section




/-! # The derivative of the explicit quadratic coordinate change -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
variable {D : Type u} [Fintype D]
variable {m : ℕ} [NeZero m]

theorem total_zero : total (0:D → ℂ) = 0 := by simp [total]

theorem ratio_zero (i : D) : ratio 0 i = 1 := by simp [ratio,total_zero,scalar_zero]

theorem sc_smooth (i : D) : ContDiffAt ℂ 1 (fun v : D → ℂ ↦ scalar (v i)) 0 :=
  scalar_smooth.comp 0 (f:=fun v : D → ℂ ↦ v i) (contDiff_apply ℂ ℂ _).contDiffAt

theorem neg_smooth : ContDiffAt ℂ 1 (fun v : D → ℂ ↦ scalar (-total v)) 0 := by
  have h : ContDiffAt ℂ 1 total (0:D → ℂ) :=
    ContDiffAt.sum (f:=fun i (v : D → ℂ) ↦ v i) (fun i _ ↦ (contDiff_apply ℂ ℂ _).contDiffAt)
  have h' : ContDiffAt ℂ 1 scalar (-total (0:D → ℂ)) := by
    rw [total_zero,neg_zero];exact scalar_smooth
  exact h'.comp (f:=fun v : D → ℂ ↦ -total v) 0 h.neg

theorem ratio_smooth (i : D) : ContDiffAt ℂ 1 (fun v ↦ ratio v i) 0 :=
  neg_smooth.div (sc_smooth i) (by simp [scalar_zero])

theorem div_smooth : ContDiffAt ℂ 1 (fun v : D → ℂ ↦ divisor (ratio v)) 0 := by
  have h : ContDiffAt ℂ 1 (fun v : D → ℂ ↦ 1 + ∑ i, (ratio v i)^2) 0 :=
    contDiffAt_const.add (ContDiffAt.sum (f:=fun i (v : D → ℂ) ↦ (ratio v i)^2)
      (fun i _ ↦ (ratio_smooth i).pow _))
  have hh : 1 + ∑ i, (ratio (0:D → ℂ) i)^2 ∈ Complex.slitPlane := by
    simp [ratio_zero,Complex.mem_slitPlane_iff]
    positivity
  exact contDiffAt_const.add ((root_smooth hh).comp (f:=fun v : D → ℂ ↦ 1 + ∑ i, (ratio v i)^2) 0 h)

theorem adjusted_jet (i : D) : Jet (fun v ↦ adjusted v i)
    (fun v ↦ v i + (divisor (ratio (0:D → ℂ)))⁻¹ * ∑ j, v j) := by
  have hf : ContDiffAt ℂ 1
      (fun v ↦ ratio v i / divisor (ratio v) * scalar (-total v)) 0 :=
    ((ratio_smooth i).div div_smooth (divisor_nonzero _)).mul neg_smooth
  have h₁ := (Jet.coord i).factor rfl (sc_smooth i)
  have h₂ := (Jet.total (D:=D)).factor total_zero hf
  apply (h₁.add h₂).rewrite
  intro v
  simp only [ratio_zero,Pi.zero_apply,scalar_zero,total_zero,neg_zero,one_mul,one_div,mul_one]

theorem determinant : 1 + (↑(Fintype.card D):ℂ) * (divisor (ratio (0:D → ℂ)))⁻¹ ≠ 0 := by
  let a := ratio (0:D → ℂ)
  have h : ∑ i, (a i)^2 = (↑(Fintype.card D):ℂ) := by simp [a,ratio_zero]
  have e := divisor_sq a
  rw [h] at e
  have hn := divisor_nonzero a
  have hv : 1 + (↑(Fintype.card D):ℂ) * (divisor a)⁻¹ = divisor a - 1 := by
    rw [←div_eq_mul_inv] 
    field_simp
    linear_combination -e
  rw [hv,divisor,add_sub_cancel_left]
  exact root_ne (by rw [h];norm_cast;omega)

theorem Q_inverse : InvertibleAtZero (Q (D:=D) m) :=
  local_inverse (factor_ne m) determinant fun i ↦ (adjusted_jet i).left _


end BUFM.Singular.Pencil.LogChart
end

end


-- LogarithmicFrame
section



/-! # An invariant domain for the two coordinate changes -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
variable {D : Type u} [Fintype D]
variable {m : ℕ} [NeZero m]

def valid (v : D → ℂ) := ∀ i, scalar (v i) ≠ 0

structure Frame (m : ℕ) (D : Type u) [Fintype D] where
  q : PartialHomeomorph (D → ℂ) (D → ℂ)
  r : PartialHomeomorph (D → ℂ) (D → ℂ)
  eq : ⇑q = Q m
  er : ⇑r = ray m
  hq : 0 ∈ q.source
  hr : 0 ∈ r.source

theorem chart_exists : Nonempty (Frame m D) := by
  obtain ⟨q,e,h⟩ := Q_inverse (D:=D) (m:=m)
  obtain ⟨r,e',h'⟩ := ray_inverse (D:=D) (m:=m)
  exact ⟨q,r,e,e',h,h'⟩

namespace Frame
variable (F : Frame m D)

def basic := F.q.source ∩ F.r.source ∩ interior {v : D → ℂ | valid v}

def core : Set (D → ℂ) := {v | ∀ σ : Equiv.Perm D, v ∘ σ ∈ F.basic}

theorem basic_open : IsOpen F.basic :=
  (F.q.open_source.inter F.r.open_source).inter isOpen_interior

theorem core_open : IsOpen F.core := by
  rw [core,setOf_forall]
  refine isOpen_iInter_of_finite fun σ ↦ ?_
  exact F.basic_open.preimage (show Continuous (fun v : D → ℂ ↦ v ∘ σ) from
    continuous_pi fun i ↦ continuous_apply (σ i))

theorem core_zero : 0 ∈ F.core := by
  intro _
  change (0:D → ℂ) ∈ F.basic
  exact ⟨⟨F.hq,F.hr⟩,mem_interior_iff_mem_nhds.mpr generic⟩

theorem basic_of {v : D → ℂ} (hv : v ∈ F.core) : v ∈ F.basic := hv (Equiv.refl _)

theorem toQ : F.core ⊆ F.q.source := fun _ h ↦ (F.basic_of h).1.1

theorem toRay : F.core ⊆ F.r.source := fun _ h ↦ (F.basic_of h).1.2

theorem ok {v : D → ℂ} (hv : v ∈ F.core) : valid v := interior_subset (F.basic_of hv).2

theorem invariant (σ : Equiv.Perm D) {v : D → ℂ} (hv : v ∈ F.core) : v ∘ σ ∈ F.core :=
  fun τ ↦ hv (τ.trans σ)

theorem Q_image : IsOpen (Q m '' F.core) := by
  rw [← F.eq]
  exact F.q.isOpen_image_of_subset_source F.core_open F.toQ

theorem inverse {v : D → ℂ} (hv : v ∈ F.core) : F.q.symm (Q m v) = v := by
  rw [← F.eq]
  exact F.q.left_inv (F.toQ hv)

theorem Q_open {U : Set (D → ℂ)} (h : IsOpen U) (hU : U ⊆ F.core) :
    IsOpen (Q m '' U) := by
  rw [← F.eq]
  exact F.q.isOpen_image_of_subset_source h (hU.trans F.toQ)

theorem ray_open {U : Set (D → ℂ)} (h : IsOpen U) (hU : U ⊆ F.core) :
    IsOpen (ray m '' U) := by
  rw [← F.er]
  exact F.r.isOpen_image_of_subset_source h (hU.trans F.toRay)

end Frame

end BUFM.Singular.Pencil.LogChart
end

end


-- CoordinateDomain
section



/-! # The invariant parameter domain in Euclidean space -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
open Pair.Rotation
open scoped RealInnerProductSpace
variable {D : Type u} [Fintype D] {k : ℕ} (e : D ≃ Fin k)
local notation "H" => EuclideanSpace ℝ (Fin k)
variable {m : ℕ} [NeZero m]

theorem Q_permute (m : ℕ) (σ : Equiv.Perm D) (v : D → ℂ) :
    Q m (v ∘ σ) = Q m v ∘ σ := by
  have ht : total (v ∘ σ) = total v := Equiv.sum_comp σ v
  have hr (i : D) : ratio (v ∘ σ) i = ratio v (σ i) := by rw [ratio,ht];rfl
  have he : divisor (ratio (v ∘ σ)) = divisor (ratio v) := by
    unfold divisor
    simp_rw [hr]
    rw [Equiv.sum_comp σ (fun i ↦ (ratio v i)^2)]
  ext1 i
  change Q m _ _ = Q m v (σ i)
  rw [Q,Q,adjusted,adjusted,he,hr,ht]
  rfl

theorem ray_permute (m : ℕ) (σ : Equiv.Perm D) (v : D → ℂ) :
    ray m (v ∘ σ) = ray m v ∘ σ := by
  have ht : total (v ∘ σ) = total v := Equiv.sum_comp σ v
  ext1 i
  rw [ray,ht]
  rfl

namespace Frame
variable (F : Frame m D)
def domain (F : Frame m D) (e : D ≃ Fin k) := flat e ⁻¹' (Q m '' F.core)
def model (F : Frame m D) (e : D ≃ Fin k) (v : D → ℂ) := (flat e).symm (Q m v)
def recover (F : Frame m D) (e : D ≃ Fin k) (z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
  F.q.symm (flat e z)

theorem domain_open : IsOpen (F.domain e) := F.Q_image.preimage (flat e).continuous

theorem domain_zero : (0:H × H) ∈ F.domain e :=
  ⟨0,F.core_zero,(at_zero m).trans (flat_zero e).symm⟩

theorem model_mem {v : D → ℂ} (hv : v ∈ F.core) : F.model e v ∈ F.domain e :=
  ⟨v,hv,((flat e).apply_symm_apply _).symm⟩

theorem recover_model {v : D → ℂ} (hv : v ∈ F.core) : F.recover e (F.model e v) = v := by
  rw [recover,model,(flat e).apply_symm_apply,F.inverse hv]

theorem presented {z : H × H} (hz : z ∈ F.domain e) : ∃ v ∈ F.core, F.model e v = z := by
  obtain ⟨v,hv,he⟩ := hz
  exact ⟨v,hv,(congrArg (flat e).symm he).trans ((flat e).symm_apply_apply _)⟩

theorem maps : MapsTo (F.recover e) (F.domain e) F.core := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := F.presented e hz
  rwa [F.recover_model e hv]

theorem model_recover {z : H × H} (hz : z ∈ F.domain e) : F.model e (F.recover e z) = z := by
  obtain ⟨v,hv,rfl⟩ := F.presented e hz
  rw [F.recover_model e hv]

theorem recover_cont : ContinuousOn (F.recover e) (F.domain e) := by
  refine F.q.continuousOn_symm.comp (flat e).continuous.continuousOn ?_
  rintro z ⟨v,hv,h⟩
  rw [←h,←F.eq]
  exact F.q.map_source (F.toQ hv)

theorem recover_open {V : Set (H × H)} (hV : IsOpen V) (h : V ⊆ F.domain e) :
    IsOpen (F.recover e '' V) := by
  have ha : flat e '' V ⊆ F.q.target := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,hv,he⟩ := h hz
    rw [←he,←F.eq]
    exact F.q.map_source (F.toQ hv)
  simpa only [image_image,recover,Function.comp_def] using
    F.q.symm.isOpen_image_of_subset_source ((flat e).isOpenMap _ hV) ha

theorem same_size (v : D → ℂ) (σ : Equiv.Perm D) :
    size (F.model e (v ∘ σ)) = size (F.model e v) := by
  rw [←flat_size e,←flat_size e]
  unfold model
  simp only [(flat e).apply_symm_apply,Q_permute,Function.comp_apply]
  exact Equiv.sum_comp σ (fun i ↦ (Q m v i).re^2 + (Q m v i).im^2)

end Frame

end BUFM.Singular.Pencil.LogChart
end

end


-- ReversalSubdivision
section



/-! # Barycentric subdivision erases signed order reversal -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}
open FreeAbelianGroup
open Cell

theorem mid_rev {m : ℕ} (a : Corners (Simplex m) n) :
    mid m n (a ∘ Fin.rev) = mid m n a := by
  apply Subtype.ext
  funext j
  simp only [mid,span_at]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i ↦ rfl)

theorem subdiv_rev {m : ℕ} (a : Corners (Simplex m) n) :
    parity n • subdiv (mid m) n (of (a ∘ Fin.rev)) = subdiv (mid m) n (of a) := by
  induction n with
  | zero =>
    have ha : a ∘ Fin.rev = a :=
      funext fun i ↦ congrArg a (show i.rev = i by apply Fin.ext; omega)
    rw [ha,parity,one_smul]
  | succ n ih =>
    rw [subdiv_of,subdiv_of,mid_rev,← map_zsmul]
    congr 1
    simp only [bd_of,map_sum,map_zsmul,smul_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro i
    change _ = sign i.rev.val • subdiv (mid m) n (of (a ∘ skipIndex i.rev))
    rw [smul_smul,parity_rev,mul_smul,Function.comp_assoc,rev_skip,
        ← Function.comp_assoc,ih]

theorem cut_turn (c : Chain X n) :
    cut 1 n (turn n c) = cut 1 n c := by
  have h : (cut 1 n).comp (turn (X:=X) n) = cut 1 n := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.comp_apply,turn_of,map_zsmul,cut_of,cut_of,flipOrder,← realize_send]
    change parity n • realize n s (send n (affine Fin.rev)
      (subdiv (mid n) n (of (point n)))) = realize n s (subdiv (mid n) n (of (point n)))
    rw [← map_zsmul,← subdiv_send _ _ _ (mid_natural Fin.rev),send_of,reindex_point,subdiv_rev]
  exact DFunLike.congr_fun h c


end BUFM.Singular.Integral
end

end


-- AmbientProjective
section


/-! # The inclusion of the Fermat hypersurface into projective space -/
noncomputable section
namespace BUFM.Singular.Ambient
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w
open Fermat
variable {J : Type u} [Fintype J] {m : ℕ}

abbrev Vectors (J : Type u) := {x : J → ℂ // x ≠ 0}

def proportional (x y : Vectors J) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ y.val = a • x.val

def Projective (J : Type u) := Quot (proportional (J:=J))

instance : TopologicalSpace (Projective J) :=
  inferInstanceAs (TopologicalSpace (Quot (proportional (J:=J))))

def project : C(Vectors J,Projective J) :=
  ⟨Quot.mk proportional,continuous_quot_mk⟩

theorem rel_smul (x y : Cone m J) (h : Rel x y) :
    ∃ a : ℂ, a ≠ 0 ∧ y.val = a • x.val := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha,funext e⟩

def includePoint (m : ℕ) (J : Type u) [Fintype J] : C(Fibre m J,Projective J) where
  toFun := Quot.lift (fun x ↦ project ⟨x.val,x.prop.1⟩)
    (fun x y h ↦ Quot.sound (r:=proportional) (rel_smul x y h))
  continuous_toFun := by
    apply continuous_quot_lift
    exact project.continuous.comp (continuous_subtype_val.subtype_mk _)

variable [NeZero m]

def monomial (c : Root m J) (s : Equiv.Perm J) : End ℂ (J → ℂ) where
  toFun x i := c.val i * x (s i)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

omit [Fintype J] in
theorem mono_inj (c : Root m J) (s : Equiv.Perm J) :
    Function.Injective (monomial c s) := by
  intro x y e
  funext j
  obtain ⟨i,rfl⟩ := s.surjective j
  exact mul_left_cancel₀ (Root.nonzero c i) (congrFun e i)

end BUFM.Singular.Ambient
end

end


-- AvoidSpectrum
section





/-! # A complex path of nonsingular pencils -/
noncomputable section
namespace BUFM.Singular.Ambient
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def bad (A : End ℂ V) : Set ℂ :=
  {z | ∃ x : V, x ≠ 0 ∧ x + z • A x = 0}

omit [FiniteDimensional ℂ V] in
theorem zero_out (A : End ℂ V) : 0 ∉ bad A := by
  rintro ⟨x,hx,e⟩
  rw [zero_smul,add_zero] at e
  exact hx e

theorem bad_finite (A : End ℂ V) : (bad A).Finite := by
  apply ((End.finite_hasEigenvalue A).image (fun z : ℂ ↦ (-z)⁻¹)).subset
  intro z h
  have hz : z ≠ 0 := fun e ↦ zero_out A (e ▸ h)
  obtain ⟨x,hx,e⟩ := h
  refine ⟨-z⁻¹,End.hasEigenvalue_of_hasEigenvector ⟨?_,hx⟩,by simp⟩
  rw [End.mem_eigenspace_iff,neg_smul]
  have g := congrArg (fun v : V ↦ z⁻¹ • v) e
  simp only [smul_add,inv_smul_smul₀ hz,smul_zero] at g
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans g)

theorem avoids (T : End ℂ V) (ht : Function.Injective T) :
    ∃ γ : Path (0:ℂ) 1, ∀ (s : unitInterval) (x : V), x ≠ 0 →
      x + γ s • (T x - x) ≠ 0 := by
  have h : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hs := (bad_finite (T-1)).countable.isPathConnected_compl_of_one_lt_rank h
  have hu : 1 ∉ bad (T-1) := by
    rintro ⟨x,hx,e⟩
    rw [one_smul,LinearMap.sub_apply,End.one_apply,add_sub_cancel] at e
    exact hx (ht (e.trans (map_zero T).symm))
  obtain ⟨γ,hγ⟩ := hs.joinedIn 0 (zero_out _) 1 hu
  exact ⟨γ,fun s x hx e ↦ hγ s ⟨x,hx,e⟩⟩

end BUFM.Singular.Ambient
end

end


-- AmbientPencil
section



/-! # Homotopy of monomial actions after projective inclusion -/
noncomputable section
namespace BUFM.Singular.Ambient
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w
open Fermat
variable {J : Type u} [Fintype J] {m : ℕ}
variable (c : Root m J) (s : Equiv.Perm J)

def interp (z : ℂ) : End ℂ (J → ℂ) := 1 + z • (monomial c s - 1)

omit [Fintype J] in
theorem interp_apply (z : ℂ) (x : J → ℂ) : interp c s z x =
    x + z • (monomial c s x - x) := rfl

variable (γ : Path (0:ℂ) 1) (hγ : ∀ (t : unitInterval) (x : J → ℂ), x ≠ 0 →
    interp c s (γ t) x ≠ 0)

def lifted (t : unitInterval) (x : Cone m J) : Vectors J :=
  ⟨interp c s (γ t) x.val,hγ t x.val x.prop.1⟩

theorem same_line (t : unitInterval) (x y : Cone m J) (h : Rel x y) :
    project (lifted c s γ hγ t x) = project (lifted c s γ hγ t y) := by
  obtain ⟨a,ha,e⟩ := rel_smul _ _ h
  apply Quot.sound (r:=proportional)
  refine ⟨a,ha,?_⟩
  change interp c s (γ t) y.val = a • interp c s (γ t) x.val
  rw [e,map_smul]

def descend (t : unitInterval) : Fibre m J → Projective J :=
  Quot.lift (fun x ↦ project (lifted c s γ hγ t x)) (same_line c s γ hγ t)

theorem continuous_lifted :
    Continuous (fun p : unitInterval × Cone m J ↦ lifted c s γ hγ p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (coord_continuous i |>.comp continuous_snd).add
    ((γ.continuous.comp continuous_fst).mul
      ((continuous_const.mul ((coord_continuous (s i)).comp continuous_snd)).sub
        ((coord_continuous i).comp continuous_snd)))

theorem inc_line (x : Cone m J) : includePoint m J (line x) = project ⟨x.val,x.prop.1⟩ := rfl

variable [NeZero m]

def homotopy : (includePoint m J).Homotopy ((includePoint m J).comp (transform c s)) where
  toFun p := descend c s γ hγ p.1 p.2
  continuous_toFun := by
    have hq : Topology.IsQuotientMap (line (m:=m) (J:=J)) := isQuotientMap_quot_mk
    apply hq.continuous_lift_prod_right
    exact project.continuous.comp (continuous_lifted c s γ hγ)
  map_zero_left y := by
    induction y using Quot.inductionOn with
    | _ x =>
      change project (lifted c s γ hγ 0 x) = project ⟨x.val,x.prop.1⟩
      apply congrArg project
      apply Subtype.ext
      change interp c s (γ 0) x.val = x.val
      rw [γ.source,interp_apply,zero_smul,add_zero]
  map_one_left y := by
    induction y using Quot.inductionOn with
    | _ x =>
      change project (lifted c s γ hγ 1 x) = includePoint m J (transform c s (line x))
      rw [transform_line,inc_line]
      apply congrArg project
      apply Subtype.ext
      change interp c s (γ 1) x.val = monomial c s x.val
      rw [γ.target,interp_apply,one_smul,add_sub_cancel]

end BUFM.Singular.Ambient
end

end


-- AmbientHomology
section



/-! # Monomial actions on homology detected in the ambient projective space -/
noncomputable section
namespace BUFM.Singular.Ambient
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w
open Fermat
variable {J : Type u} [Fintype J] {m : ℕ}
variable [NeZero m] (c : Root m J) (s : Equiv.Perm J)

theorem trivial_after_inclusion (n : ℕ) (x : H (Fibre m J) n) :
    push n (includePoint m J) (push n (transform c s) x) = push n (includePoint m J) x := by
  obtain ⟨γ,hγ⟩ := avoids (monomial c s) (mono_inj c s)
  rw [←push_comp]
  exact (push_homotopic ⟨homotopy c s γ hγ⟩ x).symm

theorem top_fixed {n : ℕ} (hi : Function.Injective (push n (includePoint m J)))
    (x : H (Fibre m J) n) : push n (transform c s) x = x :=
  hi (trivial_after_inclusion c s n x)

theorem transform_inj (n : ℕ) : Function.Injective (push n (transform c s)) :=
  (Pair.identify n (auto c s)).injective

end BUFM.Singular.Ambient
end

end


-- AxOrder
section



/-! # Choosing a Hasse derivative with at most one carry -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]

/-- A single rule for the derivative order, including the case of a pure
prime-power degree. Only the top digit can contribute a carry. -/
theorem order_exists (p : ℕ) [hp : Fact p.Prime] (hn : 1 < n) :
    ∃ j : ℕ, 0 < j ∧ j < n ∧ n ≤ p * j ∧ padicValNat p (n.choose j) ≤ 1 := by
  let k := Nat.log p (n-1)
  have h₁ : p ^ k ≤ n-1 := Nat.pow_log_le_self p (by omega)
  have h₂ : n ≤ p ^ (k + 1) := by
    have h : n-1 < p ^ (k+1) := Nat.lt_pow_succ_log_self hp.out.one_lt (n-1)
    omega
  have h₃ : Nat.log p n < k+2 :=
    Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt h₂ (pow_lt_pow_right₀ hp.out.one_lt (by omega)))
  refine ⟨p^k,pow_pos hp.out.pos _,by omega,by rwa [pow_succ'] at h₂,?_⟩
  rw [padicValNat_choose (by omega) h₃]
  refine le_trans (Finset.card_le_card (t:={k+1}) ?_) (Finset.card_singleton _).le
  intro i hi
  obtain ⟨hi,hq⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,hi⟩ := Finset.mem_Ico.mp hi
  rw [Finset.mem_singleton]
  by_contra ne
  have hd : p^i ∣ p^k := pow_dvd_pow p (by omega)
  rw [Nat.mod_eq_zero_of_dvd hd,zero_add] at hq
  exact (not_le_of_gt (Nat.mod_lt _ (pow_pos hp.out.pos _))) hq

end BUFM.FixedField
end

end


-- AxRadius
section





/-! # A uniform radius for descent through Hasse derivatives -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Real

/-- An upper bound for the accumulated loss after reaching degree n. -/
def radius (p : ℕ) (ε : ℝ) (n : ℕ) := ε * exp ((p:ℝ)^2 / n)

omit [Fact p.Prime] in
theorem radius_pos {ε : ℝ} (hε : 0 < ε) (p n : ℕ) : 0 < radius p ε n :=
  mul_pos hε (exp_pos _)

omit [Fact p.Prime] in
theorem radius_anti {ε : ℝ} (hε : 0 < ε) (p : ℕ) (hd : 0 < d) (hle : d ≤ n) :
    radius p ε n ≤ radius p ε d := by
  apply mul_le_mul_of_nonneg_left _ hε.le
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by exact_mod_cast hd) (by exact_mod_cast hle)

omit [Fact p.Prime] in
theorem radius_step {ε : ℝ} (hε : 0 < ε) (hd : 0 < d) (he : d+j = n)
    (h : n ≤ p*j) : (p:ℝ) * radius p ε n ^ d ≤ radius p ε d ^ d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he' : (d:ℝ)+j = n := by exact_mod_cast he
  have h' : (n:ℝ) ≤ p*(j:ℝ) := by exact_mod_cast h
  have H : (p:ℝ) + d * ((p:ℝ)^2 / n) ≤ d * ((p:ℝ)^2 / d) := by
    have hmul := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) p)
    rw [mul_div_cancel₀ _ hd'.ne']
    rw [← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ hn']
    nlinarith [congrArg (fun t : ℝ ↦ (p:ℝ)^2 * t) he']
  calc
    _ ≤ exp p * radius p ε n ^ d := mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (pow_nonneg (radius_pos hε p n).le _)
    _ = ε^d * exp (p + d * ((p:ℝ)^2 / n)) := by
      rw [radius,mul_pow,exp_add,exp_nat_mul,mul_left_comm]
    _ ≤ ε^d * exp (d * ((p:ℝ)^2 / d)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr H) (pow_nonneg hε.le _)
    _ = _ := by rw [radius,mul_pow,exp_nat_mul]

end BUFM.FixedField
end

end
