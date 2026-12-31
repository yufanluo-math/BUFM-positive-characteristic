import CCClass
import CoreBatch10329
import CoreBatch10887

/- Source CDTrace.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open PositiveBG PositiveBG.DeligneSL.Chains Isobaric.WeilFactors
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
   {G : Type v} [Group G] {r : G →* Module.End k V} {N : Module.End k V}
   {q : G →* kˣ} {j : ℕ}

namespace Restricted
variable {P : Submodule k V} {A B : End k V}

theorem lower_pow (h : ∀ i, ∀ x ∈ K N (i+1), A x ∈ K N i) :
    ∀ j, ∀ x ∈ K N j, (A^j) x = 0 := by
  intro j
  induction j with
  | zero =>
    intro x hx
    exact (End.one_apply _).trans (by simpa [K] using hx)
  | succ i ih =>
    intro x hx
    rw [pow_succ,End.mul_apply]
    exact ih _ (h i _ hx)

theorem same_on (hA : ∀ x ∈ P, A x ∈ P) (hB : ∀ x ∈ P, B x ∈ P)
    (h : ∀ x ∈ P, ((A-B)^j) x = 0) : traceOn P A = traceOn P B := by
  have hn : IsNilpotent (A.restrict hA - B.restrict hB) := by
    refine ⟨j,LinearMap.ext fun x ↦ Subtype.ext ?_⟩
    have e (m : ℕ) : (((A.restrict hA - B.restrict hB) ^ m : End k P) x).val =
        ((A-B)^m) x.val := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,← ih]
        rfl
    exact (e j).trans (h _ x.2)
  have h0 := isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hn)
  rw [map_sub] at h0
  rw [traceOn_eq hA,traceOn_eq hB]
  exact sub_eq_zero.mp h0

theorem lower_trace (hB : ∀ i, ∀ x ∈ K N i, B x ∈ K N i)
    (h : ∀ i, ∀ x ∈ K N (i+1), (A-B) x ∈ K N i) (j : ℕ) :
    (∀ x ∈ K N j, A x ∈ K N j) ∧ kTrace N j A = kTrace N j B := by
  have hA : ∀ x ∈ K N j, A x ∈ K N j := by
    intro x hx
    have ht := (K N j).add_mem (h j x (K_le N _ hx)) (hB j x hx)
    simpa only [LinearMap.sub_apply,sub_add_cancel] using ht
  exact ⟨hA,same_on hA (hB j) (lower_pow h j)⟩

theorem invariant (hc : Commute N A) (i : ℕ) (x : V) (hx : x ∈ K N i) :
    A x ∈ K N i := by
  rw [LinearMap.mem_ker,← End.mul_apply,(hc.pow_left i).eq,End.mul_apply,
    LinearMap.mem_ker.mp hx,map_zero]

theorem kernel_of_unit (hu : IsUnit A) (hc : Commute N A) (i : ℕ) :
    K (N*A) i = K N i := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,hc.eq,hc.symm.mul_pow,End.mul_apply]
  exact (map_eq_zero_iff _ (((Module.End.isUnit_iff _).mp (hu.pow i)).1))

end Restricted

end Attach
end BUFM.LLC
end


/- Source CDSeries.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open PositiveBG PositiveBG.DeligneSL.Chains WD
open Matrix Reduction Primes PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
open SinglePlace.BaseChange.LocalComparison.Common

open Restricted
namespace LocalTrace
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁) {n : ℕ}

variable {M : Square n} {a : ℂ}

noncomputable def factor (M : Square n) (a : ℂ) := a • (1+(a • M)*tail (a • M))

theorem comm_factor (M : Square n) (a : ℂ) : Commute M (factor M a) := by
  have h := (Commute.refl M).smul_right a
  refine ((Commute.one_right _).add_right (h.mul_right ?_)).smul_right _
  exact Commute.sum_right _ _ _ fun i _ ↦ (h.pow_right i).smul_right _

theorem diff (M : Square n) (a : ℂ) : series (a • M) - 1 = M * factor M a := by
  rw [series,add_sub_cancel_left,factor,Matrix.smul_mul,Matrix.mul_smul]

theorem unit_factor (hn : IsNilpotent M) (ha : a ≠ 0) : IsUnit (factor M a) := by
  have hu := ((commutes (a • M)).isNilpotent_mul_left (hn.smul a)).isUnit_one_add
  exact hu.smul (Units.mk0 _ ha)

theorem series_kernel (hn : IsNilpotent M) (ha : a ≠ 0) (i : ℕ) :
    K (toLinAlgEquiv' (series (a • M)) - 1) i = K (toLinAlgEquiv' M) i := by
  rw [← map_one toLinAlgEquiv',← map_sub,diff,map_mul]
  exact kernel_of_unit ((unit_factor hn ha).map _) ((comm_factor M a).map _) i

theorem formula_trace {A B : Square n} (hB : ∀ i, ∀ x ∈ K (toLinAlgEquiv' M) i,
    toLinAlgEquiv' B x ∈ K (toLinAlgEquiv' M) i) (h : A = B * series (a • M)) (j : ℕ) :
    (∀ x ∈ K (toLinAlgEquiv' M) j, toLinAlgEquiv' A x ∈ K (toLinAlgEquiv' M) j) ∧
    kTrace (toLinAlgEquiv' M) j (toLinAlgEquiv' A) =
      kTrace (toLinAlgEquiv' M) j (toLinAlgEquiv' B) := by
  refine lower_trace hB ?_ j
  intro i x hx
  have e : A - B = B * (M * factor M a) := by
    rw [← diff,h,mul_sub,mul_one]
  rw [← map_sub,e,map_mul,map_mul,End.mul_apply,End.mul_apply]
  exact hB _ _ (mem_step.mpr (invariant ((comm_factor M a).map _) _ x hx))

theorem change_trace {D : Parameter z n} {w : Parameter.Weil z n}
    (h : D.changed w) (j : ℕ) (g : group z) (R₀ : LocalWeil.Reciprocity R₁) :
    kernelTrace D j g = kernelTrace h.parameter j g := by
  have hn := (h.1.nil g).map std.toRingHom.mapMatrix
  rw [map_sub,D.back] at hn
  have ht := hn.map toLinAlgEquiv'
  rw [map_sub] at ht
  obtain ⟨i,hi⟩ := ht
  refine same_on ((wd_cov R₀ D).kernel j g) ((wd_cov R₀ h.parameter).kernel j g)
    (j:=i) ?_
  intro x _
  change ((toLinAlgEquiv' (D.r g).val - toLinAlgEquiv' (std.toRingHom.mapMatrix (w g))) ^ i) x = 0
  rw [hi,LinearMap.zero_apply]

end LocalTrace
end Attach
end BUFM.LLC
end


/- Source CDShift.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open PositiveBG PositiveBG.DeligneSL.Chains WD
open Matrix Reduction Primes PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
open SinglePlace.BaseChange.LocalComparison.Common

open Restricted
namespace LocalTrace
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁) {n : ℕ}

variable (A : LocalWD.Family F n) (z : Frobenius F)

theorem shifted_i (i : inertia z.w) :
    A.representation R₀ z (LocalWeil.incl z i) =
      (A.localAt z.v).atInertia (change z.frob.1) i := by
  apply Units.ext
  change (weight R₀ z n (LocalWeil.incl z i)).val •
    ((A.localAt z.v).atInertia (change z.frob.1) i).val = _
  rw [weight_inertia,Units.val_one,one_smul]

theorem shifted_f : (A.localAt z.v).N * (A.representation R₀ z (frob z)⁻¹).val =
    (Primes.norm z.v : ℂ) • ((A.representation R₀ z (frob z)⁻¹).val * (A.localAt z.v).N) := by
  let D := A.localAt z.v
  let m := change z.frob.1
  let a := (weight R₀ z n (frob z)⁻¹).val
  let b := m.onW (f:=reference z.v) (z:=z) rfl (geometricLift z z.frob)
  have he : D.N * (D.r b).val = (Primes.norm z.v : ℂ) • ((D.r b).val * D.N) := by
    unfold b
    rw [Change.onW_lift]
    exact Family.geometric_relation _ D.onInertia _
  change D.N * (a • (D.r b).val) = (Primes.norm z.v : ℂ) • ((a • (D.r b).val) * D.N)
  rw [Matrix.mul_smul,Matrix.smul_mul,he,smul_comm]

noncomputable def shifted : Parameter z n where
  r := A.representation R₀ z
  lc := by
    rw [show (A.representation R₀ z).comp (LocalWeil.incl z) =
        (A.localAt z.v).atInertia (change z.frob.1) from MonoidHom.ext (shifted_i R₀ A z)]
    exact (A.localAt z.v).locally _
  N := (A.localAt z.v).N
  onInertia i := by
    rw [shifted_i]
    exact (A.localAt z.v).onInertia _
  covariance := by
    have e := shifted_f R₀ A z
    rw [map_inv] at e
    rw [mul_assoc,e,mul_smul_comm,← mul_assoc,Units.mul_inv,one_mul]

theorem shifted_ss (h : (A.localAt z.v).FrobeniusSemisimple) :
    (shifted R₀ A z).FrobeniusSemisimple := by
  let b := (change z.frob.1).onW (f:=reference z.v) (z:=z) rfl (frob z)⁻¹
  change End.IsSemisimple (toLinAlgEquiv'
    ((weight R₀ z n (frob z)⁻¹).val • ((A.localAt z.v).r b).val))
  rw [map_smul]
  exact Module.End.IsSemisimple_smul _ (Parameter.every_semisimple h b)

open SinglePlace.ScalarTransport
theorem conjugate_iff {b : GL (Fin n) ℂ} {M L : Square n} :
    conjugation b M = L ↔ L * b.val = b.val * M := by
  change b.val * M * b⁻¹.val = L ↔ _
  constructor
  · intro e
    rw [← e,Units.inv_mul_cancel_right]
  · intro e
    rw [← e,Units.mul_inv_cancel_right]

variable {z}
variable {p : ℕ} {C : WD.Coordinates F p} {r : GK F →* Square n}
  (T : Logarithm C (WeilImage r z)) (h : Laws C z)
  (hq : C.ratio z.w z.φ = (Primes.norm z.v : ℂ)⁻¹)
open SinglePlace.ScalarTransport

theorem match_label (A : LocalWD.Family F n) :
    T.Matches h hq R₀ A ↔ (shifted R₀ A z).label = (T.corrected h hq R₀).label := by
  rw [Parameter.same_label]
  constructor
  · rintro ⟨b,hn,he⟩
    exact ⟨b,fun g ↦ Units.ext (conjugate_iff.mp (he g)),conjugate_iff.mp hn⟩
  · rintro ⟨b,he,hn⟩
    exact ⟨b,conjugate_iff.mpr hn,fun g ↦ conjugate_iff.mpr (congrArg Units.val (he g))⟩

end LocalTrace
end Attach
end BUFM.LLC
end


/- Source CDVisible.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open PositiveBG PositiveBG.DeligneSL.Chains WD
open Matrix Reduction Primes PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
open SinglePlace.BaseChange.LocalComparison.Common

open Restricted
namespace LocalTrace
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁) {n : ℕ}

variable {p : ℕ} {C : WD.Coordinates F p} {r : GK F →* Square n}
  (T : Logarithm C (WeilImage r z)) (h : Laws C z)
  (hq : C.ratio z.w z.φ = (Primes.norm z.v : ℂ)⁻¹)

noncomputable def linear (r : GK F →* Square n) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp r

theorem linear_trace (r : GK F →* Square n) (g : GK F) :
    LinearMap.trace ℂ (Fin n → ℂ) (linear r g) = (r g).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),LinearMap.toMatrix_eq_toMatrix']
  exact congrArg Matrix.trace (LinearMap.toMatrix'_toLin' _)

theorem kernel_raw (g : group z) (j : ℕ) :
    (∀ x ∈ K (toLinAlgEquiv' T.N) j, linear r g.val x ∈ K (toLinAlgEquiv' T.N) j) ∧
    kTrace (toLinAlgEquiv' T.N) j (linear r g.val) =
      kernelTrace (T.corrected h hq R₀) j g := by
  let D := T.parameter h hq
  have hs := (D.exists_change R₀).choose_spec
  have he := formula_trace (M:=T.N) (B:=(D.r g).val)
    (fun i ↦ (wd_cov R₀ D).kernel i g) (T.formula h g) j
  exact ⟨he.1,he.2.trans (change_trace hs j g R₀)⟩

noncomputable def delta (x : GK F) : MonoidAlgebra ℂ (GK F) := MonoidAlgebra.of ℂ (GK F) x

theorem eval_delta (r : GK F →* Square n) (x : GK F) :
    Visible.eval (linear r) (delta x) = linear r x := MonoidAlgebra.lift_of _ _

theorem ker_delta (x : inertia z.w) (hx : x ∈ T.H) (hx' : C.t z.w x.val ≠ 0) (j : ℕ) :
    LinearMap.ker (Visible.eval (linear r) ((delta x.val - 1)^j)) =
      K (toLinAlgEquiv' T.N) j := by
  have he : r x.val = series (C.t z.w x.val • T.N) := T.small x hx
  rw [map_pow,map_sub,map_one,eval_delta]
  change K (toLinAlgEquiv' (r x.val) - 1) j = _
  rw [he]
  exact series_kernel ⟨n,T.nil⟩ hx' _

theorem test_iff (hs : split (linear r)) (x : inertia z.w) (hx : x ∈ T.H)
    (hx' : C.t z.w x.val ≠ 0) (j : ℕ) (g : group z) (c : ℂ) :
    Visible.test (fun y ↦ (r y).trace) ((delta x.val - 1)^j) (delta g.val) c ↔
      kernelTrace (T.corrected h hq R₀) j g = c := by
  have ht : ∀ v ∈ LinearMap.ker (Visible.eval (linear r) ((delta x.val - 1)^j)),
      Visible.eval (linear r) (delta g.val) v ∈
      LinearMap.ker (Visible.eval (linear r) ((delta x.val - 1)^j)) := by
    rw [ker_delta T x hx hx' j,eval_delta]
    exact (kernel_raw R₀ T h hq g j).1
  have ht' := Visible.test_iff hs _ _ c ht
  rw [← traceOn_eq ht,ker_delta T x hx hx' j,eval_delta] at ht'
  simp only [linear_trace] at ht'
  rw [ht',← (kernel_raw R₀ T h hq g j).2]

end LocalTrace
end Attach
end BUFM.LLC
end


/- Source CDRead.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open PositiveBG PositiveBG.DeligneSL.Chains WD
open Matrix Reduction Primes PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
open SinglePlace.BaseChange.LocalComparison.Common

open Restricted
namespace LocalTrace
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁) {n : ℕ}

variable {p : ℕ} {C : WD.Coordinates F p} {r : GK F →* Square n}
  (T : Logarithm C (WeilImage r z)) (h : Laws C z)
  (hq : C.ratio z.w z.φ = (Primes.norm z.v : ℂ)⁻¹)

/-- A system of equalities on the global character. Only the target local
parameter occurs on the right, so no logarithm or basis is part of the test. -/
def reads (C : WD.Coordinates F p) (t : GK F → ℂ) (D : Parameter z n) : Prop :=
  ∃ H : OpenSubgroup (inertia z.w), ∀ x ∈ H, C.t z.w x.val ≠ 0 →
    ∀ j, 0 < j → j ≤ n → ∀ g : group z,
      Visible.test t ((delta x.val - 1)^j) (delta g.val) (kernelTrace D j g)

theorem corrected_ss : (T.corrected h hq R₀).FrobeniusSemisimple :=
  ((T.parameter h hq).exists_change R₀).choose_spec.part.semisimple

theorem reads_iff (hs : split (linear r)) {D : Parameter z n} (hd : D.FrobeniusSemisimple)
    (hn : 0 < n) :
    reads C (fun y ↦ (r y).trace) D ↔ D.label = (T.corrected h hq R₀).label := by
  rw [eq_comm,kernel_iff R₀ hn (corrected_ss R₀ T h hq) hd]
  constructor
  · rintro ⟨H,hH⟩
    obtain ⟨x,hx,hx',-⟩ := test h (T.H ⊓ H) 1
    exact fun j hj hj' g ↦ (test_iff R₀ T h hq hs x hx.1 hx' j g _).mp
      (hH x hx.2 hx' j hj hj' g)
  intro he
  exact ⟨T.H,fun x hx hx' j hj hj' g ↦
    (test_iff R₀ T h hq hs x hx hx' j g _).mpr (he j hj hj' g)⟩

theorem match_iff (hs : split (linear r)) (A : LocalWD.Family F n)
    (hA : (A.localAt z.v).FrobeniusSemisimple) :
    T.Matches h hq R₀ A ↔ reads C (fun y ↦ (r y).trace) (shifted R₀ A z) :=
  (match_label R₀ T h hq A).trans
    (reads_iff R₀ T h hq hs (shifted_ss R₀ A z hA) A.positive).symm

#print axioms match_iff

end LocalTrace
end Attach
end BUFM.LLC
end

