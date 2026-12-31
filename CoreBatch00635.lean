import CoreBatch00610
import CoreBatch00615
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import BUFM.RelationDimension
import BUFM.CompleteCurve
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import CoreBatch00300
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CoreBatch00350
import CoreBatch00559
import CoreBatch00200
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Algebra.Regular.Basic


-- SheetSums
section



/-! # Taking the sum of the values on a union of local sheets -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter 
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {X : Type u} [TopologicalSpace X] {S : Set ℂ} {p : X → S}

/-- Holomorphy on every continuous local section. -/
def OnSheets (p : X → S) (f : X → ℂ) : Prop :=
  ∀ (z : ℂ) (σ : ℂ → X), ContinuousAt σ z →
    (∀ᶠ w in 𝓝 z, (p (σ w)).val = w) → DifferentiableAt ℂ (fun w ↦ f (σ w)) z

theorem OnSheets.restrict {f : X → ℂ} (h : OnSheets p f) {T : Set X} (ht : IsClopen T) :
    OnSheets p (T.indicator f) := by
  intro z σ hs hp
  by_cases hx : σ z ∈ T
  · refine (h z σ hs hp).congr_of_eventuallyEq ?_
    filter_upwards [hs (ht.2.mem_nhds hx)] with w hw
    exact indicator_of_mem (show σ w ∈ T from hw) _
  refine (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [hs (ht.1.isOpen_compl.mem_nhds hx)] with w hw
  change σ w ∉ T at hw
  simp [Set.indicator,hw]

namespace ProperSheets
variable (h : ProperSheets p)

def sum (f : X → ℂ) (z : S) : ℂ :=
  haveI := h.finite z
  letI := Fintype.ofFinite (Over p z)
  ∑ x : Over p z, f x.val

theorem sum_at (f : X → ℂ) (z : S) [Fintype (Over p z)] :
    h.sum f z = ∑ x : Over p z, f x.val := by
  unfold sum
  congr
  exact Subsingleton.elim _ _

theorem around {b : S} (D : Windows p b) (f : X → ℂ) [Fintype (Over p b)]
    {z : S} (hz : z ∈ D.domain) :
    h.sum f z = ∑ i : Over p b, f (D.branch h i z) := by
  haveI := h.finite z
  letI := Fintype.ofFinite (Over p z)
  rw [h.sum_at]
  refine Fintype.sum_equiv (D.bij h hz) _ _ ?_
  rintro ⟨x,(hx : p x = z)⟩
  subst z
  exact congrArg f (D.left h hz).symm

def extend (f : X → ℂ) (z : ℂ) := if hz : z ∈ S then h.sum f ⟨z,hz⟩ else 0

def near (b : S) (z : ℂ) : S := if hz : z ∈ S then ⟨z,hz⟩ else b

theorem near_value (b : S) {z : ℂ} (hz : z ∈ S) : (near b z).val = z := by
  rw [near,dif_pos hz]

theorem near_cont (b : S) (hs : IsOpen S) : ContinuousAt (near b) b.val := by
  apply tendsto_subtype_rng.mpr
  rw [near_value b b.property]
  apply tendsto_id.congr'
  filter_upwards [hs.mem_nhds b.property] with z hz
  exact (near_value _ hz).symm

theorem differentiable [T2Space X] (hs : IsOpen S)
    {f : X → ℂ} (hf : OnSheets p f) {z : ℂ} (hz : z ∈ S) :
    DifferentiableAt ℂ (h.extend f) z := by
  let b : S := ⟨z,hz⟩
  let D := (h.windows b).some
  haveI := h.finite b
  letI := Fintype.ofFinite (Over p b)
  have he : near b z = b := Subtype.ext (near_value b hz)
  have h₀ : ContinuousAt (near b) z := near_cont b hs
  have h₁ := h₀ (show D.domain ∈ 𝓝 (near b z) from he.symm ▸ (D.open_domain h).mem_nhds D.around)
  have hd (i : Over p b) :
      DifferentiableAt ℂ (fun y ↦ f (D.branch h i (near b y))) z := by
    refine hf z (D.branch h i ∘ near b)
      ((D.continuous h i (he.symm ▸ D.around)).comp h₀) ?_
    filter_upwards [h₁,hs.mem_nhds hz] with w hw hw'
    exact (congrArg Subtype.val (D.right h i hw).1).trans (near_value b hw')
  have hh : DifferentiableAt ℂ (fun y ↦ ∑ i : Over p b, f (D.branch h i (near b y))) z :=
    DifferentiableAt.sum fun i _ ↦ hd i
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [h₁,hs.mem_nhds hz] with w hw hw'
  rw [extend,dif_pos hw',←h.around D f hw]
  exact congrArg (h.sum f) (Subtype.ext (near_value b hw').symm)
end ProperSheets

end BUFM.OpenLine
end

end


-- SheetTrace
section



/-! # The trace of a regular function on an analytic component -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000

variable {X : Type u} [TopologicalSpace X] {S : Set ℂ} {p : X → S} {m : ℕ}
    {f : X → ℂ}

theorem opens (h : ∀ z, z ∈ S ↔ divisor m z ≠ 0) : IsOpen S := by
  rw [show S = (divisor m) ⁻¹' {0}ᶜ from Set.ext h]
  exact isClosed_singleton.isOpen_compl.preimage (d_cont _)

namespace ProperSheets
variable (h : ProperSheets p)

theorem estimate {A : ℝ} {n : ℕ}
    (hf : ∀ x, ‖f x‖ ≤ A * weight m (p x).val ^ n) (z b : S) :
    ‖h.sum f z‖ ≤ (Nat.card (Over p b) : ℝ) * A * weight m z.val ^ n := by
  haveI := h.finite z
  letI := Fintype.ofFinite (Over p z)
  rw [h.sum_at,←h.cardinal z b,Nat.card_eq_fintype_card,mul_assoc]
  apply (norm_sum_le _ _).trans
  have H (x : Over p z) : ‖f x.val‖ ≤ A * weight m z.val ^ n := by
    have eq : p x.val = z := x.property
    simpa only [eq] using hf x.val
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ H i))

theorem trace_regular [T2Space X] (hs : ∀ z, z ∈ S ↔ divisor m z ≠ 0)
    (hf : OnSheets p f) (hg : (Gauge.line m (fun x ↦ (p x).val)).controls f)
    (T : Set X) (ht : IsClopen T) :
    ∃ (P : ℂ[X]) (N : ℕ), ∀ z : S, h.sum (T.indicator f) z =
      P.eval z.val * (divisor m z.val)⁻¹ ^ N := by
  by_cases he : Nonempty S
  case neg =>
    exact ⟨0,0,fun z ↦ (he ⟨z⟩).elim⟩
  let b : S := he.some
  have hc : (Gauge.line m (fun x ↦ (p x).val)).controls (T.indicator f) := by
    apply hg.widen
    intro x
    by_cases h₁ : x ∈ T
    · simp [Set.indicator,h₁]
    simp [Set.indicator,h₁]
  obtain ⟨n,A,hA,hg'⟩ := hc
  have hb : 0 ≤ (Nat.card (Over p b) : ℝ) * A := by positivity
  have bound (z : ℂ) (hz : divisor m z ≠ 0) :
      ‖h.extend (T.indicator f) z‖ ≤ (Nat.card (Over p b) : ℝ) * A * weight m z ^ n := by
    rw [extend,dif_pos ((hs z).mpr hz)]
    exact h.estimate (m:=m) hg' _ b
  obtain ⟨P,hP⟩ := rational hb bound fun z hz ↦
    h.differentiable (opens hs) (hf.restrict ht) ((hs z).mpr hz)
  refine ⟨P,n+2,fun z ↦ ?_⟩
  simpa only [extend,dif_pos z.property] using hP z ((hs _).mp z.property)
end ProperSheets

end BUFM.OpenLine
end

end


-- SheetInterpolation
section


/-! # Interpolation on one fibre using the global separability idempotent -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter 
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

namespace Diagonal
variable {X : Type w} [TopologicalSpace X] {S : Set ℂ} {p : X → S}
    (D : Diagonal R A) (h : ProperSheets p) (f : X → A →+* ℂ)

theorem reconstruct (hf : Function.Injective f)
    (hr : ∀ x y, p x = p y → ∀ r, f x (algebraMap R A r) = f y (algebraMap R A r))
    (T : Set X) (x : X) :
    (∑ q ∈ D.pairs, h.sum (T.indicator fun y ↦ f y q.1) (p x) * f x q.2) =
      if x ∈ T then 1 else 0 := by
  haveI := h.finite (p x)
  letI := Fintype.ofFinite (Over p (p x))
  let i : Over p (p x) := ⟨x,rfl⟩
  simp only [h.sum_at,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_eq_single i]
  · by_cases hx : x ∈ T
    · simpa only [i,Set.indicator,hx,if_pos hx,value] using D.same (f x)
    simp [i,Set.indicator,hx]
  · intro j _ hne
    have ne : j.val ≠ x := mt (fun he ↦ Subtype.ext he) hne
    by_cases hx : j.val ∈ T
    · simpa only [Set.indicator,hx,if_pos hx,value] using
        D.diff (hr j.val x j.property) (hf.ne ne)
    simp [Set.indicator,hx]
  exact fun hn ↦ (hn (Finset.mem_univ _)).elim
end Diagonal

end BUFM.OpenLine
end

end


-- ClosedIdempotents
section






/-! # Recovering an algebraic idempotent from all geometric values -/
noncomputable section
namespace BUFM.OpenLine
open Set 
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000

open scoped TensorProduct
variable {F : Type u} [Field F] [IsAlgClosed F] {B : Type v} [CommRing B]
  [Algebra F B] [Algebra.FiniteType F B]

theorem nil_of_values (b : B) (h : ∀ g : B →ₐ[F] F, g b = 0) : IsNilpotent b := by
  haveI := isJacobsonRing_of_finiteType (A:=F) (B:=B)
  apply mem_nilradical.mp
  change b ∈ (⊥ : Ideal B).radical
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.mpr ?_
  rintro M ⟨_,hM⟩
  letI : Field (B ⧸ M) := Ideal.Quotient.field M
  haveI := finite_of_finite_type_of_isJacobsonRing F (B ⧸ M)
  let u : (B ⧸ M) →ₐ[F] F := IsAlgClosed.lift
  exact (Ideal.Quotient.eq_zero_iff_mem (I:=M)).mp (u.injective
    ((h (u.comp (Ideal.Quotient.mkₐ F M))).trans (map_zero u).symm))

theorem correct (b : B) (h : ∀ g : B →ₐ[F] F, IsIdempotentElem (g b)) :
    ∃ e : B, IsIdempotentElem e ∧ ∀ g : B →ₐ[F] F, g e = g b := by
  let v : B →+* ((B →ₐ[F] F) → F) :=
    Pi.ringHom (fun g : B →ₐ[F] F ↦ g.toRingHom)
  have hv (x : B) (hx : x ∈ RingHom.ker v) : IsNilpotent x :=
    nil_of_values x fun g : B →ₐ[F] F ↦ congrFun (show v x = 0 from hx) g
  obtain ⟨e,he,k⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent v hv (v b)
    ⟨b,rfl⟩ (show v b * v b = v b from funext fun g ↦ h g)
  exact ⟨e,he,congrFun k⟩

variable {K : Type v} [Field K] [Algebra K F] {A : Type w} [CommRing A] [Algebra K A]

def geom (x : A →ₐ[K] F) : A ⊗[K] F →ₐ[K] F :=
  Algebra.TensorProduct.lift x (AlgHom.id K F) fun _ _ ↦ Commute.all _ _

theorem geometric_idempotent [Algebra.FiniteType K A]
    (b : A ⊗[K] F) (h : ∀ x : A →ₐ[K] F, IsIdempotentElem (geom x b)) :
    ∃ e : A ⊗[K] F, IsIdempotentElem e ∧ ∀ x : A →ₐ[K] F, geom x e = geom x b := by
  let t := Algebra.TensorProduct.comm K A F
  let E (x : A →ₐ[K] F) : F ⊗[K] A →ₐ[F] F :=
    Algebra.TensorProduct.lift (AlgHom.id F F) x fun _ _ ↦ Commute.all _ _
  have eq (g : F ⊗[K] A →ₐ[F] F) (y : A ⊗[K] F) :
      g (t y) = geom ((g.restrictScalars K).comp Algebra.TensorProduct.includeRight) y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | tmul a z =>
      rw [show t (a ⊗ₜ[K] z) = z ⊗ₜ[K] a from rfl,
        show z ⊗ₜ[K] a = z • ((1 : F) ⊗ₜ[K] a) by
          rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,smul_eq_mul,mul_comm]
      rfl
  have hi (g : F ⊗[K] A →ₐ[F] F) : IsIdempotentElem (g (t b)) := by rw [eq];exact h _
  obtain ⟨a,ha,hh⟩ := correct (t b) hi
  refine ⟨t.symm a,ha.map _,fun x ↦ ?_⟩
  have ev (y : A ⊗[K] F) : E x (t y) = geom x y := by
    rw [eq]
    have ex : ((E x).restrictScalars K).comp Algebra.TensorProduct.includeRight = x := by
      ext z
      change (1 : F) * x z = x z
      rw [one_mul]
    rw [ex]
  rw [←ev,←ev,t.apply_symm_apply,hh]

end BUFM.OpenLine
end

end


-- AlgebraicSheets
section



/-! # Algebraicity of a clopen union of complex sheets -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
open scoped TensorProduct
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

variable {K : Type*} [Field K] [Algebra K A] [Algebra K ℂ]

def onLine (P : ℂ[X]) (t r : A) (n : ℕ) : A ⊗[K] ℂ :=
  (∑ i ∈ Finset.range (P.natDegree + 1), (t ^ i) ⊗ₜ[K] P.coeff i) *
    ((r ^ n) ⊗ₜ[K] (1:ℂ))

theorem eval_line (P : ℂ[X]) (t r : A) (n : ℕ) (x : A →ₐ[K] ℂ) :
    geom x (onLine (K:=K) P t r n) = P.eval (x t) * x r ^ n := by
  rw [onLine,map_mul,map_sum,show P.eval (x t) = aeval (x t) P from rfl,aeval_eq_sum_range]
  simp only [geom,Algebra.TensorProduct.lift_tmul,AlgHom.id_apply,map_pow,smul_eq_mul,mul_one]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable {X : Type w} [TopologicalSpace X] [T2Space X] {S : Set ℂ} {p : X → S}
  {m : ℕ}

theorem algebraic_clopen [Algebra.FiniteType K A] (D : Diagonal R A) (h : ProperSheets p)
    (hs : ∀ z, z ∈ S ↔ divisor m z ≠ 0) (f : X ≃ (A →ₐ[K] ℂ))
    (hr : ∀ x y, p x = p y → ∀ r, f x (algebraMap R A r) = f y (algebraMap R A r))
    (t r : A) (ht : ∀ x, f x t = (p x).val) (hi : ∀ x, f x r = (divisor m (p x).val)⁻¹)
    (hhol : ∀ a, OnSheets p fun x ↦ f x a)
    (hg : ∀ a, (Gauge.line m (fun x ↦ (p x).val)).controls fun x ↦ f x a)
    (T : Set X) (hT : IsClopen T) :
    ∃ e : A ⊗[K] ℂ, IsIdempotentElem e ∧ ∀ x, x ∈ T ↔ geom (f x) e = 1 := by
  choose P n hP using fun a ↦ h.trace_regular hs (hhol a) (hg a) T hT
  let b := ∑ q ∈ D.pairs, onLine (K:=K) (P q.1) t r (n q.1) * (q.2 ⊗ₜ[K] (1:ℂ))
  let k := fun x ↦ (f x).toRingHom
  have hk : Function.Injective k :=
    fun _ _ e ↦ f.injective (AlgHom.ext fun a ↦ DFunLike.congr_fun e a)
  have he (x : X) : geom (f x) b = if x ∈ T then 1 else 0 := by
    rw [←D.reconstruct h k hk hr T x]
    unfold b
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_mul,eval_line,ht,hi,←hP]
    rw [show geom (f x) (q.2 ⊗ₜ[K] (1:ℂ)) = f x q.2 * 1 from rfl,mul_one]
    rfl
  have hv (u : A →ₐ[K] ℂ) : IsIdempotentElem (geom u b) := by
    obtain ⟨x,rfl⟩ := f.surjective u
    rw [he]
    split <;> simp [IsIdempotentElem]
  obtain ⟨e,ha,hb⟩ := geometric_idempotent b hv
  refine ⟨e,ha,fun x ↦ ?_⟩
  rw [hb,he]
  simp

end BUFM.OpenLine
end

end


-- EtaleCoordinates
section




/-! # Holomorphy and growth on the total space of characters -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra R A] [Algebra K A] [IsScalarTower K R A]
    {m : ℕ} [IsLocalization.Away ((X : K[X]) ^ m - 1) R]
namespace Param

variable [Algebra K ℂ] {Y : Type v} [TopologicalSpace Y] {S : Set ℂ}
    (f : Y ≃ (A →ₐ[K] ℂ)) (hc : ∀ a, Continuous (fun y ↦ f y a))

def coordinates (f : Y ≃ (A →ₐ[K] ℂ)) (hc : ∀ a, Continuous (fun y ↦ f y a)) :
    A →+* C(Y,ℂ) where
  toFun a := ⟨fun y ↦ f y a,hc a⟩
  map_one' := ContinuousMap.ext fun y ↦ map_one (f y)
  map_zero' := ContinuousMap.ext fun y ↦ map_zero (f y)
  map_add' a b := ContinuousMap.ext fun y ↦ map_add (f y) a b
  map_mul' a b := ContinuousMap.ext fun y ↦ map_mul (f y) a b

variable (p : Y → S) (ht : ∀ y, f y (t K R A) = (p y).val)
include m hc ht in
theorem holomorphic (D : Diagonal R A) (a : A) : OnSheets p fun y ↦ f y a := by
  intro z σ hs he
  let F := coordinates f hc
  let P := F (t K R A)
  refine D.analytic P F hs (he.mono fun y hy ↦ (ht _).trans hy) ?_ a
  let J : Ideal C(Y,ℂ) := Ideal.span {P - Diagonal.scalar (P (σ z))}
  let q := Ideal.Quotient.mk J
  let g := (algebraMap ℂ C(Y,ℂ)).comp (f (σ z)).toRingHom
  have hh : ∀ c : K, q.comp F (algebraMap K A c) = q.comp g (algebraMap K A c) := by
    intro c
    refine congrArg q (ContinuousMap.ext fun y ↦ ?_)
    exact ((f y).commutes c).trans ((f (σ z)).commutes c).symm
  have eq : q.comp F (t K R A) = q.comp g (t K R A) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  intro r
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
    (show q (F (algebraMap R A r)) = q (g (algebraMap R A r)) from
      agree (K:=K) (A:=A) (R:=R) (m:=m) (B:=C(Y,ℂ) ⧸ J) (q.comp F) (q.comp g) hh eq r))

omit [TopologicalSpace Y] in
include ht in
theorem bounds [Module.Finite R A] (a : A) :
    (Gauge.line m (fun y ↦ (p y).val)).controls fun y ↦ f y a :=
  Gauge.integral _ (fun y ↦ (f y).toRingHom) (control (m:=m) f _ ht)
    a (Algebra.IsIntegral.isIntegral a)

omit [TopologicalSpace Y] in
theorem characters_closed (f : Y ≃ (A →ₐ[K] ℂ)) :
    IsClosed (range (fun y ↦ (f y : A → ℂ))) := by
  rw [← closure_subset_iff_isClosed]
  intro g hg
  have law (a b : (A → ℂ) → ℂ) (ha : Continuous a) (hb : Continuous b)
      (he : ∀ y, a (f y) = b (f y)) : a g = b g := by
    exact closure_minimal (show range (fun y ↦ (f y : A → ℂ)) ⊆ {l | a l = b l} from
      by rintro _ ⟨y,rfl⟩;exact he y) (isClosed_eq ha hb) hg
  let φ : A →ₐ[K] ℂ := {
    toFun := g
    map_zero' := law (fun l ↦ l 0) (fun _ ↦ 0) (continuous_apply _) continuous_const
      (fun y ↦ map_zero (f y))
    map_one' := law (fun l ↦ l 1) (fun _ ↦ 1) (continuous_apply _) continuous_const
      (fun y ↦ map_one (f y))
    map_add' a b := law (fun l ↦ l (a+b)) (fun l ↦ l a + l b) (continuous_apply _)
      ((continuous_apply _).add (continuous_apply _)) (fun y ↦ map_add (f y) a b)
    map_mul' a b := law (fun l ↦ l (a*b)) (fun l ↦ l a * l b) (continuous_apply _)
      ((continuous_apply _).mul (continuous_apply _)) (fun y ↦ map_mul (f y) a b)
    commutes' c := law (fun l ↦ l (algebraMap K A c)) (fun _ ↦ algebraMap K ℂ c) (continuous_apply _)
      continuous_const (fun y ↦ (f y).commutes c) }
  exact ⟨f.symm φ,congrArg (fun r : A →ₐ[K] ℂ ↦ (r : A → ℂ)) (f.apply_symm_apply φ)⟩
end Param

end BUFM.OpenLine
end

end


-- ComplexSheets
section



/-! # Finite étale maps over the open line as complex covering maps -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra R A] [Algebra K A] [IsScalarTower K R A]
    {m : ℕ} [IsLocalization.Away ((X : K[X]) ^ m - 1) R]
namespace Param

variable [Algebra K ℂ] {Y : Type v} [TopologicalSpace Y] {S : Set ℂ}
    (f : Y ≃ (A →ₐ[K] ℂ)) (p : Y → S) (ht : ∀ y, f y (t K R A) = (p y).val)
    (hs : ∀ z, z ∈ S ↔ divisor m z ≠ 0)
    (he : IsEmbedding (fun y ↦ (f y : A → ℂ)))

include ht hs he in
theorem sheets [Module.Finite R A] [Algebra.FormallyUnramified R A]
    (h₁ : ∀ b, Finite (Over p b)) (h₂ : ∀ a b, Nat.card (Over p a) = Nat.card (Over p b)) :
    ProperSheets p := by
  obtain ⟨D⟩ := diagonal R A
  have hc : ∀ a, Continuous (fun y ↦ f y a) :=
    fun a ↦ (continuous_apply a).comp he.continuous
  have hp : Continuous p := by
    apply continuous_induced_rng.mpr
    exact (hc (t K R A)).congr ht
  have hh : IsClosedEmbedding (fun y ↦ (f y : A → ℂ)) := ⟨he,characters_closed f⟩
  have hg := bounds (m:=m) f p ht
  refine ⟨hp,closed_projection hh.isClosedMap (t K R A) (fun y ↦ (ht y).symm)
    (fun z ↦ (hs z).mp) hg,?_,h₁,h₂⟩
  have hi : Function.Injective fun y ↦ (f y).toRingHom :=
    fun _ _ e ↦ f.injective (AlgHom.ext fun a ↦ DFunLike.congr_fun e a)
  apply D.local_inj p _ hi hc
  intro x y hxy r
  exact agree (K:=K) (R:=R) (A:=A) (m:=m) (f x).toRingHom (f y).toRingHom
    (fun c ↦ ((f x).commutes c).trans ((f y).commutes c).symm)
    ((ht x).trans ((congrArg Subtype.val hxy).trans (ht y).symm)) r

include ht hs he in
theorem clopen [Module.Finite R A] [Algebra.FormallyUnramified R A] (h : ProperSheets p)
    (T : Set Y) (hT : IsClopen T) :
    ∃ e : TensorProduct K A ℂ, IsIdempotentElem e ∧ ∀ x, x ∈ T ↔ geom (f x) e = 1 := by
  haveI := he.t2Space
  haveI := of_finite_type (K:=K) (R:=R) (A:=A) (m:=m)
  obtain ⟨D⟩ := diagonal R A
  obtain ⟨r,hr⟩ := inv K R A m
  have hc : ∀ a, Continuous (fun y ↦ f y a) :=
    fun a ↦ (continuous_apply a).comp he.continuous
  refine algebraic_clopen D h hs f ?_ (t K R A) r ht ?_
    (holomorphic (m:=m) f hc p ht D) (bounds f p ht) T hT
  · intro x y hxy a
    exact agree (K:=K) (R:=R) (A:=A) (m:=m) (f x).toRingHom (f y).toRingHom
      (fun c ↦ ((f x).commutes c).trans ((f y).commutes c).symm)
      ((ht x).trans ((congrArg Subtype.val hxy).trans (ht y).symm)) a
  intro x
  rw [←ht]
  exact hr (f x).toRingHom
end Param

end BUFM.OpenLine
end

end


-- GhostLifts
section



/-! # The successive ghost coordinates in the construction of Fontaine's map

If a Witt vector reduces to zero modulo p on every coefficient, its n-th ghost
coordinate vanishes modulo p^(n+1). Thus no section of reduction has to respect
the Witt operations.
-/
noncomputable section
namespace BUFM.Periods.GhostLifts
open Finset WittVector
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {R S A : Type} [CommRing R] [CommRing S] [CommRing A]

theorem ghost_zero (q : R →+* S) (ker : ∀ r, q r = 0 → (p:R) ∣ r)
    (n : ℕ) {x : WittVector p R} (hx : WittVector.map q x = 0) :
    (p:R)^(n+1) ∣ ghostComponent n x := by
  rw [ghostComponent_apply,aeval_wittPolynomial]
  refine Finset.dvd_sum fun i hi ↦ ?_
  have he : q (x.coeff i) = 0 := by
    rw [← map_coeff q,hx,zero_coeff]
  have hp : n-i < p^(n-i) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hlo := Finset.mem_range.mp hi
  have hd : (p:R)^(i+p^(n-i)) ∣ (p:R)^i * (x.coeff i)^(p^(n-i)) := by
    rw [pow_add]
    exact mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd (ker _ he) _)
  exact dvd_trans (pow_dvd_pow _ (by omega : n+1 ≤ i+p^(n-i))) hd

theorem ghost_congr (q : R →+* S) (ker : ∀ r, q r = 0 → (p:R) ∣ r)
    (n : ℕ) {x y : WittVector p R} (h : WittVector.map q x = WittVector.map q y) :
    (p:R)^(n+1) ∣ ghostComponent n x - ghostComponent n y := by
  rw [← map_sub]
  exact ghost_zero q ker n (by rw [map_sub,h,sub_self])

structure System (p : ℕ) (A R S : Type) [CommRing A] [CommRing R] [CommRing S] where
  q : R →+* S
  onto : Function.Surjective q
  ker : ∀ r, q r = 0 → (p:R) ∣ r
  proj : ℕ → A →+* S
  step : ∀ n x, proj (n+1) x ^ p = proj n x

namespace System
variable (D : System p A R S)

def lift (x : WittVector p A) (n : ℕ) : WittVector p R :=
  (WittVector.map_surjective D.q D.onto (WittVector.map (D.proj n) x)).choose

theorem reduce (x : WittVector p A) (n : ℕ) :
    WittVector.map D.q (D.lift x n) = WittVector.map (D.proj n) x :=
  (WittVector.map_surjective D.q D.onto (WittVector.map (D.proj n) x)).choose_spec

def approx (x : WittVector p A) (n : ℕ) : R := ghostComponent n (D.lift x n)

theorem any_lift {x : WittVector p A} {n : ℕ} {y : WittVector p R}
    (h : WittVector.map D.q y = WittVector.map (D.proj n) x) :
    (p:R)^(n+1) ∣ D.approx x n - ghostComponent n y :=
  ghost_congr D.q D.ker n ((D.reduce x n).trans h.symm)

theorem step_ghost [CharP S p] (x : WittVector p A) (n : ℕ) :
    (p:R)^(n+1) ∣ D.approx x n - D.approx x (n+1) := by
  unfold approx
  rw [← ghostComponent_frobenius]
  apply D.any_lift
  rw [(frobenius_isPoly p).map,D.reduce]
  apply WittVector.ext
  intro i
  rw [coeff_frobenius_charP,map_coeff,map_coeff,D.step]

theorem representative (a : A) (n : ℕ) {b : R} (h : D.q b = D.proj n a) :
    (p:R)^(n+1) ∣ D.approx (teichmuller p a) n - b^(p^n) := by
  rw [← ghostComponent_teichmuller]
  exact D.any_lift (by rw [map_teichmuller,map_teichmuller,h])

end System
end BUFM.Periods.GhostLifts

end
end


-- FontaineLimit
section





/-! # The theta map as a limit of the ghost coordinates

The target may be any complete normed field in which the coefficient ring is
bounded by one and p has norm smaller than one.
-/
noncomputable section
namespace BUFM.Periods.GhostLifts
open Filter Topology WittVector
universe v
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    {E : Type v} [NormedField E]

structure Target (p : ℕ) (R : Type) [CommRing R] (E : Type v) [NormedField E] where
  b : R →+* E
  bound : ∀ x, ‖b x‖ ≤ 1
  small : ‖(p:E)‖ < 1

namespace Target
variable (B : Target p R E)

omit [Fact p.Prime] in
theorem error {x y : R} {n : ℕ} (h : (p:R)^n ∣ x-y) :
    ‖B.b x - B.b y‖ ≤ ‖(p:E)‖^n := by
  obtain ⟨z,hz⟩ := h
  rw [← map_sub,hz,map_mul,map_pow,map_natCast,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (B.bound z)

omit [Fact p.Prime] in
theorem compare {f g : ℕ → R} {x y : E}
    (hf : Tendsto (fun n ↦ B.b (f n)) atTop (𝓝 x))
    (hg : Tendsto (fun n ↦ B.b (g n)) atTop (𝓝 y))
    (h : ∀ n, (p:R)^(n+1) ∣ f n - g n) : x = y := by
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) B.small
  have hz : ‖x-y‖ ≤ 0 := le_of_tendsto_of_tendsto' (hf.sub hg).norm hu fun n ↦
    B.error ((pow_dvd_pow _ (Nat.le_succ n)).trans (h n))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

end Target
namespace System
variable [CharP S p] [CompleteSpace E] (D : System p A R S) (B : Target p R E)

theorem converges (x : WittVector p A) :
    ∃ z, Tendsto (fun n ↦ B.b (D.approx x n)) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric ‖(p:E)‖ 1 B.small
  intro n
  rw [dist_eq_norm,one_mul]
  exact B.error ((pow_dvd_pow _ (Nat.le_succ n)).trans (D.step_ghost x n))

def value (x : WittVector p A) := (D.converges B x).choose

theorem tends (x : WittVector p A) :
    Tendsto (fun n ↦ B.b (D.approx x n)) atTop (𝓝 (D.value B x)) :=
  (D.converges B x).choose_spec

theorem compatible (x : WittVector p A) (y : ℕ → WittVector p R)
    (h : ∀ n, WittVector.map D.q (y n) = WittVector.map (D.proj n) x) {z : E}
    (hz : Tendsto (fun n ↦ B.b (ghostComponent n (y n))) atTop (𝓝 z)) :
    D.value B x = z :=
  B.compare (D.tends B x) hz fun n ↦ D.any_lift (h n)

def theta : WittVector p A →+* E where
  toFun := D.value B
  map_zero' := by
    apply D.compatible B _ (fun _ ↦ 0) (by intro n; rw [map_zero,map_zero])
    simp only [map_zero]
    exact tendsto_const_nhds
  map_one' := by
    apply D.compatible B _ (fun _ ↦ 1) (by intro n; rw [map_one,map_one])
    simp only [map_one]
    exact tendsto_const_nhds
  map_add' x y := by
    apply D.compatible B _ (fun n ↦ D.lift x n + D.lift y n)
      (by intro n; rw [map_add,map_add,D.reduce,D.reduce])
    simp only [map_add]
    exact (D.tends B x).add (D.tends B y)
  map_mul' x y := by
    apply D.compatible B _ (fun n ↦ D.lift x n * D.lift y n)
      (by intro n; rw [map_mul,map_mul,D.reduce,D.reduce])
    simp only [map_mul]
    exact (D.tends B x).mul (D.tends B y)

theorem bound (x : WittVector p A) : ‖D.theta B x‖ ≤ 1 :=
  le_of_tendsto' (D.tends B x).norm fun n ↦ B.bound _

theorem on_tower (a : A) (b : ℕ → R) (h : ∀ n, D.q (b n) = D.proj n a)
    (u : ∀ n, b n ^ (p^n) = b 0) : D.theta B (teichmuller p a) = B.b (b 0) := by
  change D.value B _ = _
  apply D.compatible B _ (fun n ↦ teichmuller p (b n))
    (by intro n; rw [map_teichmuller,map_teichmuller,h])
  simp only [ghostComponent_teichmuller,u]
  exact tendsto_const_nhds

end System
end BUFM.Periods.GhostLifts

end
end


-- ThetaRigidity
section


/-! # Two elementary bounds for the canonical reduction

The forward implication between integrality and a norm bound follows from
the reverse implication and the vanishing of sufficiently small elements
in a nontrivial residue ring. The congruence argument only uses a decomposition
modulo the two generators of the residue ideal.
-/
noncomputable section
namespace BUFM.Periods.GhostLifts

universe u v w
set_option maxHeartbeats 1700000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] {E : Type w} [NormedField E]

theorem integral_bound [Nontrivial S] {K : Type*} [Field K] {i : R →+* K} (hi : Function.Injective i)
    (q : R →+* S) (b : K →+* E) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (lift : ∀ x : K, ‖b x‖ ≤ 1 → ∃ a : R, i a = x)
    (small : ∀ x : R, ‖b (i x)‖ ≤ r → q x = 0) (x : R) :
    ‖b (i x)‖ ≤ 1 := by
  by_contra! hx
  have he : i x ≠ 0 := fun h ↦ by rw [h,map_zero,norm_zero] at hx; exact (by norm_num : ¬ (1:ℝ) < 0) hx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ hx)
  have hy : ‖b ((i x)⁻¹ ^ n)‖ < r := by rw [map_pow,map_inv₀,norm_pow,norm_inv]; exact hn
  obtain ⟨a,ha⟩ := lift _ (hy.trans hr').le
  have hu : x^n * a = 1 := by
    apply hi
    rw [map_mul,map_pow,ha,← mul_pow,mul_inv_cancel₀ he,one_pow,map_one]
  have hz := small a (by rw [ha]; exact hy.le)
  have eq := congrArg q hu
  rw [map_mul,hz,mul_zero,map_one] at eq
  exact zero_ne_one eq

theorem unique_of_digits {ι : Type*} (u : ι → R) (δ : R) (p : ℕ)
    (write : ∀ w, ∃ z a b, w - u z - δ*a = (p:R)*b)
    (small : ‖(p:E)‖ < 1) (ultra : ∀ x y : E, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (f g : R →+* E) (hf : ∀ w, ‖f w‖ ≤ 1) (hg : ∀ w, ‖g w‖ ≤ 1)
    (h : ∀ z, f (u z) = g (u z)) (hδ : f δ = 0) (hδ' : g δ = 0) :
    f = g := by
  have hle (n : ℕ) (w : R) : ‖f w - g w‖ ≤ ‖(p:E)‖ ^ n := by
    induction n generalizing w with
    | zero =>
      rw [pow_zero,sub_eq_add_neg]
      exact (ultra _ _).trans (max_le (hf w) (by rw [norm_neg]; exact hg w))
    | succ n ih =>
      obtain ⟨z,a,b,hb⟩ := write w
      have e := congrArg f hb
      have e' := congrArg g hb
      rw [map_sub,map_sub,map_mul,hδ,zero_mul,sub_zero,map_mul,map_natCast,h] at e
      rw [map_sub,map_sub,map_mul,hδ',zero_mul,sub_zero,map_mul,map_natCast] at e'
      rw [show f w - g w = (p:E) * (f b - g b) by
        rw [mul_sub,← e,← e',sub_sub_sub_cancel_right],norm_mul,pow_succ']
      exact mul_le_mul_of_nonneg_left (ih b) (norm_nonneg _)
  ext w
  by_contra hne
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) small
  exact (not_le.mpr hn) (hle n w)

end BUFM.Periods.GhostLifts

end
end


-- PunctureFibre
section



/-! # Identifying every complex fibre with an algebraic geometric fibre -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra R A] [Algebra K A] [IsScalarTower K R A]
    {m : ℕ} [IsLocalization.Away ((X : K[X]) ^ m - 1) R]
namespace Param

variable [Algebra K ℂ] {Y : Type u} [TopologicalSpace Y] {S : Set ℂ}
    (f : Y ≃ (A →ₐ[K] ℂ)) (p : Y → S) (ht : ∀ y, f y (t K R A) = (p y).val)

theorem base_value {z : ℂ} (hz : divisor m z ≠ 0) :
    ∃ u : R →ₐ[K] ℂ, u (algebraMap K[X] R X) = z := by
  have hu : IsUnit ((aeval (R:=K) z).toRingHom ((X : K[X]) ^ m - 1)) := by
    apply isUnit_iff_ne_zero.mpr
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,map_sub,map_pow,aeval_X,map_one,
      divisor] using hz
  let φ := IsLocalization.Away.lift (S:=R) ((X : K[X]) ^ m - 1) hu
  have hev (a : K[X]) : φ (algebraMap K[X] R a) = (aeval z) a :=
    IsLocalization.Away.lift_eq (S:=R) _ hu _
  have hc (c : K) : φ (algebraMap K R c) = algebraMap K ℂ c := by
    rw [IsScalarTower.algebraMap_apply K K[X] R,hev]
    exact (aeval z).commutes c
  exact ⟨⟨φ,hc⟩,(hev _).trans (aeval_X _)⟩

include ht in
theorem below {z : S} (hz : divisor m z.val ≠ 0) :
    ∃ _i : Algebra R (ULift.{u} ℂ), Nonempty (Over p z ≃ (A →ₐ[R] ULift.{u} ℂ)) := by
  obtain ⟨u,hu⟩ := base_value (K:=K) (R:=R) hz
  let j : ℂ ≃+* ULift.{u} ℂ := ULift.ringEquiv.symm
  letI := (j.toRingHom.comp u.toRingHom).toAlgebra
  have hu' (r : R) : algebraMap R (ULift.{u} ℂ) r = j (u r) := rfl
  have h₁ (y : Over p z) (r : R) : f y.val (algebraMap R A r) = u r := by
    have he : p y.val = z := y.property
    have H : (f y.val).toRingHom.comp (algebraMap R A) = u.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers ((X : K[X]) ^ m - 1))
      apply Polynomial.ringHom_ext
      · intro a
        have h : algebraMap K[X] R (C a) = algebraMap K R a :=
          (IsScalarTower.algebraMap_apply K K[X] R a).symm
        simp only [RingHom.comp_apply,h,←IsScalarTower.algebraMap_apply K R A]
        exact ((f y.val).commutes _).trans (u.commutes _).symm
      exact (ht _).trans ((congrArg Subtype.val he).trans hu.symm)
    exact DFunLike.congr_fun H r
  let up (y : Over p z) : A →ₐ[R] ULift.{u} ℂ :=
    ⟨j.toRingHom.comp (f y.val).toRingHom,fun a ↦ congrArg j (h₁ _ a)⟩
  let down (g : A →ₐ[R] ULift.{u} ℂ) : A →ₐ[K] ℂ := {
    __ := j.symm.toRingHom.comp g.toRingHom
    commutes' := by
      intro c
      change j.symm (g (algebraMap K A c)) = _
      rw [IsScalarTower.algebraMap_apply K R A,g.commutes,hu',j.symm_apply_apply,u.commutes] }
  have hd (g : A →ₐ[R] ULift.{u} ℂ) : p (f.symm (down g)) = z := by
    apply Subtype.ext
    rw [←ht,f.apply_symm_apply]
    change j.symm (g (algebraMap R A (algebraMap K[X] R X))) = _
    rw [g.commutes,hu',j.symm_apply_apply,hu]
  refine ⟨inferInstance,⟨⟨up,fun g ↦ ⟨f.symm (down g),hd g⟩,?_,?_⟩⟩⟩
  · intro y
    exact Subtype.ext (show f.symm (down (up y)) = y.val from
      (congrArg f.symm (show down (up y) = f y.val from AlgHom.ext fun a ↦
        j.symm_apply_apply _)).trans (f.symm_apply_apply _))
  intro g
  apply AlgHom.ext
  intro a
  change j (f (f.symm (down g)) a) = g a
  rw [f.apply_symm_apply]
  exact j.apply_symm_apply _
end Param

end BUFM.OpenLine
end

end


-- FrameCut
section




/-! # Cutting a pure trace component by the frame entries -/
noncomputable section
namespace BUFM.Patch.FirstFrame
open Geometry IsLocalRing Curves
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
  {J : Type u} [Fintype J] {Y P : Ideal R} {d : ℕ}

/-- The bound is local at the selected prime. No unmixedness or
regularity of the entries is needed. -/
theorem cut (H : Heights.{u}) (z : J → R)
    (hp : P ∈ (Y ⊔ Ideal.span (Set.range z)).minimalPrimes)
    (lower : ∀ Q ∈ Y.minimalPrimes, Q ≤ P →
      ((d + Fintype.card J : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Q)) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  haveI := hp.1.1
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_minimalPrimes_le
    (show Y ≤ P from le_sup_left.trans hp.1.2)
  haveI := hQ.1.1
  let q := Ideal.Quotient.mk Q
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := IsLocalRing.of_surjective' q hs
  haveI := quot_complete q hs
  let F := Ideal.span (Set.range z)
  have ht : P ∈ ((Ideal.map q F).comap q).minimalPrimes := by
    rw [Ideal.comap_map_of_surjective' q hs F,show RingHom.ker q = Q from Ideal.mk_ker,sup_comm]
    refine ⟨⟨hp.1.1,sup_le hQP (le_sup_right.trans hp.1.2)⟩,?_⟩
    exact fun T hT h ↦ hp.2 ⟨hT.1,(sup_le_sup_right hQ.1.2 F).trans hT.2⟩ h
  rw [Ideal.comap_minimalPrimes_eq_of_surjective hs] at ht
  obtain ⟨P',hP',hpeq⟩ := ht
  obtain ⟨_,n,_,hn,_⟩ := H.chain Q
  let e := (Fintype.equivFin J).symm
  let b := (q ∘ z) ∘ e
  have he : equations b = Ideal.map q F := by
    rw [equations,show F = Ideal.span (Set.range z) from rfl,Ideal.map_span]
    rw [show b = (q ∘ z) ∘ e from rfl,e.surjective.range_comp,Set.range_comp]
  obtain ⟨c,hc,hnc⟩ := minimal_dimension H hn b he hP'
  let g := (Ideal.Quotient.mk P').comp q
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hs
  have hk : RingHom.ker g = P := by
    rw [show g = _ from rfl,←RingHom.comap_ker,Ideal.mk_ker]
    exact hpeq
  have ep : ringKrullDim (R ⧸ P) = c := by
    rw [←hk,ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hg)]
    exact hc
  have hh := lower Q hQ hQP
  rw [hn] at hh
  have hdn : d + Fintype.card J ≤ n := by exact_mod_cast hh
  rw [ep]
  exact_mod_cast (show d ≤ c by omega)
end BUFM.Patch.FirstFrame
end

end


-- ChebotarevCount
section



/-! # From the counting form of Chebotarev to exact arithmetic Frobenius -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open NumberField IntermediateField Reduction Marked InertialSupport Filter Topology
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

namespace ConjugacyDensity

/-- Normalization by the prime ideal theorem. Only a positive limit is used. -/
def positive (S : Set (Place K)) : Prop :=
  ∃ d : ℝ, 0 < d ∧ Tendsto
    (fun x : ℝ ↦ (({v ∈ S | (norm v : ℝ) ≤ x} : Set (Place K)).ncard : ℝ) *
      (Real.log x / x)) atTop (𝓝 d)

theorem positive.infinite {S : Set (Place K)} (h : positive S) : S.Infinite := by
  obtain ⟨d,hd,hl⟩ := h
  intro hf
  have ht : Tendsto (fun x : ℝ ↦ (S.ncard : ℝ) * (Real.log x / x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (S.ncard : ℝ))
  apply not_le_of_gt hd
  refine le_of_tendsto_of_tendsto hl ht ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.log_nonneg hx) (zero_le_one.trans hx))
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ ha ↦ ha.1) hf)

variable (E : Layer K) [FiniteDimensional K E]

/-- The Artin symbol at a prime downstairs specifies a conjugacy class. -/
def occurs (σ : E ≃ₐ[K] E) (v : Place K) : Prop :=
  ∃ τ : E ≃ₐ[K] E, v ∈ primesFor E (τ * σ * τ⁻¹)

theorem transport (σ τ : E ≃ₐ[K] E) (v : Place K)
    (h : v ∈ primesFor E (τ * σ * τ⁻¹)) : v ∈ primesFor E σ := by
  obtain ⟨P,hP,hu,hx⟩ := h
  let r := galRestrict (𝓞 K) K E (𝓞 E)
  let t := r τ
  refine ⟨P.comap t.toRingEquiv.toRingHom, hP.comap _, ?_, ?_⟩
  · rw [← hu]
    ext x
    change t (algebraMap (𝓞 K) (𝓞 E) x) ∈ P ↔ algebraMap (𝓞 K) (𝓞 E) x ∈ P
    rw [t.commutes]
  intro x
  change t (r σ x - x ^ norm v) ∈ P
  have eq : r (τ * σ * τ⁻¹) * r τ = r τ * r σ := by
    rw [← map_mul,← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  have he : r (τ * σ * τ⁻¹) (t x) = t (r σ x) :=
    congrArg (fun f : (𝓞 E) ≃ₐ[𝓞 K] (𝓞 E) ↦ f x) eq
  rw [map_sub,map_pow,← he]
  exact hx (t x)

end ConjugacyDensity

/-- The primes in one conjugacy class have positive density. The set may be
taken to consist exclusively of unramified primes. -/
def ConjugacyDensity (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (E : Layer K) [FiniteDimensional K E] [IsGalois K E] (σ : E ≃ₐ[K] E),
    ∃ S : Set (Place K), ConjugacyDensity.positive S ∧ ∀ v ∈ S, ConjugacyDensity.occurs E σ v

theorem ConjugacyDensity.exact (h : ConjugacyDensity K) : InfiniteFrobenius K := by
  intro E _ _ σ
  obtain ⟨S,hs,hv⟩ := h E σ
  apply hs.infinite.mono
  intro v hmem
  obtain ⟨τ,ht⟩ := hv v hmem
  exact ConjugacyDensity.transport E σ τ v ht

end BUFM.Primes.IntegralLevels
end

end


-- CyclicBoundary
section



/-! # Finite characters and independence of the rational lift in the Brauer class -/
noncomputable section
namespace BUFM.Primes.NormSymbol.IntegralBoundary
open Primes CompactSupport CompactSupport.Segment Reduction
open Catalogue.CompactSecond.FiniteRing
open scoped Classical
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 310000

/-- A discrete character of a compact group comes from a cyclic group.
The denominator is precisely the order of its image. -/
theorem denominator {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (ψ : G → CompactSupport.Circle) (hm : ∀ g t, ψ (g*t) = ψ g + ψ t)
    (hl : IsLocallyConstant ψ) :
    ∃ (n : ℕ) (_ : NeZero n) (χ : G →* Multiplicative (ZMod n)), IsLocallyConstant χ ∧
      Function.Surjective χ ∧ ∀ x, fraction n (χ x).toAdd = ψ x := by
  let f : G →* Multiplicative CompactSupport.Circle :=
    MonoidHom.mk' (fun x ↦ .ofAdd (ψ x)) (fun g t ↦ congrArg Multiplicative.ofAdd (hm g t))
  letI : Fintype f.range := (hl.comp Multiplicative.ofAdd).range_finite.fintype
  let n := Nat.card f.range
  have hn : 0 < n := Nat.card_pos
  letI : NeZero n := ⟨hn.ne'⟩
  have ann (x : f.range) : n • x.val.toAdd = 0 :=
    congrArg (fun y : f.range ↦ y.val.toAdd) (pow_card_eq_one' (x:=x))
  have exists_num (x : f.range) : ∃ a : ZMod n, fraction n a = x.val.toAdd := by
    obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (cyclic_range hn (ann x))
    exact ⟨(z : ZMod n),(integer_fraction n z).trans hz⟩
  choose num eq using exists_num
  have hi : Function.Injective num := by
    intro x y h
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    rw [← eq,← eq,h]
  have hs : Function.Surjective num := by
    exact ((Fintype.bijective_iff_injective_and_card num).mpr
      ⟨hi,by rw [ZMod.card]; exact (Nat.card_eq_fintype_card (α:=f.range)).symm⟩).2
  let χ : G →* Multiplicative (ZMod n) := MonoidHom.mk'
    (fun x ↦ .ofAdd (num (f.rangeRestrict x))) (by
      intro g t
      apply Multiplicative.toAdd.injective
      apply fraction_injective n
      change fraction n (num (f.rangeRestrict (g*t))) =
        fraction n (num (f.rangeRestrict g) + num (f.rangeRestrict t))
      rw [map_add,eq,eq,eq]
      exact hm g t)
  have he (x : G) : fraction n (χ x).toAdd = ψ x := eq _
  refine ⟨n,inferInstance,χ,?_,?_,he⟩
  · rw [IsLocallyConstant.iff_eventually_eq] at hl ⊢
    intro x
    filter_upwards [hl x] with y hy
    apply Multiplicative.toAdd.injective
    apply fraction_injective n
    rw [he,he,hy]
  intro x
  obtain ⟨⟨_,g,rfl⟩,hg⟩ := hs x.toAdd
  exact ⟨g,Multiplicative.toAdd.injective hg⟩

variable {K : Type u} [Field K]
local notation "D" => MonoidHom.id (GK K)

/-- Changing a locally constant lift changes the cocycle by an explicit boundary. -/
theorem lift_independent (a : Kˣ) (b c : GK K → ℚ)
    (hb : IsLocallyConstant b) (hc : IsLocallyConstant c)
    (he : ∀ g, (b g : CompactSupport.Circle) = (c g : CompactSupport.Circle))
    (z t : ZTwo (algebraic D))
    (hz : ∀ g h, ∃ m : ℤ, b g + b h - b (g*h) = m ∧
      z.val g h = m • (Additive.ofMul (scalar a) : Scalars K))
    (ht : ∀ g h, ∃ m : ℤ, c g + c h - c (g*h) = m ∧
      t.val g h = m • (Additive.ofMul (scalar a) : Scalars K)) :
    qTwo _ z = qTwo _ t := by
  have hd (g : GK K) : ∃ k : ℤ, (k:ℚ) = b g - c g := by
    have h : ((b g - c g : ℚ) : CompactSupport.Circle) = 0 := by
      rw [AddCircle.coe_sub,he,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℚ)).mp h
    exact ⟨k,by simpa only [zsmul_eq_mul,mul_one] using hk⟩
  choose k hk using hd
  have hl : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq] at hb hc ⊢
    intro x
    filter_upwards [hb x,hc x] with y hy hz'
    suffices h : (k y : ℚ) = k x from Int.cast_injective h
    rw [hk,hk,hy,hz']
  let u : Scalars K := .ofMul (scalar a)
  have hu (g : GK K) : algebraic D g u = u := by
    apply sc_injective
    exact (actOn g).commutes a.val
  rw [← sub_eq_zero,← map_sub,qTwo,zero_iff]
  refine ⟨fun g ↦ k g • u, hl.comp (fun m ↦ m • u),?_⟩
  funext g h
  obtain ⟨i,hi,hi'⟩ := hz g h
  obtain ⟨j,hj,hj'⟩ := ht g h
  have eq : i - j = k g + k h - k (g*h) := by
    suffices h : ((i-j:ℤ) : ℚ) = ((k g+k h-k (g*h):ℤ):ℚ) from Int.cast_injective h
    rw [Int.cast_sub,Int.cast_sub,Int.cast_add,hk,hk,hk,← hi,← hj]
    abel
  change z.val g h - t.val g h = k g • u + algebraic D g (k h • u) - k (g*h) • u
  rw [hi',hj',map_zsmul,hu,← sub_smul,eq,sub_smul,add_smul]

end BUFM.Primes.NormSymbol.IntegralBoundary
end
#print axioms BUFM.Primes.NormSymbol.IntegralBoundary.lift_independent

end


-- PrincipalCharacters
section



/-! # Descent of a finite residual-trivial character through the tame residue quotient -/
noncomputable section
namespace BUFM.TameGeometry.ResidueDescent
open IsLocalRing Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 1000000
variable {R A : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [IsLocalRing A] {p ℓ : ℕ}

/-- Principal units are divisible by every integer invertible in the residue field. -/
theorem root_principal {m : ℕ} (hm : (m : ResidueField R) ≠ 0) {x : Rˣ}
    (hx : residue R x.val = 1) : ∃ y : Rˣ, y^m = x := by
  let f : R[X] := X^m - C x.val
  have hf : f.Monic := monic_X_pow_sub_C _ (by intro h; exact hm (by rw [h,Nat.cast_zero]))
  have he : f.eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f,hx]
  have hd : IsUnit (residue R (f.derivative.eval 1)) := by
    unfold f
    rw [isUnit_iff_ne_zero,derivative_sub,derivative_X_pow,derivative_C,sub_zero,
      eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,map_natCast]
    exact hm
  obtain ⟨a,ha,h⟩ := HenselianRing.is_henselian (I:=maximalIdeal R) f hf 1 he hd
  rw [← residue_eq_zero_iff,map_sub,map_one,sub_eq_zero] at h
  have hv := (residue_ne_zero_iff_isUnit _).mp (h.trans_ne one_ne_zero)
  refine ⟨hv.unit,Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val,hv.unit_spec]
  simpa only [Polynomial.IsRoot.def,f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using ha

theorem factors {G : Type*} [CommGroup G] (f : Rˣ →* G) {m : ℕ}
    (hm : (m : ResidueField R) ≠ 0) (hf : ∀ u, f u ^ m = 1)
    (x y : Rˣ) (h : residue R x.val = residue R y.val) : f x = f y := by
  have hd : residue R (x / y).val = 1 := by
    change (Units.map (residue R).toMonoidHom (x/y)).val = 1
    have e : Units.map (residue R).toMonoidHom x = Units.map (residue R).toMonoidHom y :=
      Units.ext h
    rw [_root_.map_div,e,div_self',Units.val_one]
  obtain ⟨u,hu⟩ := root_principal hm hd
  apply div_eq_one.mp
  rw [← _root_.map_div,← hu,map_pow,hf]

variable [Fact p.Prime] [Fact ℓ.Prime] [CharP (ResidueField R) ℓ] [CharP (ResidueField A) p]

theorem descends (hne : ℓ ≠ p) (χ : Rˣ →* Aˣ) (hr : ∀ u, residue A (χ u).val = 1)
    (hχ : (Set.range χ).Finite) (x y : Rˣ)
    (h : residue R x.val = residue R y.val) : χ x = χ y := by
  letI : Fintype χ.range := hχ.fintype
  have hℓ : (ℓ : ResidueField A) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).not.mpr hne.symm)
  have hm : (Nat.card χ.range : ResidueField R) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ ℓ]
    intro hd
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' ℓ hd
    have ht : z.val ^ ℓ = 1 := by
      rw [← hz]
      exact congrArg Subtype.val (pow_orderOf_eq_one z)
    have hu : residue A z.val.val = 1 := by
      obtain ⟨u,hu⟩ := z.property
      rw [← hu,hr]
    have hz' : z = 1 := Subtype.ext (PositiveBG.tame_identity hℓ ht hu)
    rw [hz',orderOf_one] at hz
    exact (Fact.out : ℓ.Prime).ne_one hz.symm
  exact factors χ hm (fun u ↦ congrArg Subtype.val (pow_card_eq_one' (x:=χ.rangeRestrict u))) x y h

section
variable [Finite (ResidueField R)]

omit [Fact p.Prime] [Fact ℓ.Prime] [CharP (ResidueField R) ℓ] [CharP (ResidueField A) p] in
theorem same_residue (L : Rˣ →* (ResidueField R)ˣ) (hl : Function.Surjective L)
    (x y : Rˣ) (h : L x = L y) : residue R x.val = residue R y.val := by
  letI := Fintype.ofFinite (ResidueField R)
  have hm : (Nat.card (ResidueField R)ˣ : ResidueField R) ≠ 0 := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,Nat.cast_sub Fintype.card_pos,
      FiniteField.cast_card_eq_zero,Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  let r : Rˣ →* (ResidueField R)ˣ := Units.map (residue R).toMonoidHom
  have hr : Function.Surjective r := by
    intro z
    obtain ⟨u,hu⟩ := residue_surjective z.val
    have t := (residue_ne_zero_iff_isUnit _).mp (hu.trans_ne z.ne_zero)
    exact ⟨t.unit,Units.ext hu⟩
  choose s hs using hr
  have E (u : Rˣ) : L (s (r u)) = L u :=
    factors L hm (fun z ↦ pow_card_eq_one' (x:=L z)) _ _ (congrArg Units.val (hs (r u)))
  have onto : Function.Surjective (L ∘ s) := by
    intro z
    obtain ⟨u,rfl⟩ := hl z
    exact ⟨r u,E u⟩
  have inj := (Finite.injective_iff_surjective).mpr onto
  exact congrArg Units.val (inj ((E x).trans (h.trans (E y).symm)))

/-- The chosen primitive tame coordinate need not be the canonical reduction. -/
theorem factor_via (hne : ℓ ≠ p) (L : Rˣ →* (ResidueField R)ˣ)
    (hl : Function.Surjective L) (χ : Rˣ →* Aˣ) (hr : ∀ u, residue A (χ u).val = 1)
    (hχ : (Set.range χ).Finite) :
    ∃ f : (ResidueField R)ˣ →* Aˣ, (∀ u, f (L u) = χ u) ∧ ∀ z, residue A (f z).val = 1 := by
  have hl' := hl
  choose s hs using hl'
  have eq (x y : Rˣ) (h : L x = L y) : χ x = χ y :=
    descends hne χ hr hχ x y (same_residue L hl x y h)
  refine ⟨MonoidHom.mk' (χ ∘ s) ?_,fun u ↦ eq _ _ (hs _),fun z ↦ hr _⟩
  intro x y
  change χ (s (x*y)) = χ (s x) * χ (s y)
  rw [← map_mul]
  exact eq _ _ (by rw [hs,map_mul,hs,hs])

end
end BUFM.TameGeometry.ResidueDescent
end
#print axioms BUFM.TameGeometry.ResidueDescent.descends

end


-- WittRegular
section



/-! # Lifting nonzero divisors through the Witt filtration -/

noncomputable section
namespace BUFM.Periods.WittRegular
open WittVector
set_option maxHeartbeats 1400000
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

theorem cancel_prime {x : WittVector p R} (h : (p : WittVector p R) * x = 0) : x = 0 := by
  rw [mul_comm] at h
  exact eq_zero_of_p_mul_eq_zero _ h

theorem prime_regular : IsLeftRegular (p : WittVector p R) := by
  intro x y e
  change (p : WittVector p R) * x = p * y at e
  exact sub_eq_zero.mp (cancel_prime (by rw [mul_sub,e,sub_self]))

theorem lift {a : WittVector p R} (ha : ∀ x, constantCoeff a * x = 0 → x = 0) :
    IsLeftRegular a := by
  have hd (n : ℕ) {x : WittVector p R} (hx : a * x = 0) :
      (p:WittVector p R)^n ∣ x := by
    induction n generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have hz : (p:WittVector p R) ∣ x := by
        rw [← Ideal.mem_span_singleton,mem_span_p_iff_coeff_zero_eq_zero,← constantCoeff_apply]
        exact ha _ (by rw [← map_mul,hx,map_zero])
      obtain ⟨y,rfl⟩ := hz
      rw [mul_left_comm] at hx
      rw [pow_succ']
      exact mul_dvd_mul dvd_rfl (ih (cancel_prime hx))
  intro x y e
  have he : a * (x-y) = 0 := by
    rw [mul_sub,sub_eq_zero]
    exact e
  apply sub_eq_zero.mp
  apply WittVector.ext
  intro n
  rw [zero_coeff]
  exact (mem_span_p_pow_iff_le_coeff_eq_zero _ (n+1)).mp
    (Ideal.mem_span_singleton.mpr (hd _ he)) n (Nat.lt_succ_self _)

end BUFM.Periods.WittRegular

end
end
