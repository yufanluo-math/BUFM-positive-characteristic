import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import CoreBatch10573
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Artinian.Ring
import CoreBatch10571
import CoreBatch10558
import CoreBatch10342
import CoreBatch10281
import CoreBatch10333
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Etale.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic


-- RedQIntegral
section




/-! # A single integral primitive element for the finite extension of fraction fields -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart

variable {k R A B K F : Type u} [Field k] [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A]
    [CommRing B] [Field K] [Field F]


variable [Algebra R K] [IsFractionRing R K] [Algebra A F] [IsFractionRing A F]
    [Algebra R F] [IsScalarTower R A F] [Algebra K F] [IsScalarTower R K F]

variable [Module.Finite R A]

include A in
theorem field_finite (hi : Injective (algebraMap R F)) : FiniteDimensional K F := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=R) (M:=A)
  have h : (Ideal.span ({1} : Set A) : Set A) ⊆ Submodule.span R (Set.range v) := by
    rw [hv]
    exact fun _ _ ↦ Submodule.mem_top
  have e := IsFractionRing.ideal_span_singleton_map_subset R (K:=K) hi h
  rw [map_one,Ideal.span_singleton_one] at e
  change Module.Finite K F
  constructor
  rw [Submodule.fg_iff_exists_fin_generating_family]
  refine ⟨n,(algebraMap A F) ∘ v,?_⟩
  rw [Set.range_comp]
  exact top_unique fun x _ ↦ e (show x ∈ (⊤ : Ideal F) from trivial)

theorem multiple (z : F) :
    ∃ y : A, ∃ r : R, r ≠ 0 ∧ algebraMap R F r * z = algebraMap A F y := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=A) z
  obtain ⟨y,r,hr,hy⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul R a (nonZeroDivisors.ne_zero hb)
  refine ⟨y,r,hr,?_⟩
  rw [← mul_div_assoc,div_eq_iff
    ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb))]
  rw [IsScalarTower.algebraMap_apply R A F,← map_mul,← Algebra.smul_def,hy,map_mul,mul_comm]

theorem generator [CharZero K] (hi : Injective (algebraMap R F)) :
    ∃ y : A, ∀ z : F, ∃ p : K[X], aeval (algebraMap A F y) p = z := by
  haveI := field_finite (A:=A) (K:=K) hi
  let p := Field.powerBasisOfFiniteOfSeparable K F
  obtain ⟨y,r,hr,hy⟩ := multiple (R:=R) (A:=A) p.gen
  let c := (algebraMap R K r)⁻¹
  have hc : algebraMap K F c * algebraMap A F y = p.gen := by
    rw [← hy,map_inv₀,← IsScalarTower.algebraMap_apply R K F,inv_mul_cancel_left₀
      ((map_ne_zero_iff _ hi).mpr hr)]
  refine ⟨y,fun z ↦ ?_⟩
  obtain ⟨q,hq⟩ := p.exists_eq_aeval' z
  refine ⟨q.comp (C c * X),?_⟩
  rw [aeval_comp,map_mul,aeval_C,aeval_X,hc,hq]

end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQClear
section





/-! # Clearing primitive-element expressions with one common denominator -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart

variable {k R A B K F : Type u} [Field k] [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A]
    [CommRing B] [Field K] [Field F]


variable [Algebra R K] [IsFractionRing R K] [Algebra A F] [IsFractionRing A F]
    [Algebra R F] [IsScalarTower R A F] [Algebra K F] [IsScalarTower R K F]

theorem single (y a : A) {p : K[X]} (h : aeval (algebraMap A F y) p = algebraMap A F a) :
    ∃ r : R, r ≠ 0 ∧ ∃ q : R[X], aeval y q = algebraMap R A r * a := by
  let i := algebraMap R K
  letI := (mapRingHom i).toAlgebra
  haveI := Polynomial.isLocalization (R⁰) K
  obtain ⟨⟨q,d⟩,hd⟩ := IsLocalization.surj ((R⁰).map C) p
  obtain ⟨r,hr,he⟩ := d.property
  change p * mapRingHom i d.val = mapRingHom i q at hd
  rw [← he,coe_mapRingHom,map_C] at hd
  refine ⟨r,nonZeroDivisors.ne_zero hr,q,?_⟩
  apply IsFractionRing.injective A F
  rw [← aeval_algebraMap_apply,← aeval_map_algebraMap K]
  change aeval _ (q.map i) = _
  rw [← hd,map_mul,aeval_C,h,map_mul,← IsScalarTower.algebraMap_apply R A F,
    ← IsScalarTower.algebraMap_apply R K F,mul_comm]

theorem common [Module.Finite R A] (y : A)
    (h : ∀ a : A, ∃ r : R, r ≠ 0 ∧ ∃ q : R[X], aeval y q = algebraMap R A r * a) :
    ∃ r : R, r ≠ 0 ∧ ∀ a : A, ∃ q : R[X], aeval y q = algebraMap R A r * a := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=R) (M:=A)
  choose r hr q hq using fun i ↦ h (v i)
  let d := ∏ i, r i
  refine ⟨d,Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hr i),fun a ↦ ?_⟩
  have ha : a ∈ Submodule.span R (Set.range v) := hv.symm ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    exact ⟨q i * C b,by rw [map_mul,aeval_C,hq,show d = r i * b from hb,map_mul]; ac_rfl⟩
  | zero => exact ⟨0,by rw [map_zero,mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact ⟨p+q,by rw [map_add,hp,hq,mul_add]⟩
  | smul c x _ hx =>
    obtain ⟨p,hp⟩ := hx
    exact ⟨C c * p,by rw [map_mul,aeval_C,hp,Algebra.smul_def]; ac_rfl⟩

end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQPrimitive
section


/-! # A primitive integral model with a uniform denominator -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart

variable {k R A B K F : Type u} [Field k] [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A]
    [CommRing B] [Field K] [Field F]


theorem primitive [CharZero R] [Module.Finite R A] (hi : Injective (algebraMap R A)) :
    ∃ y : A, ∃ r : R, r ≠ 0 ∧ ∀ a : A, ∃ q : R[X], aeval y q = algebraMap R A r * a := by
  let K := FractionRing R
  let F := FractionRing A
  have h : Injective (algebraMap R F) := by
    rw [IsScalarTower.algebraMap_eq R A F]
    exact (IsFractionRing.injective A F).comp hi
  let j : K →+* F := IsFractionRing.lift h
  letI := j.toAlgebra
  haveI : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq
    fun x ↦ (IsFractionRing.lift_algebraMap (K:=K) h x).symm
  obtain ⟨y,hy⟩ := generator (K:=K) (A:=A) h
  refine ⟨y,common y ?_⟩
  intro a
  obtain ⟨p,hp⟩ := hy (algebraMap A F a)
  exact single y a hp

end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMPair
section




/-! # Generation by the two subfields of a compositum -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module IntermediateField
variable {K E N L Ω : Type u} [Field K] [Field E] [Field N] [Field L] [Field Ω]
  [Algebra K E] [Algebra K N] [Algebra K L] [Algebra K Ω]

def PairSpans (e : E →ₐ[K] L) (d : N →ₐ[K] L) : Prop :=
  ∀ H : IntermediateField K L, (∀ x, e x ∈ H) → (∀ x, d x ∈ H) → ∀ x : L, x ∈ H

theorem pair_spans (U V : IntermediateField K Ω) :
    PairSpans (inclusion (le_sup_left : U ≤ U ⊔ V))
      (inclusion (le_sup_right : V ≤ U ⊔ V)) := by
  intro H he hd x
  let f := (U ⊔ V).val
  have hf : U ⊔ V ≤ H.map f := by
    apply sup_le
    · intro u hu
      exact ⟨_,he ⟨u,hu⟩,rfl⟩
    · intro v hv
      exact ⟨_,hd ⟨v,hv⟩,rfl⟩
  obtain ⟨y,hy,e⟩ := hf x.property
  rwa [← show y = x from f.injective e]

theorem PairSpans.all {e : E →ₐ[K] L} {d : N →ₐ[K] L} (h : PairSpans e d)
    (P : L → Prop) (he : ∀ x, P (e x)) (hd : ∀ x, P (d x))
    (ha : ∀ {x y}, P x → P y → P (x+y)) (hm : ∀ {x y}, P x → P y → P (x*y))
    (hi : ∀ {x}, P x → P x⁻¹) : ∀ x, P x := by
  let H : IntermediateField K L :=
    { carrier := {x | P x}
      algebraMap_mem' := fun k ↦ (e.commutes k) ▸ he (algebraMap K E k)
      add_mem' := ha
      mul_mem' := hm
      inv_mem' := fun _ ↦ hi
      one_mem' := (map_one e) ▸ he 1
      zero_mem' := (map_zero e) ▸ he 0 }
  exact h H he hd

theorem disjoint_rank {U V W : IntermediateField K Ω}
    [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    (hu : U.LinearDisjoint W) (hv : V.LinearDisjoint ↥(U ⊔ W)) :
    (U ⊔ V).LinearDisjoint W := by
  have hvu : V.LinearDisjoint U := hv.of_le_right le_sup_left
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  rw [hvu.symm.finrank_sup,show (U ⊔ V) ⊔ W = V ⊔ (U ⊔ W) by ac_rfl,
    hv.finrank_sup,hu.finrank_sup]
  ac_rfl

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedNConstants
section



/-! # Lifting finite constants out of all residue fields -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx.Residue
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
variable {k E B R : Type u} [Field k] [Field E] [Algebra k E]
  [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] [Finite k]

theorem nil_section (k R : Type u) [Field k] [Finite k] [CommRing R] [Algebra k R]
    [Finite R] : Nonempty ((R ⧸ nilradical R) →ₐ[k] R) := by
  letI := Fintype.ofFinite k
  obtain ⟨m,hm⟩ := IsArtinianRing.isNilpotent_nilradical (R:=R)
  let φ := FiniteField.frobeniusAlgHom k R ^ m
  refine ⟨Ideal.Quotient.liftₐ _ φ ?_⟩
  intro x hx
  have h := Ideal.pow_mem_pow hx m
  change nilradical R ^ m = ⊥ at hm
  rw [hm,Ideal.mem_bot] at h
  dsimp only [φ]
  rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate]
  exact pow_eq_zero_of_le
    (Nat.lt_pow_self (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial k))).le h

theorem constants [Finite R]
    (h : ∀ I : MaximalSpectrum R, Nonempty (E →ₐ[k] (R ⧸ I.asIdeal))) :
    Nonempty (E →ₐ[k] R) := by
  let e : (R ⧸ nilradical R) ≃ₐ[k] ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal :=
    { IsArtinianRing.quotNilradicalEquivPi R with commutes' := fun _ ↦ rfl }
  let f := Pi.algHom k (fun I : MaximalSpectrum R ↦ R ⧸ I.asIdeal)
    (fun I ↦ Classical.choice (h I))
  obtain ⟨g⟩ := nil_section k R
  exact ⟨g.comp (e.symm.toAlgHom.comp f)⟩

end BUFM.PositiveBG.Specialization.Approx.Residue
end

end


-- RedGValuationBase
section

/-! # A valuation curve on which the uniformizer survives is finite and faithful -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open IsDiscreteValuationRing

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [IsDomain D] [IsDiscreteValuationRing D]
    [IsAdicComplete (maximalIdeal D) D] [Finite (ResidueField D)]

theorem curve_finite {f : O →+* D} [IsLocalHom f] {t : O} (ht : Irreducible t)
    (h : f t ≠ 0) : f.Finite ∧ Function.Injective f := by
  have ht' : t ∈ maximalIdeal O := by
    rw [(irreducible_iff_uniformizer t).mp ht,Ideal.mem_span_singleton]
  constructor
  · apply Series.finite_radical
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hp
    have hn : P ≠ ⊥ := by
      intro he
      have hh := hp.1 (Ideal.mem_map_of_mem f ht')
      rw [he] at hh
      exact h hh
    exact (eq_maximalIdeal (hp.2.isMaximal hn)).symm.le
  · rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hn
    have he := eq_maximalIdeal ((RingHom.ker_isPrime f).isMaximal hn)
    exact h (show t ∈ RingHom.ker f by rwa [he])

variable [Algebra O R] [Algebra O K] [IsLocalRing R] [IsLocalRing K]
    [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R] [IsDomain R]

omit [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] in
theorem approximable_flat (h : Approximable O K) (hr : Module.Flat O R) :
    Module.Flat O (Completed O R K) := by
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro n f x hx
  by_cases h₀ : ∀ i, f i = 0
  · refine ⟨n,fun i j ↦ if i = j then (1:O) else 0,x,?_,?_⟩
    · intro i; simp [ite_smul]
    intro i; simp [h₀]
  push_neg at h₀
  obtain ⟨k,hk⟩ := h₀
  obtain ⟨j,_,hj⟩ := divides_all f Finset.univ ⟨k,Finset.mem_univ _⟩
  choose c hc using fun i ↦ hj i (Finset.mem_univ _)
  have hn : f j ≠ 0 := fun he ↦ hk (by rw [hc k,he,zero_mul])
  apply relation f c x j hc
  have ha : f j • ∑ i, c i • x i = 0 := by
    rw [Finset.smul_sum]
    simp only [← mul_smul, ← hc]
    exact hx
  apply h.separates
  intro φ
  have hh := congrArg (probe R φ) ha
  rw [map_smul,map_zero,Algebra.smul_def] at hh
  exact (mul_eq_zero.mp hh).resolve_left (fun e ↦ hn ((injective_of_flat hr) (e.trans (map_zero _).symm)))

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGGenericCurve
section



/-! # Geometric integrality on the coefficient-injective curve locus -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}
variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [Algebra O R] [Algebra O K] [IsLocalRing R] [IsLocalRing K]
    [IsLocalHom (algebraMap O R)] [IsLocalHom (algebraMap O K)]
    [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal K) K]
    [IsNoetherianRing R] [IsNoetherianRing K] [Finite (ResidueField R)]

omit [IsNoetherianRing R] [Finite (ResidueField R)] in
theorem generic_nonvanishing [Algebra O A]
    [IsDomain D] [IsDiscreteValuationRing D] [IsAdicComplete (maximalIdeal D) D]
    [Finite (ResidueField D)] (hg : GenericIntegral O K)
    {x y : Completed O R K ⊗[O] A} (φ ψ : Test O K) (f : R ⊗[O] A →+* D)
    (hf : IsLocalHom (f.comp (firstMap O R A))) {t : O} (ht : Irreducible t)
    (hx : f (readTest R A φ x) ≠ 0) (hy : f (readTest R A ψ y) ≠ 0)
    (hz : f (algebraMap O (R ⊗[O] A) t) ≠ 0) : x * y ≠ 0 := by
  let i := (f.comp (firstMap O R A)).comp (algebraMap O R)
  haveI : IsLocalHom i := RingHom.isLocalHom_comp _ _
  have h : i t ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply O R (R ⊗[O] A)] at hz
    exact hz
  obtain ⟨hi,hin⟩ := curve_finite ht h
  letI := i.toAlgebra
  haveI : Module.Finite O D := hi
  haveI : FaithfulSMul O D := (faithfulSMul_iff_algebraMap_injective O D).mpr hin
  haveI : IsLocalHom (algebraMap O D) := inferInstanceAs (IsLocalHom i)
  haveI : IsDomain (K ⊗[O] D) := hg D
  let e := Algebra.TensorProduct.comm O D K
  haveI : IsDomain (D ⊗[O] K) := Function.Injective.isDomain e e.injective
  let l : R ⊗[O] A →ₐ[O] D := {f with commutes' := fun _ ↦ rfl}
  obtain ⟨g,hg'⟩ := specialize_read (K:=K) l hf
  have h₁ : g x ≠ 0 := fun e ↦ hx (by
    change l (readTest R A φ x) = 0
    rw [←hg',e,map_zero])
  have h₂ : g y ≠ 0 := fun e ↦ hy (by
    change l (readTest R A ψ y) = 0
    rw [←hg',e,map_zero])
  intro he
  exact mul_ne_zero h₁ h₂ (by rw [←map_mul,he,map_zero])

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGGenericClosed
section

/-! # Integrality after finite extensions for approximable coefficient algebras -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}
variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [Algebra O R] [Algebra O K] [IsLocalRing R] [IsLocalRing K]
    [IsLocalHom (algebraMap O R)] [IsLocalHom (algebraMap O K)]
    [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal K) K]
    [IsNoetherianRing R] [IsNoetherianRing K] [Finite (ResidueField R)]

theorem generic_closed (h : Approximable O K) (fr : Module.Flat O R)
    (hr : GenericIntegral O R) (hk : GenericIntegral O K) :
    GenericIntegral O (Completed O R K) := by
  intro A _ _ _ _ _ _ _ _ _
  haveI : Nontrivial (Completed O R K) := h.nontrivial
  haveI : IsDomain (R ⊗[O] A) := hr A
  have hi : Function.Injective (algebraMap O (R ⊗[O] A)) := injective_of_flat inferInstance
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hz : algebraMap O (R ⊗[O] A) t ≠ 0 := fun e ↦ ht.ne_zero (hi (e.trans (map_zero _).symm))
  refine @NoZeroDivisors.to_isDomain _ _ inferInstance ?_
  constructor
  intro x y he
  by_contra! hxy
  obtain ⟨φ,hφ⟩ := h.detect hxy.1
  obtain ⟨ψ,hψ⟩ := h.detect hxy.2
  obtain ⟨_,_,f,hf,hx,hy,hz'⟩ := pair_curve hφ hψ hz
  exact generic_nonvanishing hk φ ψ f hf ht hx hy hz' he

omit [IsLocalHom (algebraMap O R)] [IsLocalHom (algebraMap O K)]
    [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal K) K]
    [IsNoetherianRing R] [IsNoetherianRing K] [Finite (ResidueField R)] in
theorem mixed_integral [CharZero O] [IsDomain R]
    (sr : SameResidue (algebraMap O R)) (sk : SameResidue (algebraMap O K))
    (h : Approximable O K) (fr : Module.Flat O R)
    (hr : AllExtensions O R) (hk : AllExtensions O K) :
    Module.Flat O (Completed O R K) ∧ AllExtensions O (Completed O R K) := by
  obtain ⟨nr,cr,lr,_,br⟩ := sr
  obtain ⟨nk,ck,lk,_⟩ := sk
  haveI : Finite (ResidueField R) := Finite.of_surjective _ br
  exact ⟨approximable_flat h fr,on_integers (extension_test.mp (generic_closed h fr
    (extension_test.mpr (on_models hr)) (extension_test.mpr (on_models hk))))⟩

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- SGPencil
section





/-! # The matching curve obtained from the two coefficient systems -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {Q : FieldView L N} {x : GK L}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L}
    {k : Type u} [CommRing k] [IsLocalRing k] {f : ResidueField U.D.D →+* ResidueField k}
    {D' : Dwork.Numbers} {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ₀ : N} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁] [Finite k₁]
    {P₀ : LinePaths pr D'.m}
namespace AuxiliaryCM
open Completions SinglePlace Requirements Dwork.Matching Dwork.Binary AuxiliaryPrime Specialization
namespace Realization
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 6000000
variable {A₀ : Spectra.{u}} {Λ : CoefficientTheory.{u}} {Z₀ : Parameters.{u}}
    {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

omit [NumberField L] [NumberField N] in
theorem signed_curve_sections (h : ParameterLaws Z₀ Λ A₀) (hc : Z₀.characters)
    (hp : p = 2) (hi : Nonreal N) (hP : P₀.Classifies)
    (Z : Comparison.FermatPair e₀ pr Q.emb (component η) D₀ D₁) (hz : Z.atZero = P₀.zero)
    (hs : OnSections (σ := component η) Λ Z₀ Q P₀ e₀ ζ₀ ℓ D₀ D₁ Z.loops)
    (C : (⟨D₀,Y.want (η.pull pr) f,D₁,A₁.S⟩ : Dwork.Matching.Comparison _ _ _ _).Cover pr.ker) :
    SignedCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z := by
  have hX : ∃ T : C.Scheme Z.atZero D'.m, ∀ {H : Type u} [Field H] [NumberField H] [Algebra L H]
      (w : FieldView L H) (u : T.X.A →ₐ[L] H),
      ∃ ht : u T.X.t ^ D'.m ≠ 1, (T.sectionAt w u).sectionMap = P₀.path w (u T.X.t) ht := by
    rw [hz]
    exact ⟨hP.scheme C,fun {_} _ _ _ w u ↦ hP.at_point C w u⟩
  obtain ⟨T,hT⟩ := hX
  refine .curve T ∅ Set.finite_empty ?_
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hq u hu y φ hy _
  obtain ⟨ht,he⟩ := hT w u
  apply compare_pencil Y h hc hp (Nonreal.over hi)
  dsimp only
  rw [he]
  exact hs w z Q' hr hd hq _ ht hu y φ hy

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- RedSDual
section




/-! # Trace-dual bases and the separability idempotent -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} [Fintype ι] {b : Basis ι R A} {c : ι → A}

def Dual (b : Basis ι R A) (c : ι → A) : Prop :=
  ∀ i x, Algebra.trace R A (c i * x) = b.repr x i

namespace Dual
variable (h : Dual b c)
include h

omit [Fintype ι] in
theorem detect {x y : A} (e : ∀ a : A, Algebra.trace R A (a*x) =
    Algebra.trace R A (a*y)) : x = y := by
  apply b.repr.injective
  ext i
  rw [← h,← h]
  exact e _

theorem total : ∑ i, b i * c i = 1 := by
  apply h.detect
  intro a
  rw [Finset.mul_sum,map_sum,mul_one]
  conv_rhs => rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,mul_comm _ (c i),h]
  exact (Algebra.leftMulMatrix_eq_repr_mul b a i i).symm

theorem expand (x : A) (i : ι) : x*c i = ∑ j, b.repr (x*b j) i • c j := by
  apply h.detect
  intro a
  rw [Finset.mul_sum,map_sum]
  have e : a*(x*c i) = c i*(x*a) := by ring
  rw [e,h]
  have h₁ : x*a = ∑ j, b.repr a j • (x*b j) := by
    conv_lhs => rhs; rw [← b.sum_repr a]
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun j _ ↦ mul_smul_comm _ _ _)
  rw [h₁,map_sum,Finsupp.finset_sum_apply]
  apply sum_congr rfl
  intro j _
  rw [map_smul,Finsupp.smul_apply,mul_smul_comm,mul_comm a,map_smul,h,smul_eq_mul,
    smul_eq_mul,mul_comm]

theorem slide {B : Type w} [CommRing B] [Algebra R B] (f g : A →ₗ[R] B) (x : A) :
    ∑ i, f (x*b i)*g (c i) = ∑ i, f (b i)*g (x*c i) := by
  have e (i : ι) : f (x*b i) = ∑ j, b.repr (x*b i) j • f (b j) := by
    conv_lhs => rw [← b.sum_repr (x * b i)]
    simp only [map_sum,map_smul]
  simp only [e,h.expand,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,
    mul_smul_comm]
  rw [Finset.sum_comm]

end Dual

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSGram
section



/-! # Determinantal criterion for a dual family -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} [Fintype ι] {b : Basis ι R A} {c : ι → A}

def gram (b : Basis ι R A) : Matrix ι ι R :=
  Matrix.of fun i j ↦ Algebra.trace R A (b i * b j)

theorem gram_apply (b : Basis ι R A) (i j : ι) :
    gram b i j = Algebra.trace R A (b i * b j) := rfl

theorem dual_of_gram (h : IsUnit (gram b).det) : ∃ c, Dual b c := by
  let c : ι → A := fun i ↦ ∑ j, (gram b)⁻¹ i j • b j
  refine ⟨c, fun i ↦ ?_⟩
  have eq : (Algebra.trace R A).comp (Algebra.lmul R A (c i)) = b.coord i := by
    apply b.ext
    intro j
    change Algebra.trace R A ((∑ k, (gram b)⁻¹ i k • b k) * b j) = b.repr (b j) i
    rw [sum_mul,map_sum]
    simp only [smul_mul_assoc,map_smul,smul_eq_mul,← gram_apply]
    rw [← Matrix.mul_apply,Matrix.nonsing_inv_mul _ h,Matrix.one_apply,
      b.repr_self,Finsupp.single_apply]
    simp [eq_comm]
  exact fun x ↦ DFunLike.congr_fun eq x

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSMap
section



/-! # Base change of the trace discriminant from its structure constants -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} [Fintype ι] {b : Basis ι R A} {c : ι → A}

variable {S B : Type u} [CommRing S] [CommRing B] [Algebra S B]
  {d : Basis ι S B} {f : R →+* S}

def Mapped (b : Basis ι R A) (d : Basis ι S B) (f : R →+* S) : Prop :=
  ∀ i j k, f (b.repr (b i * b j) k) = d.repr (d i * d j) k

omit [Fintype ι] in
theorem mapped_base (b : Basis ι R A) (S : Type u) [CommRing S] [Algebra R S] :
    Mapped b (b.baseChange S) (algebraMap R S) := by
  intro i j k
  rw [Basis.baseChange_apply,Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]

theorem Mapped.gram (h : Mapped b d f) : f ((gram b).det) = (gram d).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change f (Algebra.trace R A (b i * b j)) = Algebra.trace S B (d i * d j)
  rw [Algebra.trace_eq_matrix_trace b,Algebra.trace_eq_matrix_trace d,map_mul,map_mul]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,map_sum,map_mul,
    Algebra.leftMulMatrix_eq_repr_mul,h _ _ _]

theorem gram_base (b : Basis ι R A) (S : Type u) [CommRing S] [Algebra R S] :
    algebraMap R S (gram b).det = (gram (b.baseChange S)).det :=
  (mapped_base b S).gram

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSPairing
section



/-! # Pairing against a basis detects nondegeneracy -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {F A : Type u} [Field F] [CommRing A] [Algebra F A]
  {ι : Type v} [Fintype ι] {b : Basis ι F A} {c : ι → A}

theorem pairing_of_basis {x : A} (h : ∀ i, Algebra.trace F A (x * b i) = 0) :
    ∀ y : A, Algebra.trace F A (x*y) = 0 := by
  intro y
  rw [← b.sum_repr y,Finset.mul_sum,map_sum]
  apply sum_eq_zero
  intro i _
  rw [mul_smul_comm,map_smul,h,smul_zero]

theorem gram_of_pairing (b : Basis ι F A)
    (h : ∀ x : A, (∀ y : A, Algebra.trace F A (x*y) = 0) → x = 0) :
    (gram b).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,e⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  have hh : ∑ i, v i • b i = 0 := by
    apply h
    apply pairing_of_basis (b := b)
    intro j
    simp only [Finset.sum_mul,map_sum,smul_mul_assoc,map_smul,smul_eq_mul,← gram_apply]
    exact congrFun e j
  apply hv
  ext i
  exact Fintype.linearIndependent_iff.mp b.linearIndependent v hh i

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSSplit
section



/-! # Trace over an algebraically closed field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {F A : Type u} [Field F] [CommRing A] [Algebra F A]
  {ι : Type v} [Fintype ι] {b : Basis ι F A} {c : ι → A}

theorem etale_split (F A : Type u) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
    [Algebra.Etale F A] :
    ∃ (I : Type u) (_ : Fintype I), Nonempty (A ≃ₐ[F] (I → F)) := by
  obtain ⟨I,hI,U,hU,aU,e,hu⟩ := (Algebra.Etale.iff_exists_algEquiv_prod F A).mp inferInstance
  letI : Fintype I := Fintype.ofFinite I
  let d : ∀ i, U i ≃ₐ[F] F := fun i ↦ by
    haveI : Module.Finite F (U i) := (hu i).1
    exact (AlgEquiv.ofBijective (Algebra.ofId F (U i))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  exact ⟨I,inferInstance,⟨e.trans (AlgEquiv.piCongrRight d)⟩⟩

theorem trace_split (e : A ≃ₐ[F] (ι → F)) (x : A) :
    Algebra.trace F A x = ∑ i, e x i := by
  let b := (Pi.basisFun F ι).map e.symm.toLinearEquiv
  rw [Algebra.trace_eq_matrix_trace b,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul]
  simp [b,Basis.map_apply,Basis.map_repr,Pi.basisFun_repr,Pi.basisFun_apply]

theorem split_gram [IsAlgClosed F] [Algebra.Etale F A] (b : Basis ι F A) :
    (gram b).det ≠ 0 := by
  obtain ⟨I,_,⟨e⟩⟩ := etale_split F A
  apply gram_of_pairing
  intro x hx
  apply e.injective
  ext i
  have hh := hx (e.symm (Pi.single i 1))
  rw [trace_split e,map_mul,e.apply_symm_apply] at hh
  rw [Finset.sum_eq_single i] at hh
  · simpa using hh
  · intro j _ hj
    simp [hj]
  · simp

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSNilRelation
section




/-! # Characteristic equations specializing to a pure power -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open scoped TensorProduct
open Polynomial Module
variable {T A F : Type u} [CommRing T] [Nontrivial T] [CommRing A] [Algebra T A]
    {I : Type v} [Fintype I] [Field F] [Algebra T F]

theorem nil_relation (b : Basis I T A) (z : A) (hn : IsNilpotent ((1:F) ⊗ₜ[T] z)) :
    ∃ c : ℕ → T, (∀ i < Fintype.card I, algebraMap T F (c i) = 0) ∧
      z^(Fintype.card I) + (∑ i ∈ Finset.range (Fintype.card I), c i • z^i) = 0 := by
  let f := Algebra.leftMulMatrix b z
  refine ⟨f.charpoly.coeff,?_,?_⟩
  · have he : f.map (algebraMap T F) =
        Algebra.leftMulMatrix (b.baseChange F) ((1:F) ⊗ₜ[T] z) := by
      ext i j
      simp only [f,Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul,
        Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
        Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
    have hmn : IsNilpotent (f.map (algebraMap T F)) :=
      he.symm ▸ hn.map (Algebra.leftMulMatrix (b.baseChange F))
    have hh := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hmn
    rw [isNilpotent_iff_eq_zero,sub_eq_zero,Matrix.charpoly_map] at hh
    intro i hi
    have e := congrArg (fun p : F[X] ↦ p.coeff i) hh
    simpa only [coeff_map,coeff_X_pow,hi.ne,if_false] using e
  · have e : aeval z f.charpoly = 0 := by
      apply Algebra.leftMulMatrix_injective b
      rw [← aeval_algHom_apply,map_zero]
      exact Matrix.aeval_self_charpoly f
    rw [f.charpoly_monic.as_sum,f.charpoly_natDegree_eq_dim] at e
    simpa only [map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C,Algebra.smul_def] using e

omit [Nontrivial T] in
theorem integral_relation {n : ℕ} (c : ℕ → T) (z : A)
    (h : z^n + (∑ i ∈ Finset.range n, c i • z^i) = 0) : IsIntegral T z := by
  let p : T[X] := X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i
  have hp : p.Monic := monic_X_pow_add
    (by simp_rw [← Fin.sum_univ_eq_sum_range,degree_sum_fin_lt])
  refine ⟨p,hp,?_⟩
  rw [← aeval_def]
  simpa only [p,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C,Algebra.smul_def] using h

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSGrade
section


/-! # Graded multiplication and the support of the trace pairing -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {F A : Type u} [Field F] [CommRing A] [Algebra F A]
  {ι : Type v} [Fintype ι] {b : Basis ι F A} {c : ι → A}

variable {G : Type w} [AddCommGroup G] {g : ι → G}

/-- Structure constants of the multiplication vanish off the indicated degree. -/
def Graded (b : Basis ι F A) (g : ι → G) : Prop :=
  ∀ i j k, g k ≠ g i + g j → b.repr (b i * b j) k = 0

def Homog (b : Basis ι F A) (g : ι → G) (s : G) (x : A) : Prop :=
  ∀ i, g i ≠ s → b.repr x i = 0

def part (b : Basis ι F A) (g : ι → G) (s : G) (x : A) : A :=
  ∑ i, if g i = s then b.repr x i • b i else 0

omit [AddCommGroup G] in
theorem part_repr (b : Basis ι F A) (g : ι → G) (s : G) (x : A) (i : ι) :
    b.repr (part b g s x) i = if g i = s then b.repr x i else 0 := by
  unfold part
  rw [map_sum,Finsupp.finset_sum_apply,Finset.sum_eq_single i]
  · by_cases h : g i = s <;> simp [h,Basis.repr_self]
  · intro j _ hj
    by_cases h : g j = s <;> simp [h,Basis.repr_self,Finsupp.single_apply,hj]
  · simp

omit [AddCommGroup G] in
theorem part_homog (b : Basis ι F A) (g : ι → G) (s : G) (x : A) :
    Homog b g s (part b g s x) := fun i h ↦ (part_repr b g s x i).trans (if_neg h)

namespace Graded
variable (h : Graded b g)
include h

theorem shift {s : G} {x : A} (hx : Homog b g s x) (i j : ι)
    (hij : g i ≠ s + g j) :
    Algebra.leftMulMatrix b x i j = 0 := by
  rw [Algebra.leftMulMatrix_eq_repr_mul,← b.sum_repr x,Finset.sum_mul,map_sum,
    Finsupp.finset_sum_apply]
  apply sum_eq_zero
  intro k _
  rw [smul_mul_assoc,map_smul,Finsupp.smul_apply]
  by_cases hk : g k = s
  · rw [h k j i (by rwa [hk]),smul_zero]
  · rw [hx _ hk,zero_smul]

theorem trace_zero {s : G} {x : A} (hx : Homog b g s x) (hs : s ≠ 0) :
    Algebra.trace F A x = 0 := by
  rw [Algebra.trace_eq_matrix_trace b,Matrix.trace]
  apply sum_eq_zero
  intro i _
  exact h.shift hx i i (by simpa using hs)

theorem pair_zero {i j : ι} (hij : g i + g j ≠ 0) :
    Algebra.trace F A (b i * b j) = 0 :=
  h.trace_zero (h i j) hij

end Graded

end BUFM.PositiveBG.Specialization.Surface
end

end
