import CoreBatch10135
import CoreBatch10139
import CoreBatch00331


-- PencilJPrincipalFormula
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Indices
variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

variable [Algebra K L] [IsGalois ℚ L]
   {A : Type*} [Fintype A] (v : A → PrimeOf K) (h : ∀ i, Regular m (red (v i)))
   {x : 𝓞 K} (hx : x ≠ 0) (hi : Ideal.span {x} = ∏ i, (v i).asIdeal)
   (hs : ∑ i,s i = 0) (hm : Odd m)
   (hζ : ∀ i, ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ (Fintype.card (kappa (v i))-1))
   (hp : ∀ i, ∃ ζ : L, IsPrimitiveRoot ζ (over (v i)))

def monomial (s : J → ZMod m) : 𝓞 K →* 𝓞 L where
  toFun := d.product s
  map_one' := by simp [product]
  map_mul' := d.mul s

include hi in
theorem gen_assoc : Associated (x ^ classNumber K) (∏ i, generator (v i)) := by
  apply Ideal.span_singleton_eq_span_singleton.mp
  rw [←Ideal.span_singleton_pow,hi,←Finset.prod_pow,←Ideal.prod_span_singleton]
  simp only [gen_power]

include hs hm hx hi hp hζ in
theorem finite_principal :
    Ideal.span {d.product s x} = Ideal.span {extInt τ (∏ i, (h i).N s)} := by
  apply spans_of_power (d.nonzero s hx) ((map_ne_zero_iff _ (residue_injective τ)).mpr
    (prod_ne_zero_iff.mpr fun i _ => (h i).nonzero_number hs))
    (Fintype.card_pos.ne' : classNumber K ≠ 0)
  rw [Ideal.span_singleton_pow]
  have he := Ideal.span_singleton_eq_span_singleton.mpr
    ((gen_assoc v hi).map (d.monomial s))
  rw [map_prod,map_pow] at he
  change Ideal.span {(d.monomial s x) ^ classNumber K} = _
  rw [he,map_prod,←Ideal.prod_span_singleton,←Ideal.prod_span_singleton,←Finset.prod_pow]
  exact prod_congr rfl fun i _ => d.generator_principal (h i) hs (hζ i) hm (hp i)

include hs hm hi in
theorem finite_absolute (φ : L →+* ℂ) :
    ‖φ (d.product s x)‖ ^ 2 = ‖φ (extInt τ (∏ i, (h i).N s))‖ ^ 2 := by
  let e := φ.comp ((inc L).comp (extInt τ))
  change ‖φ (d.product s x)‖ ^ 2 = ‖e (∏ i, (h i).N s)‖ ^ 2
  rw [d.product_abs φ hs,hi,map_prod,Nat.cast_prod,map_prod,_root_.norm_prod,←Finset.prod_pow,
    ←Finset.prod_pow]
  exact prod_congr rfl fun i _ => ((h i).abs_number hs hm e).symm

include hs hm hx hi hp hζ in
theorem ambiguity : ∃ u : 𝓞 L, IsOfFinOrder u ∧
    extInt τ (∏ i, (h i).N s) = d.product s x * u :=
  torsion_ratio (d.nonzero s hx) (d.finite_principal v h hx hi hs hm hζ hp)
    (d.finite_absolute v h hi hs hm)

end Indices

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

theorem find_over (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ∃ w : PrimeOf K, over w = p := by
  have hp : p.Prime := Fact.out
  let I := Ideal.span {(p:ℤ)}
  haveI : I.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨P,-,hP,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal (𝓞 K))
    (by rw [Ideal.comap_bot_of_injective (algebraMap ℤ (𝓞 K)) (RingHom.injective_int _)]; exact bot_le)
  have hm : (p:𝓞 K) ∈ P := by
    have ht : (p:ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
    rw [←he,Ideal.mem_comap,map_natCast] at ht
    exact ht
  have h₀ : P ≠ ⊥ := by
    rintro rfl
    exact Nat.cast_ne_zero.mpr hp.ne_zero (Ideal.mem_bot.mp hm)
  refine ⟨⟨P,hP,h₀⟩,CharP.ringChar_of_prime_eq_zero hp ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]
  exact hm

theorem divides_modulus {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    (hz : IsPrimitiveRoot ζ m) (hm : 1 < m) : ζ-1 ∣ (m:R) := by
  have h : ζ-1 ∣ ∑ i ∈ Finset.range m, (ζ^i-1) := Finset.dvd_sum fun i _ => pow_dvd ζ i
  rw [sum_sub_distrib,hz.geom_sum_eq_zero hm,zero_sub,sum_const,card_range,nsmul_eq_mul,mul_one,
    dvd_neg] at h
  exact h

theorem congr_prod {R : Type*} [CommRing R] {y : R} {I : Type*} [Fintype I]
    (x : I → R) (h : ∀ i, y ∣ x i - 1) : y ∣ (∏ i,x i) - 1 := by
  rw [←Ideal.mem_span_singleton,←Ideal.Quotient.mk_eq_mk_iff_sub_mem,map_prod,map_one]
  apply prod_eq_one
  intro i _
  rw [←map_one (Ideal.Quotient.mk _),Ideal.Quotient.mk_eq_mk_iff_sub_mem,Ideal.mem_span_singleton]
  exact h i

namespace Indices

variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

theorem congruent (s : J → ZMod m) {x : 𝓞 K} {n : ℕ} (hn : (n:𝓞 K) ∣ x-1) :
    (n:𝓞 L) ∣ d.product s x-1 := by
  apply congr_prod
  intro i
  have he := map_dvd (extInt i) hn
  rw [map_natCast,map_sub,map_one] at he
  exact he.trans (pow_dvd _ _)

end Indices

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Indices
variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

variable [Algebra K L] [IsGalois ℚ L]
   {A : Type*} [Fintype A] (v : A → PrimeOf K) (h : ∀ i, Regular m (red (v i)))
   {x : 𝓞 K} (hx : x ≠ 0) (hi : Ideal.span {x} = ∏ i, (v i).asIdeal)
   (hs : ∑ i,s i = 0) (hm : Odd m)
   (hζ : ∀ i, ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ (Fintype.card (kappa (v i))-1))
   (hp : ∀ i, ∃ ζ : L, IsPrimitiveRoot ζ (over (v i)))

include hs hm hx hi hp hζ in
theorem prime_formula [Fact m.Prime] (hr : ((m^2:ℕ):𝓞 K) ∣ x-1) :
    extInt τ (∏ i,(h i).N s) = d.product s x := by
  obtain ⟨u,hu,he⟩ := d.ambiguity v h hx hi hs hm hζ hp
  obtain ⟨ζ,hz⟩ := d.primitive
  obtain ⟨w,hw⟩ := find_over L m
  haveI : CharP (kappa w) m := hw ▸ ringChar.charP (kappa w)
  have hm₁ := (Fact.out : m.Prime).one_lt
  have hc := d.congruent s hr
  rw [Nat.cast_pow] at hc
  have h₀ : red w (d.product s x) = 1 := by
    obtain ⟨a,ha⟩ := hc
    apply sub_eq_zero.mp
    rw [← map_one (red w),←map_sub,ha,map_mul,map_pow,map_natCast,CharP.cast_eq_zero _ m,
      zero_pow (by decide : 2 ≠ 0),zero_mul]
  have hd : (ζ-1)^2 ∣ (∏ i,(h i).N s)-1 := by
    apply congr_prod
    intro i
    obtain ⟨ψ,hψ⟩ := primitive_of_root (F:=kappa (v i)) (hp i).choose_spec
    exact (h i).square_N (f:=τ.toRingHom.comp (inc K))
      (τ.injective.comp (FaithfulSMul.algebraMap_injective _ _)) hψ hs hz
  have hf := map_dvd (extInt τ) hd
  rw [map_pow,map_sub,map_sub,map_one] at hf
  have hg := hz.map_of_injective (residue_injective τ)
  have hh := dvd_sub hf ((pow_dvd_pow_of_dvd (divides_modulus hg hm₁) 2).trans hc)
  rw [he,sub_sub_sub_cancel_right,← mul_sub_one,mul_comm] at hh
  rw [he,reduced_square (red w) hu (by rw [h₀]; exact one_ne_zero) hg hh,mul_one]

end Indices

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Indices
variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

variable [Algebra K L] [IsGalois ℚ L]
   {A : Type*} [Fintype A] (v : A → PrimeOf K) (h : ∀ i, Regular m (red (v i)))
   {x : 𝓞 K} (hx : x ≠ 0) (hi : Ideal.span {x} = ∏ i, (v i).asIdeal)
   (hs : ∑ i,s i = 0) (hm : Odd m)
   (hζ : ∀ i, ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ (Fintype.card (kappa (v i))-1))
   (hp : ∀ i, ∃ ζ : L, IsPrimitiveRoot ζ (over (v i)))

variable {q t : ℕ} [Fact q.Prime] [Fact t.Prime]

theorem congruent_prime {n : ℕ} (w : PrimeOf L) (hw : over w = q)
    (hq : q ∣ n) (s : J → ZMod m) (hr : (n:𝓞 K) ∣ x-1) : red w (d.product s x) = 1 := by
  obtain ⟨a,ha⟩ := d.congruent s hr
  haveI : CharP (kappa w) q := hw ▸ ringChar.charP (kappa w)
  apply sub_eq_zero.mp
  rw [←map_one (red w),←map_sub,ha,map_mul,map_natCast,
    (CharP.cast_eq_zero_iff _ q _).mpr hq,zero_mul]

include d hs hm hx hi hp hζ in
theorem composite_congruent (w : PrimeOf L) (hw : over w = q) (e : m = q*t)
    (hc : q.Coprime t) (ht : Odd t) (hr : ((m^2:ℕ):𝓞 K) ∣ x-1) :
    red w (extInt τ (∏ i,(h i).N s)) = 1 := by
  obtain ⟨ζ,hz⟩ := d.primitive
  let D := of_root τ (IsPrimitiveRoot.pow (NeZero.pos m) hz e)
  haveI : CharP (kappa w) q := hw ▸ ringChar.charP (kappa w)
  let φ := (red w).comp (extInt τ)
  let b (i : J) := changeLabel e hc (s i)
  have ht₂ : t^2 ∣ m^2 := pow_dvd_pow_of_dvd (show t ∣ m by rw [e]; exact dvd_mul_left t q) _
  have hb := D.prime_formula v (fun i => (h i).down e) hx hi (sum_change e hc hs) ht hζ hp
    ((Nat.cast_dvd_cast ht₂).trans hr)
  have he : φ (∏ i, (h i).N s) = φ (∏ i, ((h i).down e).N b) := by
    rw [map_prod,map_prod]
    exact prod_congr rfl (fun i _ => (h i).down_congr φ e hc s)
  change φ _ = 1
  rw [he,RingHom.comp_apply,hb]
  exact D.congruent_prime w hw (dvd_pow (show q ∣ m by rw [e]; exact dvd_mul_right q t) (by decide : 2 ≠ 0)) _ hr

include hs hm hx hi hp hζ in
theorem two_prime_formula (e : m = q*t) (hc : q.Coprime t) (hq : Odd q) (ht : Odd t)
    (hr : ((m^2:ℕ):𝓞 K) ∣ x-1) :
    extInt τ (∏ i,(h i).N s) = d.product s x := by
  obtain ⟨u,hu,he⟩ := d.ambiguity v h hx hi hs hm hζ hp
  obtain ⟨w,hw⟩ := find_over L q
  obtain ⟨w',hw'⟩ := find_over L t
  haveI : CharP (kappa w) q := hw ▸ ringChar.charP (kappa w)
  haveI : CharP (kappa w') t := hw' ▸ ringChar.charP (kappa w')
  have hne : q ≠ t := by
    intro hh
    have h₁ := hc
    rw [hh,Nat.coprime_self] at h₁
    exact (Fact.out : t.Prime).ne_one h₁
  have h₁ := d.composite_congruent v h hx hi hs hm hζ hp w hw e hc ht hr
  have h₂ := d.composite_congruent v h hx hi hs hm hζ hp w' hw' (e.trans (Nat.mul_comm _ _)) hc.symm hq hr
  rw [he,map_mul,d.congruent_prime w hw
    (dvd_pow (show q ∣ m by rw [e]; exact dvd_mul_right q t) (by decide : 2 ≠ 0)) _ hr,one_mul] at h₁
  rw [he,map_mul,d.congruent_prime w' hw'
    (dvd_pow (show t ∣ m by rw [e]; exact dvd_mul_left t q) (by decide : 2 ≠ 0)) _ hr,one_mul] at h₂
  rw [he,reduced_twice (red w) (red w') hne hu h₁ h₂,mul_one]

end Indices

end General
end Jacobi
end BUFM.PoleProof
end
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

namespace Indices
variable {τ : K →ₐ[ℚ] L} (d : Indices m τ)

variable [Algebra K L] [IsGalois ℚ L]
   {A : Type*} [Fintype A] (v : A → PrimeOf K) (h : ∀ i, Regular m (red (v i)))
   {x : 𝓞 K} (hx : x ≠ 0) (hi : Ideal.span {x} = ∏ i, (v i).asIdeal)
   (hs : ∑ i,s i = 0) (hm : Odd m)
   (hζ : ∀ i, ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ (Fintype.card (kappa (v i))-1))
   (hp : ∀ i, ∃ ζ : L, IsPrimitiveRoot ζ (over (v i)))
def conductor (m : ℕ) : Prop :=
  Odd m ∧ (Nat.Prime m ∨ ∃ q t : ℕ, Nat.Prime q ∧ Nat.Prime t ∧ Nat.Coprime q t ∧ Odd q ∧ Odd t ∧ m = q*t)

include hs hx hi hp hζ in
theorem principal_formula (hc : conductor m) (hr : ((m^2:ℕ):𝓞 K) ∣ x-1) :
    extInt τ (∏ i,(h i).N s) = d.product s x := by
  rcases hc with ⟨ho,hp'|⟨q,t,hq,ht,he,h₁,h₂,h₃⟩⟩
  · haveI : Fact m.Prime := ⟨hp'⟩
    exact d.prime_formula v h hx hi hs ho hζ hp hr
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact t.Prime := ⟨ht⟩
  exact d.two_prime_formula v h hx hi hs ho hζ hp h₃ he h₁ h₂ hr

end Indices
end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.Indices.principal_formula

end


-- PencilJField
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open IntermediateField
theorem envelope (K : Type u) [Field K] [NumberField K] (n : ℕ) (hn : n ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois ℚ L ∧ ∃ z : L, IsPrimitiveRoot z n := by
  haveI : NeZero n := ⟨hn⟩
  obtain ⟨ζ,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  let B := K⟮ζ⟯
  haveI : FiniteDimensional K B := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  haveI : NumberField B := NumberField.of_module_finite K B
  let C := normalClosure ℚ B (AlgebraicClosure K)
  let i : B →ₐ[ℚ] AlgebraicClosure K := B.val.restrictScalars ℚ
  let j : B →ₐ[ℚ] C := i.codRestrict C.toSubalgebra fun x => i.fieldRange_le_normalClosure ⟨x,rfl⟩
  let t : K →ₐ[ℚ] C := j.comp (IsScalarTower.toAlgHom ℚ K B)
  haveI : NumberField C := NumberField.of_module_finite ℚ C
  refine ⟨C,inferInstance,inferInstance,t.toRingHom.toAlgebra,inferInstance,?_⟩
  let z : B := ⟨ζ,mem_adjoin_simple_self K _⟩
  exact ⟨j z,IsPrimitiveRoot.map_of_injective
    (IsPrimitiveRoot.of_map_of_injective (ζ:=z) (f:=i) hz i.injective) j.injective⟩

theorem integral_primitive {n : ℕ} {ζ : L} (hn : n ≠ 0)
    (hz : IsPrimitiveRoot ζ n) : ∃ z : 𝓞 L, IsPrimitiveRoot z n := by
  let z : 𝓞 L := ⟨ζ,hz.isIntegral (Nat.pos_of_ne_zero hn)⟩
  exact ⟨z,IsPrimitiveRoot.of_map_of_injective (ζ:=z) (f:=inc L) hz
    (FaithfulSMul.algebraMap_injective _ _)⟩

theorem divide_primitive {n a : ℕ} {ζ : L} (hn : n ≠ 0)
    (hz : IsPrimitiveRoot ζ n) (hd : a ∣ n) : ∃ z : L, IsPrimitiveRoot z a :=
  ⟨_,IsPrimitiveRoot.pow (Nat.pos_of_ne_zero hn) hz (Nat.div_mul_cancel hd).symm⟩

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

variable {A : Type*} [Fintype A] (v : A → PrimeOf K)

theorem all_roots :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois ℚ L ∧
      (∀ i, ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ (Fintype.card (kappa (v i))-1)) ∧
      (∀ i, ∃ ζ : L, IsPrimitiveRoot ζ (over (v i))) := by
  let f (i : A) := Fintype.card (kappa (v i))-1
  let g (i : A) := over (v i)
  let n := ∏ i, f i * g i
  have hf (i : A) : f i ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have hg (i : A) : g i ≠ 0 := (over_card (v i)).choose_spec.2.1.ne_zero
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hf i) (hg i)
  obtain ⟨L,hL,hN,hA,hG,z,hz⟩ := envelope K n hn
  have hd (i : A) : f i * g i ∣ n :=
    dvd_prod_of_mem (fun i => f i * g i) (mem_univ _)
  refine ⟨L,hL,hN,hA,hG,fun i => ?_,fun i => ?_⟩
  · obtain ⟨a,ha⟩ := divide_primitive hn hz ((dvd_mul_right (f i) _).trans (hd i))
    exact integral_primitive (hf i) ha
  exact divide_primitive hn hz ((dvd_mul_left (g i) _).trans (hd i))

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

variable {E : Type v} [Field E] [CharZero E] {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m)
  (τ : K →ₐ[ℚ] E)

def indexAt (σ : K →ₐ[ℚ] E) : (ZMod m)ˣ :=
  (Twist.exists_unit hz (residue_injective τ) (residue_injective σ)).choose

theorem twistAt (σ : K →ₐ[ℚ] E) :
    Twist (extInt τ) (extInt σ) (indexAt hz τ σ).val :=
  (Twist.exists_unit hz (residue_injective τ) (residue_injective σ)).choose_spec

def typeAt (s : J → ZMod m) (σ : K →ₐ[ℚ] E) : ℤ :=
  (degree s (indexAt hz τ σ).val:ℤ)

theorem extend_index {τ' : K →ₐ[ℚ] L} (d : Indices m τ') (η : L →ₐ[ℚ] E)
    (ht : ∀ x, η (τ' x) = τ x) (σ : K →ₐ[ℚ] L) :
    indexAt hz τ (η.comp σ) = d.a σ := by
  apply Units.ext
  apply Twist.unique hz (residue_injective (η.comp σ)) (twistAt hz τ _)
  intro x hx
  have he : η (τ' x) = τ x := ht x
  have hh : extInt τ x = extInt η (extInt τ' x) := RingOfIntegers.ext he.symm
  rw [hh,d.twist σ x hx,map_pow]
  rfl

variable [IsAlgClosed E]

theorem extend_product [Algebra K L] [IsGalois ℚ L]
    {τ' : K →ₐ[ℚ] L} (d : Indices m τ') (η : L →ₐ[ℚ] E)
    (ht : ∀ x, η (τ' x) = τ x) (s : J → ZMod m) (x : 𝓞 K) :
    η (d.product s x) = ∏ σ : K →ₐ[ℚ] E, σ x ^ typeAt hz τ s σ := by
  change η (inc L _) = _
  rw [Indices.product,map_prod,map_prod]
  apply Fintype.prod_equiv (all_emb η)
  intro σ
  rw [map_pow,map_pow]
  change η (σ x)^_ = η (σ x)^typeAt hz τ s (η.comp σ)
  rw [typeAt,extend_index hz τ d η ht,zpow_natCast]

theorem full_formula {A : Type*} [Fintype A] (v : A → PrimeOf K) (h : ∀ i, Regular m (red (v i)))
    {x : 𝓞 K} (hx : x ≠ 0) (hi : Ideal.span {x} = ∏ i, (v i).asIdeal)
    (hs : ∑ i,s i = 0) (hc : Indices.conductor m) (hr : ((m^2:ℕ):𝓞 K) ∣ x-1) :
    τ (∏ i,(h i).N s : 𝓞 K) = ∏ σ : K →ₐ[ℚ] E, σ x ^ typeAt hz τ s σ := by
  obtain ⟨L,hL,hN,hA,hG,hζ,hp⟩ := all_roots v
  let τ' := IsScalarTower.toAlgHom ℚ K L
  let d := Indices.of_root τ' hz
  obtain ⟨η,ht⟩ := lift_emb (L:=L) τ
  rw [←extend_product hz τ d η ht,← d.principal_formula v h hx hi hs hζ hp hc hr]
  exact (ht _).symm

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.full_formula
#print axioms BUFM.PoleProof.Jacobi.General.all_roots

end


-- PencilJHecke
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open FractionalIdeal
variable {G : Type*} [CommGroup G] (χ : PrimeOf K → G)

theorem finite_support (I : Ideals K) :
    (mulSupport fun v => χ v ^ (FractionalIdeal.count K v I.val)).Finite := by
  apply (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I.val)).subset
  intro v hv h
  exact hv (by simp only [h,zpow_zero])

def by_prime : Ideals K →* G where
  toFun I := ∏ᶠ v, χ v ^ (FractionalIdeal.count K v I.val)
  map_one' := by simp only [Units.val_one,count_one,zpow_zero,finprod_one]
  map_mul' I J := by
    simp only [Units.val_mul,count_mul _ _ I.ne_zero J.ne_zero,zpow_add]
    exact finprod_mul_distrib (finite_support χ I) (finite_support χ J)

theorem by_prime_spec (v : PrimeOf K) :
    by_prime χ (primeIdeal (primeOf v)) = χ v := by
  change ∏ᶠ w, χ w ^ (FractionalIdeal.count K w (v.asIdeal:FractionalIdeal (𝓞 K)⁰ K)) = χ v
  rw [finprod_eq_single _ v, count_self, zpow_one]
  intro w hw
  rw [count_maximal_coprime K w (Ne.symm hw),zpow_zero]

theorem decompose (I : Ideal (𝓞 K)) (hi : I ≠ 0) :
    ∃ (A : Type) (_ : Fintype A) (v : A → PrimeOf K), I = ∏ i,(v i).asIdeal := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hi rfl)
  | h₂ I h =>
    refine ⟨Empty,inferInstance,Empty.elim,?_⟩
    rw [Fintype.prod_empty,Ideal.one_eq_top,Ideal.isUnit_iff.mp h]
  | h₃ I p hI hp ih =>
    obtain ⟨A,hA,v,hv⟩ := ih hI
    let w := (⟨p,Ideal.isPrime_of_prime hp,hp.ne_zero⟩ : PrimeOf K)
    refine ⟨Option A,inferInstance,fun i => i.elim w v,?_⟩
    rw [Fintype.prod_option,hv]
    rfl

theorem on_product {A : Type*} [Fintype A] (v : A → PrimeOf K) {I : Ideals K}
    (hi : I.val = (↑(∏ i,(v i).asIdeal):FractionalIdeal (𝓞 K)⁰ K)) :
    by_prime χ I = ∏ i, χ (v i) := by
  have he : I = ∏ i,primeIdeal (primeOf (v i)) := by
    apply Units.ext
    change I.val = Units.coeHom (FractionalIdeal (𝓞 K)⁰ K) (∏ i,primeIdeal (primeOf (v i)))
    rw [hi,map_prod]
    exact map_prod (coeIdealHom (𝓞 K)⁰ K) (fun i => (v i).asIdeal) univ
  rw [he,map_prod]
  exact prod_congr rfl (fun i _ => by_prime_spec χ _)

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open FractionalIdeal
variable {G : Type*} [CommGroup G] (χ : PrimeOf K → G)

theorem factor_principal {x : 𝓞 K} {a : Kˣ} (ha : (x:K) = a.val)
    {A : Type*} [Fintype A] (v : A → PrimeOf K)
    (hi : Ideal.span {x} = ∏ i,(v i).asIdeal) :
    by_prime χ (principal K a) = ∏ i, χ (v i) := by
  apply on_product
  rw [←hi,coeIdeal_span_singleton,Dwork.Hecke.principal,coe_toPrincipalIdeal,←ha]

theorem split_principal {x : 𝓞 K} (hx : x ≠ 0) {n : ℕ} (hn : (n:𝓞 K) ∣ x-1) :
    ∃ (A : Type) (_ : Fintype A) (v : A → PrimeOf K),
      Ideal.span {x} = ∏ i,(v i).asIdeal ∧ ∀ i, (n:kappa (v i)) ≠ 0 := by
  obtain ⟨A,hA,v,hv⟩ := decompose _ (mt Ideal.span_singleton_eq_bot.mp hx)
  refine ⟨A,hA,v,hv,fun i he => ?_⟩
  have hx' : x ∈ (v i).asIdeal := by
    rw [←Ideal.dvd_span_singleton,hv]
    exact dvd_prod_of_mem (fun i => (v i).asIdeal) (mem_univ i)
  have hh := map_dvd (red (v i)) hn
  rw [map_sub,map_natCast,map_one,he,Ideal.Quotient.eq_zero_iff_mem.mpr hx',zero_dvd_iff,
    zero_sub] at hh
  exact neg_ne_zero.mpr one_ne_zero hh

theorem ray_prime {x : 𝓞 K} (hx : x ≠ 0) (hr : ((m^2:ℕ):𝓞 K) ∣ x-1)
    {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) :
    ∃ (A : Type) (_ : Fintype A) (v : A → PrimeOf K),
      Ideal.span {x} = ∏ i,(v i).asIdeal ∧ ∀ i, Regular m (red (v i)) := by
  obtain ⟨A,hA,v,hv,hm⟩ := split_principal hx hr
  refine ⟨A,hA,v,hv,fun i => ⟨fun h => hm i ?_,⟨ζ,hz⟩⟩⟩
  rw [Nat.cast_pow,h,zero_pow (by decide : 2 ≠ 0)]

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

variable {E : Type v} [Field E] [CharZero E] {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m)
  (τ : K →ₐ[ℚ] E)

variable (hs : ∑ i,s i = 0)

def on_prime (v : PrimeOf K) : Eˣ :=
  if h : Regular m (red v)
  then Units.mk0 (τ (h.N s)) ((map_ne_zero_iff _ τ.injective).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr (h.nonzero_number hs)))
  else 1

def ideal_N : Ideals K →* Eˣ := by_prime (on_prime τ hs)

theorem N_spec {v : PrimeOf K} (h : Regular m (red v)) :
    (ideal_N τ hs (primeIdeal (primeOf v))).val = τ (h.N s) := by
  rw [ideal_N,by_prime_spec,on_prime,dif_pos h,Units.val_mk0]

variable [IsAlgClosed E]

include hz in
theorem integral_value (hc : Indices.conductor m) {x : 𝓞 K} (hx : x ≠ 0)
    (hr : ((m^2:ℕ):𝓞 K) ∣ x-1) {a : Kˣ} (ha : (x:K) = a.val) :
    ideal_N τ hs (principal K a) = monomial (typeAt hz τ s) a := by
  obtain ⟨A,hA,v,hi,h⟩ := ray_prime hx hr hz
  apply Units.ext
  rw [ideal_N,factor_principal _ ha v hi,monomial_eval,←ha,← full_formula hz τ v h hx hi hs hc hr]
  change Units.coeHom E _ = τ (inc K _)
  rw [map_prod,map_prod,map_prod]
  apply prod_congr rfl
  intro i _
  rw [on_prime,dif_pos (h i)]
  rfl

theorem infinity_N (hc : Indices.conductor m) :
    InfinityType (m^2) (typeAt hz τ s) (ideal_N τ hs) := by
  intro x hr
  obtain ⟨a,b,ha,hb,h₁,h₂,he⟩ := hr
  let α := Units.mk0 (a:K) (RingOfIntegers.coe_ne_zero_iff.mpr ha)
  let β := Units.mk0 (b:K) (RingOfIntegers.coe_ne_zero_iff.mpr hb)
  have hx : α = x * β := Units.ext he
  have hA := integral_value hz τ hs hc ha h₁ (a:=α) rfl
  have hB := integral_value hz τ hs hc hb h₂ (a:=β) rfl
  rw [hx,map_mul,map_mul,map_mul,hB] at hA
  exact mul_right_cancel hA

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

variable {E : Type v} [Field E] [CharZero E] {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m)
  (τ : K →ₐ[ℚ] E)

include hz in
theorem norm_positive (hm : 2 < m) (x : K) : 0 ≤ Algebra.norm ℚ x := by
  let c : (K →ₐ[ℚ] ℂ) → K →ₐ[ℚ] ℂ := fun φ => (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp φ
  have hc (φ : K →ₐ[ℚ] ℂ) (a : K) : c φ a = starRingEnd ℂ (φ a) := rfl
  have hi : Involutive c := fun φ => AlgHom.ext fun x => star_star (φ x)
  have hn (φ : K →ₐ[ℚ] ℂ) : c φ ≠ φ := by
    intro h
    have hf : Injective (φ.toRingHom.comp (inc K)) :=
      φ.injective.comp (FaithfulSMul.algebraMap_injective _ _)
    have hp : IsPrimitiveRoot (φ ζ) m := hz.map_of_injective hf
    have hh := Indices.star_root hp.pow_eq_one
    rw [←hc,h,←sq] at hh
    exact Nat.not_le_of_lt hm (Nat.le_of_dvd (by decide) (hp.dvd_of_pow_eq_one _ hh))
  obtain ⟨z,he⟩ := conjugate_product c hi hn (fun φ => φ x) (fun φ => hc φ x)
  rw [← Algebra.norm_eq_prod_embeddings,Complex.mul_conj] at he
  have hu : ((Algebra.norm ℚ x):ℝ) = Complex.normSq z := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast]
    exact he
  have hh : (0:ℝ) ≤ (Algebra.norm ℚ x:ℝ) := by rw [hu]; exact Complex.normSq_nonneg z
  exact_mod_cast hh

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

variable {E : Type v} [Field E] [CharZero E] {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m)
  (τ : K →ₐ[ℚ] E)

variable (hs : ∑ i,s i = 0)

def ideal_jac : Ideals K →* Eˣ := ideal_N τ hs * inverseNorm K E

theorem jac_spec {v : PrimeOf K} (h : Regular m (red v)) :
    (ideal_jac τ hs (primeIdeal (primeOf v))).val =
      (τ (h.N s)) / (Fintype.card (kappa v):E) := by
  rw [ideal_jac,MonoidHom.mul_apply,Units.val_mul,N_spec τ hs h,inverseNorm_prime,prime_norm,div_eq_mul_inv]

theorem jac_eval {v : PrimeOf K} (h : Regular m (red v)) :
    (ideal_jac τ hs (primeIdeal (primeOf v))).val =
      τ (jac (h.char (inc K)) s) := by
  rw [jac_spec τ hs h,jac,←h.eval_N,map_div₀,map_natCast]

variable [IsAlgClosed E]

theorem infinity_jac (hc : Indices.conductor m) (hm : 2 < m) :
    InfinityType (m^2) (fun σ => typeAt hz τ s σ - 1) (ideal_jac τ hs) := by
  intro x hr
  apply Units.ext
  rw [ideal_jac,MonoidHom.mul_apply,Units.val_mul,infinity_N hz τ hs hc x hr,inverseNorm_value,
    Dwork.Hecke.principal,coe_toPrincipalIdeal,
    FractionalIdeal.absNorm_span_singleton (𝓞 K),abs_of_nonneg (norm_positive hz hm _),
    Algebra.norm_eq_prod_embeddings ℚ E,monomial_eval,monomial_eval,
    ←Finset.prod_inv_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro σ _
  rw [zpow_sub₀ (show σ x.val ≠ 0 from (map_ne_zero_iff _ σ.injective).mpr x.ne_zero),zpow_one,div_eq_mul_inv]

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.infinity_N
#print axioms BUFM.PoleProof.Jacobi.General.infinity_jac
#print axioms BUFM.PoleProof.Jacobi.General.jac_eval

end


-- KDSequence
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}

variable {i : M →+ N} {q : N →+ L}

def oneMap (h : LocalRank.Equivariant A B i) : cocycles A →+ cocycles B where
  toFun x := ⟨i ∘ x.val, x.property.1.comp i, by
    intro g k
    have hx : d₁ A x.val g k = 0 := x.property.2 g k
    simpa only [d₁,Function.comp_apply,map_sub,map_add,h _ _,map_zero] using congrArg i hx⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' x y := Subtype.ext (funext fun _ => map_add _ _ _)

structure Sequence (A : Action G M) (B : Action G N) (C : Action G L)
    (i : M →+ N) (q : N →+ L) : Prop where
  left : LocalRank.Equivariant A B i
  right : LocalRank.Equivariant B C q
  inj : Function.Injective i
  sur : Function.Surjective q
  seq : ∀ x, q x = 0 ↔ ∃ m, i m = x
  lc : IsLocallyConstant B

namespace Sequence
variable (t : Sequence A B C i q)
include t

lemma zero (x : M) : q (i x) = 0 := (t.seq _).mpr ⟨_,rfl⟩

lemma one_inj : Function.Injective (oneMap t.left) := by
  intro x y he
  exact Subtype.ext (funext fun g => t.inj (congrFun (congrArg Subtype.val he) g))

lemma one_exact : (oneMap t.right).ker = (oneMap t.left).range := by
  ext x
  constructor
  · intro hx
    let s := Function.invFun i
    have hs (g : G) : i (s (x.val g)) = x.val g :=
      Function.invFun_eq ((t.seq _).mp (congrFun
        (congrArg Subtype.val (show oneMap t.right x = 0 from hx)) g))
    have hc (g k : G) : d₁ A (s ∘ x.val) g k = 0 := by
      apply t.inj
      simp only [d₁, Function.comp_apply, map_sub, map_add, map_zero, t.left _ _, hs]
      exact x.property.2 g k
    exact ⟨⟨_,x.property.1.comp s,hc⟩,Subtype.ext (funext hs)⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext (funext fun g => t.zero (y.val g))

lemma two_exact : (down t.right).ker = (down t.left).range := by
  refine le_antisymm (right_exact t.lc t.left t.inj t.right t.sur (fun x => (t.seq x).mp)) ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,rfl⟩ := onto _ _ x
  rw [AddMonoidHom.mem_ker,down_apply,down_apply,show push t.right (push t.left z) = 0
    from Subtype.ext (funext fun g => funext fun k => t.zero _),map_zero]

def Lift (x : cocycles C) (y : ZTwo A) : Prop :=
  ∃ b : G → N, IsLocallyConstant b ∧ (∀ g, q (b g) = x.val g) ∧
    ∀ g k, i (y.val g k) = d₁ B b g k

lemma lift_exists (x : cocycles C) : ∃ z : ZTwo A, Lift (i:=i) (q:=q) (B:=B) x z := by
  choose s hs using t.sur
  let b := s ∘ x.val
  have hb : IsLocallyConstant b := x.property.1.comp s
  let z : ZTwo B := ⟨d₁ B b,d_one_lc t.lc hb,d₂_d₁ _ _⟩
  have he (g k : G) : ∃ a, i a = z.val g k := by
    apply (t.seq _).mp
    change q (d₁ B b g k) = 0
    simp only [d₁,b,Function.comp_apply,map_sub,map_add,t.right _ _,hs]
    exact x.property.2 g k
  obtain ⟨y,hy⟩ := pull_cycle t.left t.inj z he
  exact ⟨y,b,hb,fun g => hs _,fun g k => congrFun (congrFun (congrArg Subtype.val hy) g) k⟩

end Sequence
end BUFM.PositiveBG.Signed
end

end


-- KDConnecting
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
variable {i : M →+ N} {q : N →+ L}
namespace Sequence
variable (t : Sequence A B C i q)
include t

lemma same {x : cocycles C} {z y : ZTwo A}
    (h : Lift (i:=i) (q:=q) (B:=B) x z) (h' : Lift (i:=i) (q:=q) (B:=B) x y) :
    qTwo _ z = qTwo _ y := by
  obtain ⟨a,ha,ea,fa⟩ := h
  obtain ⟨b,hb,eb,fb⟩ := h'
  let s := Function.invFun i
  have hs (g : G) : i (s (a g - b g)) = a g - b g :=
    Function.invFun_eq ((t.seq _).mp (by rw [map_sub,ea,eb,sub_self]))
  refine (same_iff z y).mpr ⟨s ∘ (a-b),(ha.sub hb).comp s,?_⟩
  funext g k
  apply t.inj
  simp only [Pi.sub_apply,d₁,Function.comp_apply,map_sub,map_add,t.left _ _,hs,fa,fb]
  abel

def connect (t : Sequence A B C i q) : cocycles C →+ HTwo A where
  toFun x := qTwo A (t.lift_exists x).choose
  map_zero' := by
    rw [← map_zero (qTwo A)]
    apply t.same (t.lift_exists 0).choose_spec
    exact ⟨0,IsLocallyConstant.const _,fun _ => map_zero _,fun g k => by simp [d₁]⟩
  map_add' x y := by
    rw [← map_add (qTwo A)]
    apply t.same (t.lift_exists (x+y)).choose_spec
    obtain ⟨a,ha,ea,fa⟩ := (t.lift_exists x).choose_spec
    obtain ⟨b,hb,eb,fb⟩ := (t.lift_exists y).choose_spec
    refine ⟨a+b,ha.add hb,fun g => by rw [Pi.add_apply,map_add,ea,eb]; rfl,?_⟩
    intro g k
    change i ((t.lift_exists x).choose.val g k + (t.lift_exists y).choose.val g k) = _
    rw [map_add,fa,fb]
    simp only [d₁,Pi.add_apply,map_add]
    abel

lemma connect_apply {x : cocycles C} {z : ZTwo A}
    (h : Lift (i:=i) (q:=q) (B:=B) x z) : t.connect x = qTwo A z :=
  t.same (t.lift_exists x).choose_spec h

lemma connect_ker : t.connect.ker = (oneMap t.right).range := by
  ext x
  constructor
  · intro hx
    let z := (t.lift_exists x).choose
    obtain ⟨a,ha,ea,fa⟩ := (t.lift_exists x).choose_spec
    obtain ⟨b,hb,eb⟩ := (zero_iff z).mp hx
    have hc (g k : G) : d₁ B (a - i ∘ b) g k = 0 := by
      have h : d₁ B a g k = i (d₁ A b g k) :=
        (fa g k).symm.trans (congrArg i (congrFun (congrFun eb g) k))
      simp only [d₁,map_add,map_sub,t.left _ _] at h
      simp only [d₁,Pi.sub_apply,Function.comp_apply,map_sub]
      rw [← sub_eq_zero] at h
      exact Eq.trans (by abel) h
    exact ⟨⟨_,ha.sub (hb.comp i),hc⟩,Subtype.ext (funext fun g =>
      (map_sub q (a g) (i (b g))).trans (by rw [ea,t.zero,sub_zero]))⟩
  · rintro ⟨y,rfl⟩
    rw [AddMonoidHom.mem_ker,← map_zero (qTwo A)]
    apply t.connect_apply
    exact ⟨y.val,y.property.1,fun _ => rfl,fun g k =>
      (map_zero i).trans (y.property.2 g k).symm⟩

lemma connect_range : (down t.left).ker = t.connect.range := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := onto _ _ x
    rw [AddMonoidHom.mem_ker,down_apply] at hx
    obtain ⟨b,hb,eb⟩ := (zero_iff _).mp hx
    have he (g k : G) : i (z.val g k) = d₁ B b g k :=
      congrFun (congrFun eb g) k
    have hc (g k : G) : d₁ C (q ∘ b) g k = 0 := by
      have hh := congrArg q (he g k).symm
      simpa only [d₁,map_add,map_sub,t.right _ _,Function.comp_apply,t.zero] using hh
    exact ⟨⟨_,hb.comp q,hc⟩,t.connect_apply ⟨b,hb,fun _ => rfl,he⟩⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := t.lift_exists y
    rw [AddMonoidHom.mem_ker,t.connect_apply hz,down_apply]
    obtain ⟨b,hb,_,eb⟩ := hz
    exact (zero_iff _).mpr ⟨b,hb,funext fun g => funext (eb g)⟩

end Sequence
end BUFM.PositiveBG.Signed
end

end


-- KDCard
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}

structure Bounded (A : Action G M) : Prop where
  one : Finite (cocycles A)
  two : Finite (HTwo A)

lemma finite_hom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) [Finite f.ker] [Finite Y] : Finite X :=
  Nat.finite_of_card_ne_zero ((card_hom f).symm ▸
    (Nat.mul_pos (Nat.card_pos (α:=f.range)) (Nat.card_pos (α:=f.ker))).ne')

lemma card_range {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (h : Function.Injective f) : Nat.card f.range = Nat.card X :=
  (Nat.card_congr (Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => h (congrArg Subtype.val he),f.rangeRestrict_surjective⟩)).symm

lemma long_card {T₀ T₁ T₂ T₃ T₄ T₅ : Type*}
    [AddCommGroup T₀] [AddCommGroup T₁] [AddCommGroup T₂] [AddCommGroup T₃]
    [AddCommGroup T₄] [AddCommGroup T₅]
    (f : T₀ →+ T₁) (g : T₁ →+ T₂) (h : T₂ →+ T₃) (j : T₃ →+ T₄) (k : T₄ →+ T₅)
    (hf : Function.Injective f) (hg : g.ker = f.range) (hh : h.ker = g.range)
    (hj : j.ker = h.range) (hk : k.ker = j.range) :
    Nat.card T₁ * Nat.card T₃ * Nat.card T₅ =
      Nat.card T₀ * Nat.card T₂ * Nat.card T₄ * Nat.card (T₅ ⧸ k.range) := by
  rw [card_hom g,hg,card_range _ hf,card_hom h,hh,card_hom j,hj,card_hom k,hk,
    k.range.card_eq_card_quotient_mul_card_addSubgroup]
  ac_rfl

variable {i : M →+ N} {q : N →+ L}
namespace Sequence
variable (t : Sequence A B C i q)
include t

lemma abelian : Nat.card N = Nat.card L * Nat.card M := by
  have h : q.ker = i.range := AddSubgroup.ext t.seq
  rw [card_surj q t.sur,h,card_range _ t.inj]

lemma bounded (a : Bounded A) (c : Bounded C) : Bounded B := by
  constructor
  · haveI := a.one
    haveI := c.one
    haveI : Finite (oneMap t.right).ker := by
      rw [t.one_exact]
      exact Finite.of_surjective _ (oneMap t.left).rangeRestrict_surjective
    exact finite_hom (oneMap t.right)
  · haveI := a.two
    haveI := c.two
    haveI : Finite (down t.right).ker := by
      rw [t.two_exact]
      exact Finite.of_surjective _ (down t.left).rangeRestrict_surjective
    exact finite_hom (down t.right)

def defect (t : Sequence A B C i q) : ℕ := Nat.card (HTwo C ⧸ (down t.right).range)

lemma defect_pos (c : Bounded C) : 0 < t.defect := by
  haveI := c.two
  exact Nat.card_pos

lemma defect_eq : t.defect = 1 ↔ Function.Surjective (down t.right) := by
  change (down t.right).range.index = 1 ↔ _
  rw [AddSubgroup.index_eq_one,AddMonoidHom.range_eq_top]

lemma cards :
    Nat.card (cocycles B) * Nat.card (HTwo A) * Nat.card (HTwo C) =
      Nat.card (cocycles A) * Nat.card (cocycles C) * Nat.card (HTwo B) * t.defect := by
  exact long_card (oneMap t.left) (oneMap t.right) t.connect (down t.left) (down t.right)
    t.one_inj t.one_exact t.connect_ker t.connect_range t.two_exact

end Sequence

def ratio (A : Action G M) : ℚ :=
  (Nat.card M : ℚ) * Nat.card (HTwo A) / Nat.card (cocycles A)

lemma Bounded.pos [Finite M] (a : Bounded A) : 0 < ratio A := by
  haveI := a.one
  haveI := a.two
  exact div_pos (mul_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos))
    (by exact_mod_cast Nat.card_pos)

lemma ratio_cards {l m n a b c x y z d : ℕ} (hn : n = l*m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : b*x*z = a*c*y*d) :
    (n:ℚ) * y / b * d = (m:ℚ) * x / a * ((l:ℚ) * z / c) := by
  rw [hn,Nat.cast_mul,div_mul_eq_mul_div,div_mul_div_comm]
  apply (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast (Nat.mul_pos ha hc).ne')).mpr
  exact_mod_cast (show l*m*y*d*(a*c) = m*x*(l*z)*b from by
    calc
      _ = l*m*(a*c*y*d) := by ac_rfl
      _ = _ := by rw [← h]; ac_rfl)

lemma Sequence.ratio_mul (t : Sequence A B C i q) (a : Bounded A) (c : Bounded C) :
    ratio B * t.defect = ratio A * ratio C := by
  haveI := a.one
  haveI := c.one
  haveI := (t.bounded a c).one
  exact ratio_cards t.abelian Nat.card_pos Nat.card_pos Nat.card_pos t.cards
end BUFM.PositiveBG.Signed
end

end


-- KDMass
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
/-- Short exact sequences of actions, also for infinite underlying modules. -/
structure Exact (A : Action G M) (B : Action G N) (C : Action G L)
    (i : M →+ N) (q : N →+ L) : Prop where
  first : LocalRank.Equivariant A B i
  last : LocalRank.Equivariant B C q
  inj : Function.Injective i
  sur : Function.Surjective q
  exact : ∀ n, q n = 0 ↔ ∃ m, i m = n

abbrev Killed (p : ℕ) (M : Type u) [AddCommGroup M] := ∀ m : M, p • m = 0

structure Mass (G : Type u) [Group G] (p : ℕ) where
  value : ∀ {M : Type u} [AddCommGroup M], Action G M → ℚ
  pos : ∀ {M : Type u} [AddCommGroup M] [Finite M] (A : Action G M),
    Killed p M → 0 < value A
  add : ∀ {M N L : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    [Finite M] [Finite N] [Finite L] {A : Action G M} {B : Action G N} {C : Action G L}
    {i : M →+ N} {q : N →+ L}, Exact A B C i q → Killed p N → value B = value A * value C

variable {p : ℕ} {i : M →+ N} {q : N →+ L}
lemma Exact.zero (a : Exact A B C i q) (m : M) : q (i m) = 0 :=
  (a.exact _).mpr ⟨_,rfl⟩

lemma Exact.first_killed (a : Exact A B C i q) (h : Killed p N) : Killed p M :=
  fun m => a.inj (by rw [map_nsmul,h,map_zero])

lemma Exact.last_killed (a : Exact A B C i q) (h : Killed p N) : Killed p L := by
  intro x
  obtain ⟨y,rfl⟩ := a.sur x
  rw [← map_nsmul,h,map_zero]

namespace Mass
variable (F : Mass G p)

lemma one [Subsingleton M] : F.value A = 1 := by
  have s : Exact A A A (AddMonoidHom.id _) 0 :=
    ⟨fun _ _ => rfl,fun _ _ => Subsingleton.elim _ _,fun _ _ h => h,
      fun m => ⟨m,Subsingleton.elim _ _⟩,fun m =>
        ⟨fun _ => ⟨m,rfl⟩,fun _ => Subsingleton.elim _ _⟩⟩
  have h : Killed p M := fun _ => Subsingleton.elim _ _
  have e := F.add s h
  exact (mul_eq_left₀ (F.pos _ h).ne').mp e.symm

lemma iso [Finite M] [Finite N] (h : Killed p N)
    (e : LocalRank.Equivariant A B i) (hi : Function.Bijective i) :
    F.value A = F.value B := by
  let D : Action G (PUnit.{u+1}) := 1
  have s : Exact A B D i 0 :=
    ⟨e,fun _ _ => Subsingleton.elim _ _,hi.1,
      fun _ => ⟨0,Subsingleton.elim _ _⟩,fun m =>
        ⟨fun _ => hi.2 m,fun _ => Subsingleton.elim _ _⟩⟩
  rw [F.add s h,F.one (A:=D),mul_one]

end Mass

def subAct {S : AddSubgroup M} (h : ∀ g, ∀ m ∈ S, A g m ∈ S) : Action G S where
  toFun g := {
    toFun := fun m => ⟨A g m.val,h g _ m.property⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  map_one' := AddMonoidHom.ext fun m => Subtype.ext (DFunLike.congr_fun (map_one A) _)
  map_mul' g k := AddMonoidHom.ext fun m => Subtype.ext (act_mul A g k m.val)

lemma preserve_range (e : LocalRank.Equivariant A B i) :
    ∀ g, ∀ n ∈ i.range, B g n ∈ i.range := by
  rintro g _ ⟨m,rfl⟩
  exact ⟨_,e _ _⟩

abbrev image (e : LocalRank.Equivariant A B i) := subAct (preserve_range e)
lemma image_eq (e : LocalRank.Equivariant A B i) :
    LocalRank.Equivariant A (image e) i.rangeRestrict :=
  fun g m => Subtype.ext (e g m)

lemma cut {E : Action G L} (e : LocalRank.Equivariant A B i)
    (he : LocalRank.Equivariant B E q) (h : q.ker = i.range) :
    Exact (image e) B (image he) i.range.subtype q.rangeRestrict := by
  refine ⟨fun _ _ => rfl,image_eq he,Subtype.val_injective,q.rangeRestrict_surjective,?_⟩
  intro n
  have hx : q.rangeRestrict n = 0 ↔ n ∈ q.ker :=
    ⟨fun t => congrArg Subtype.val t,fun t => Subtype.ext t⟩
  rw [hx,h]
  exact ⟨fun t => ⟨⟨n,t⟩,rfl⟩,fun ⟨m,hm⟩ => hm ▸ m.property⟩
end BUFM.PositiveBG.Signed
end

end


-- KDLong
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
variable {p : ℕ} {i : M →+ N} {q : N →+ L}
namespace Mass
variable (F : Mass G p)

lemma image_killed (h : Killed p N) (i : M →+ N) : Killed p i.range :=
  fun x => Subtype.ext (h x.val)

lemma first_value [Finite M] [Finite N] (h : Killed p N)
    (e : LocalRank.Equivariant A B i) (he : Function.Injective i) :
    F.value A = F.value (image e) :=
  F.iso (image_killed h _) (image_eq e)
    ⟨fun _ _ t => he (congrArg Subtype.val t),i.rangeRestrict_surjective⟩

lemma last_value [Finite N] (h : Killed p N)
    (e : LocalRank.Equivariant A B i) (he : Function.Surjective i) :
    F.value (image e) = F.value B :=
  F.iso (i:=i.range.subtype) (A:=image e) h (fun _ _ => rfl)
    ⟨Subtype.val_injective,fun y => ⟨⟨y,he y⟩,rfl⟩⟩

lemma six {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Finite M] [Finite N] [Finite L] [Finite X] [Finite Y] [Finite Z]
    {D : Action G X} {E : Action G Y} {T : Action G Z}
    {f : L →+ X} {g : X →+ Y} {j : Y →+ Z}
    (e₁ : LocalRank.Equivariant A B i) (e₂ : LocalRank.Equivariant B C q)
    (e₃ : LocalRank.Equivariant C D f) (e₄ : LocalRank.Equivariant D E g)
    (e₅ : LocalRank.Equivariant E T j)
    (h₁ : Function.Injective i) (h₂ : q.ker = i.range) (h₃ : f.ker = q.range)
    (h₄ : g.ker = f.range) (h₅ : j.ker = g.range) (h₆ : Function.Surjective j)
    (hn : Killed p N) (hl : Killed p L) (hx : Killed p X) (hy : Killed p Y) :
    F.value B * F.value D * F.value T = F.value A * F.value C * F.value E := by
  have hz := (cut e₄ e₅ h₅).last_killed hy
  have hz' : Killed p Z := by
    intro z
    obtain ⟨y,rfl⟩ := h₆ z
    rw [← map_nsmul,hy,map_zero]
  rw [F.add (cut e₁ e₂ h₂) hn,F.add (cut e₂ e₃ h₃) hl,
    F.add (cut e₃ e₄ h₄) hx,F.add (cut e₄ e₅ h₅) hy,F.first_value hn e₁ h₁,
    F.last_value hz' e₅ h₆]
  ac_rfl

end Mass
end BUFM.PositiveBG.Signed
end

end


-- KDParts
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Slice
variable (p : ℕ) (M : Type u) [AddCommGroup M]
abbrev times : M →+ M := p • AddMonoidHom.id M
abbrev tors := (times p M).ker
abbrev mod := M ⧸ (times p M).range
abbrev take : M →+ mod p M := QuotientAddGroup.mk' _
variable {M}
lemma take_surj : Function.Surjective (take p M) := QuotientAddGroup.mk'_surjective _
lemma take_eq (m : M) : take p M m = 0 ↔ ∃ n, p • n = m := QuotientAddGroup.eq_zero_iff _
lemma tors_k : Killed p (tors p M) := fun m => Subtype.ext (show p • m.val = 0 from m.property)
lemma mod_k : Killed p (mod p M) := by
  intro x
  obtain ⟨m,rfl⟩ := take_surj p x
  rw [← map_nsmul]
  exact (take_eq _ _).mpr ⟨m,rfl⟩

variable (A : Action G M)
def tor : Action G (tors p M) :=
  subAct (A:=A) (fun g x hx => show p • A g x = 0 by
    rw [← map_nsmul,show p • x = 0 from hx,map_zero])

def rem : Action G (mod p M) where
  toFun g := QuotientAddGroup.map _ _ (A g) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨A g x,(map_nsmul (A g) p x).symm⟩)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨m,rfl⟩ := take_surj p x
    rw [take,QuotientAddGroup.map_mk',map_one]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨m,rfl⟩ := take_surj p x
    rw [take,QuotientAddGroup.map_mk',map_mul]
    rfl

lemma rem_take (g : G) (m : M) : rem p A g (take p M m) = take p M (A g m) := rfl

variable {A} (f : M →+ N)

def tmap : tors p M →+ tors p N :=
  (f.comp (tors p M).subtype).codRestrict _ (fun x => show p • f x.val = 0 by
    rw [← map_nsmul,show p • x.val = 0 from x.property,map_zero])

def rmap : mod p M →+ mod p N :=
  QuotientAddGroup.map _ _ f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_nsmul f p x).symm⟩)

lemma rmap_take (x : M) : rmap p f (take p M x) = take p N (f x) := rfl

lemma tmap_equiv (e : LocalRank.Equivariant A B f) :
    LocalRank.Equivariant (tor p A) (tor p B) (tmap p f) :=
  fun g x => Subtype.ext (e g x.val)

lemma rmap_equiv (e : LocalRank.Equivariant A B f) :
    LocalRank.Equivariant (rem p A) (rem p B) (rmap p f) := by
  intro g x
  obtain ⟨m,rfl⟩ := take_surj p x
  rw [rem_take,rmap_take,e,rmap_take,rem_take]

lemma tmap_inj (h : Function.Injective f) : Function.Injective (tmap p f) :=
  fun _ _ he => Subtype.ext (h (congrArg Subtype.val he))

lemma rmap_surj (h : Function.Surjective f) : Function.Surjective (rmap p f) := by
  intro x
  obtain ⟨n,rfl⟩ := take_surj p x
  obtain ⟨m,rfl⟩ := h n
  exact ⟨take p M m,rfl⟩

end Slice
end BUFM.PositiveBG.Signed
end

end


-- KDSnake
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Exact
open Slice
variable {i : M →+ N} {q : N →+ L} (s : Exact A B C i q) (p : ℕ)
include s

def Lift (i : M →+ N) (q : N →+ L) {p : ℕ} (x : tors p L) (m : M) :=
  ∃ n, q n = x.val ∧ i m = p • n

lemma choose (x : tors p L) : ∃ m, Lift i q x m := by
  obtain ⟨n,hn⟩ := s.sur x.val
  obtain ⟨m,hm⟩ := (s.exact _).mp (show q (p • n) = 0 by
    rw [map_nsmul,hn]; exact x.property)
  exact ⟨m,n,hn,hm⟩

lemma same {x : tors p L} {m n : M} (h : Lift i q x m) (h' : Lift i q x n) :
    take p M m = take p M n := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := h'
  obtain ⟨t,ht⟩ := (s.exact (u-v)).mp (by rw [map_sub,hu,hv,sub_self])
  rw [← sub_eq_zero,← map_sub,take_eq]
  exact ⟨t,s.inj (by rw [map_nsmul,ht,smul_sub,map_sub,eu,ev])⟩

def boundary (s : Exact A B C i q) (p : ℕ) : tors p L →+ mod p M where
  toFun x := take p M (s.choose p x).choose
  map_zero' := by
    rw [← map_zero (take p M)]
    exact s.same p (s.choose p 0).choose_spec ⟨0,map_zero _,by rw [map_zero,smul_zero]⟩
  map_add' x y := by
    rw [← map_add (take p M)]
    apply s.same p (s.choose p _).choose_spec
    obtain ⟨m,hm,em⟩ := (s.choose p x).choose_spec
    obtain ⟨n,hn,en⟩ := (s.choose p y).choose_spec
    exact ⟨m+n,by rw [map_add,hm,hn]; rfl,by rw [map_add,em,en,smul_add]⟩

lemma at_lift {x : tors p L} {m : M} (h : Lift i q x m) : s.boundary p x = take p M m :=
  s.same p (s.choose p x).choose_spec h

lemma natural : LocalRank.Equivariant (tor p C) (rem p A) (s.boundary p) := by
  intro g x
  obtain ⟨m,h⟩ := s.choose p x
  rw [s.at_lift p h,rem_take]
  obtain ⟨n,hn,en⟩ := h
  exact s.at_lift p ⟨B g n,by rw [s.last,hn]; rfl,by rw [s.first,en,map_nsmul]⟩

lemma mid_tor : (tmap p q).ker = (tmap p i).range := by
  ext x
  constructor
  · intro h
    have hx : q x.val = 0 := congrArg Subtype.val (show tmap p q x = 0 from h)
    obtain ⟨m,hm⟩ := (s.exact _).mp hx
    have em : p • m = 0 := s.inj (by rw [map_nsmul,hm,map_zero]; exact x.property)
    exact ⟨⟨m,em⟩,Subtype.ext hm⟩
  · rintro ⟨m,rfl⟩
    exact Subtype.ext (s.zero _)

lemma left_end : (s.boundary p).ker = (tmap p q).range := by
  ext x
  constructor
  · intro h
    obtain ⟨m,hm⟩ := s.choose p x
    rw [AddMonoidHom.mem_ker,s.at_lift p hm,take_eq] at h
    obtain ⟨k,rfl⟩ := h
    obtain ⟨n,hn,en⟩ := hm
    have he : p • (n-i k) = 0 := by rw [smul_sub,← en,map_nsmul,sub_self]
    exact ⟨⟨_,he⟩,Subtype.ext (by change q (n-i k) = _; rw [map_sub,s.zero,sub_zero,hn])⟩
  · rintro ⟨n,rfl⟩
    rw [AddMonoidHom.mem_ker,← map_zero (take p M)]
    exact s.at_lift p ⟨n.val,rfl,(map_zero i).trans
      (show p • n.val = 0 from n.property).symm⟩

lemma right_end : (rmap p i).ker = (s.boundary p).range := by
  ext x
  constructor
  · intro hx
    obtain ⟨m,rfl⟩ := take_surj p x
    rw [AddMonoidHom.mem_ker,rmap_take,take_eq] at hx
    obtain ⟨n,hn⟩ := hx
    have h : p • q n = 0 := by rw [← map_nsmul,hn,s.zero]
    exact ⟨⟨_,h⟩,s.at_lift p ⟨n,rfl,hn.symm⟩⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨m,hm⟩ := s.choose p z
    rw [AddMonoidHom.mem_ker,s.at_lift p hm,rmap_take,take_eq]
    obtain ⟨n,_,he⟩ := hm
    exact ⟨n,he.symm⟩

lemma mid_rem : (rmap p q).ker = (rmap p i).range := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,rfl⟩ := take_surj p x
    rw [AddMonoidHom.mem_ker,rmap_take,take_eq] at hx
    obtain ⟨l,hl⟩ := hx
    obtain ⟨k,rfl⟩ := s.sur l
    obtain ⟨m,hm⟩ := (s.exact (n-p • k)).mp (by rw [map_sub,map_nsmul,hl,sub_self])
    exact ⟨take p M m,by rw [rmap_take,hm,map_sub,(take_eq _ _).mpr ⟨k,rfl⟩,sub_zero]⟩
  · rintro ⟨m,rfl⟩
    obtain ⟨x,rfl⟩ := take_surj p m
    rw [AddMonoidHom.mem_ker,rmap_take,rmap_take,s.zero,map_zero]

end Exact
end BUFM.PositiveBG.Signed
end

end


-- KDBase
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Vector
variable {X Y : Type*} [TopologicalSpace X]

lemma lc_pi {Z : Type*} [Finite Y] {f : X → Y → Z}
    (hf : ∀ y, IsLocallyConstant (fun x => f x y)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro z
  have he : f ⁻¹' {z} = ⋂ y, (fun x => f x y) ⁻¹' {z y} := by
    ext x
    rw [Set.mem_iInter]
    exact funext_iff
  rw [he]
  exact isOpen_iInter_of_finite (fun y => (hf y).isOpen_fiber _)

variable (H : Subgroup G)
abbrev X₀ := G ⧸ H
def origin : X₀ H := (↑(1:G))
def rep (x : X₀ H) : G := if x = origin H then 1 else Cosets.rep H x
lemma rep_origin : rep H (origin H) = 1 := if_pos rfl
lemma rep_mk (x : X₀ H) : (↑(rep H x) : X₀ H) = x := by
  unfold rep
  split
  · exact ‹x = origin H›.symm
  · exact Cosets.rep_mk H x
lemma reaches (x : X₀ H) : rep H x • origin H = x := by
  change rep H x • ((1:G) : X₀ H) = _
  rw [MulAction.Quotient.smul_mk,smul_eq_mul,mul_one,rep_mk]
lemma stabilizer (g : H) : g.val • origin H = origin H := by
  change g.val • ((1:G) : X₀ H) = _
  rw [MulAction.Quotient.smul_mk,smul_eq_mul,mul_one]
  exact (QuotientGroup.eq.mpr (by simpa using g.property : (1:G)⁻¹ * g.val ∈ H)).symm

def f (g : G) (x : X₀ H) : H :=
  ⟨(rep H (g • x))⁻¹ * (g * rep H x), QuotientGroup.eq.mp (by
    rw [rep_mk,← smul_eq_mul,← MulAction.Quotient.smul_mk,rep_mk])⟩

lemma mul_f (g : G) (x : X₀ H) : rep H (g • x) * (f H g x).val = g * rep H x :=
  mul_inv_cancel_left _ _

lemma f_mul (g h : G) (x : X₀ H) :
    f H (g*h) x = f H g (h • x) * f H h x := by
  apply Subtype.ext
  rw [Subgroup.coe_mul]
  apply mul_left_cancel (a:=rep H ((g*h) • x))
  rw [mul_f,mul_smul,← mul_assoc,mul_f,mul_assoc,mul_assoc,mul_f]

lemma f_one (x : X₀ H) : f H 1 x = 1 := by
  have h := f_mul H 1 1 x
  rw [one_mul,one_smul] at h
  exact (mul_eq_left.mp h.symm)

lemma f_origin (h : H) : f H h.val (origin H) = h := by
  apply Subtype.ext
  have e := mul_f H h.val (origin H)
  rwa [stabilizer,rep_origin,one_mul,mul_one] at e

variable {H}

lemma f_cont (ho : IsOpen (H:Set G)) (x : X₀ H) :
    Continuous (fun g : G => f H g x) :=
  Continuous.subtype_mk (((Cosets.move_lc ho x).comp (rep H)).continuous.inv.mul
    (continuous_id.mul continuous_const)) _

lemma f_inv_cont (ho : IsOpen (H:Set G)) (x : X₀ H) :
    Continuous (fun g : G => f H g (g⁻¹ • x)) := by
  have e (g : G) : f H g (g⁻¹ • x) = (f H g⁻¹ x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← f_mul,mul_inv_cancel,f_one])
  simp_rw [e]
  exact ((f_cont ho x).comp continuous_inv).inv
end Vector
end BUFM.PositiveBG.Signed
end

end
