import CoreBatch10151
import CoreBatch10345
import CoreBatch10248
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.ByContra
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Order.Filter.Basic


-- PencilJInterpolation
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

variable {E : Type v} [Field E] [CharZero E] {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m)
  (τ : K →ₐ[ℚ] E)

variable (hs : ∑ i,s i = 0)

variable [IsAlgClosed E] {R : Type*} [CommRing R] {n : ℕ} [CharP R n]
    (π : 𝓞 E →+* R) (hm : 2 < m) (hc : Indices.conductor m)

theorem reduce_one {x : 𝓞 K} (hr : (n:𝓞 K) ∣ x-1) (σ : K →ₐ[ℚ] E) :
    π (extInt σ x) = 1 := by
  let f := π.comp (extInt σ)
  obtain ⟨b,hb⟩ := hr
  apply sub_eq_zero.mp
  change f x - 1 = 0
  rw [←map_one f,←map_sub,hb,map_mul,map_natCast,CharP.cast_eq_zero _ n,zero_mul]

variable {A : Type*} [Fintype A] (v : A → PrimeOf K) (h : ∀ i, Regular m (red (v i)))
  {x : 𝓞 K} (hx : x ≠ 0) (hi : Ideal.span {x} = ∏ i, (v i).asIdeal)
  (hr : ((m^2:ℕ):𝓞 K) ∣ x-1) (hn : (n:𝓞 K) ∣ x-1)

include hz hs hx hi hc hr hn in
theorem reduce_N : (∏ i,π (extInt τ ((h i).N s))) = 1 := by
  have he : extInt τ (∏ i,(h i).N s) =
      ∏ σ : K →ₐ[ℚ] E, (extInt σ x) ^ degree s (indexAt hz τ σ).val := by
    apply RingOfIntegers.ext
    change τ (∏ i,(h i).N s:𝓞 K) = inc E _
    rw [full_formula hz τ v h hx hi hs hc hr,map_prod]
    simp only [typeAt,zpow_natCast,map_pow]
    rfl
  rw [←map_prod,←map_prod,he,map_prod]
  exact prod_eq_one (fun σ _ => by rw [map_pow,reduce_one π hn,one_pow])

include π hz hi hn hm in
theorem reduce_Q : (∏ i,(Fintype.card (kappa (v i)):R)) = 1 := by
  have he := Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ ℤ⁰ x
  have hx' := norm_positive hz hm x
  rw [RingOfIntegers.coe_eq_algebraMap,he] at hx'
  have hnn : 0 ≤ Algebra.norm ℤ x := by
    simpa using hx'
  have hu : ∏ σ : K →ₐ[ℚ] E, extInt σ x =
      ((Ideal.absNorm (Ideal.span {x})):𝓞 E) := by
    apply RingOfIntegers.ext
    change inc E _ = inc E _
    rw [map_prod,map_natCast,Ideal.absNorm_span_singleton,Int.cast_natAbs,abs_of_nonneg hnn]
    change ∏ σ : K →ₐ[ℚ] E, σ x = _
    rw [←Algebra.norm_eq_prod_embeddings,RingOfIntegers.coe_eq_algebraMap,he]
    simp
  rw [hi,map_prod,Nat.cast_prod] at hu
  have h₀ := congrArg π hu
  rw [map_prod,map_prod] at h₀
  simpa only [reduce_one π hn,prod_const_one,map_natCast,norm_card] using h₀.symm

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

variable [IsAlgClosed E] {R : Type*} [CommRing R] {n : ℕ} [CharP R n]
    (π : 𝓞 E →+* R) (hm : 2 < m) (hc : Indices.conductor m)

theorem Q_unit (R : Type*) [CommRing R] [CharP R n] {v : PrimeOf K}
    (hn : (n:kappa v) ≠ 0) : IsUnit (Fintype.card (kappa v):R) := by
  obtain ⟨f,-,hp,hq⟩ := over_card v
  rw [Ne,CharP.cast_eq_zero_iff _ (over v)] at hn
  have h : (Fintype.card (kappa v)).Coprime n := hq ▸ (hp.coprime_iff_not_dvd.mpr hn).pow_left f
  have h' := ((ZMod.isUnit_iff_coprime _ _).mpr h).map (ZMod.castHom (dvd_refl n) R)
  rw [map_natCast] at h'
  exact h'

include hs in
theorem N_unit {v : PrimeOf K} (h : Regular m (red v)) (ho : Odd m)
    (hn : (n:kappa v) ≠ 0) : IsUnit (π (extInt τ (h.N s))) := by
  apply isUnit_of_mul_isUnit_left (y:=π (extInt τ (h.N (-s))))
  rw [←map_mul,←map_mul,h.opposite_number hs ho,map_pow,map_pow,map_natCast,map_natCast]
  exact (Q_unit _ hn).pow _

def finite_local (s : J → ZMod m) (v : PrimeOf K) : Rˣ :=
  if h : Regular m (red v) then
    if e : ∃ u : Rˣ, u.val * (Fintype.card (kappa v):R) = π (extInt τ (h.N s))
    then e.choose else 1
  else 1

include hs in
theorem finite_local_formula {v : PrimeOf K} (h : Regular m (red v)) (ho : Odd m)
    (hn : (n:kappa v) ≠ 0) :
    (finite_local τ π s v).val * (Fintype.card (kappa v):R) = π (extInt τ (h.N s)) := by
  have he : ∃ u : Rˣ, u.val * (Fintype.card (kappa v):R) = π (extInt τ (h.N s)) := by
    have ha := N_unit τ hs π h ho hn
    have hb := Q_unit R hn
    refine ⟨ha.unit * hb.unit⁻¹,?_⟩
    rw [Units.val_mul,ha.unit_spec,mul_assoc,show (hb.unit⁻¹).val * (Fintype.card (kappa v):R) = 1 from Units.inv_mul _,mul_one]
  rw [finite_local,dif_pos h,dif_pos he]
  exact he.choose_spec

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

variable [IsAlgClosed E] {R : Type*} [CommRing R] {n : ℕ} [CharP R n]
    (π : 𝓞 E →+* R) (hm : 2 < m) (hc : Indices.conductor m)

include hz hs hm hc in
theorem finite_integral {x : 𝓞 K} (hx : x ≠ 0)
    (hr : ((m^2*n:ℕ):𝓞 K) ∣ x-1) {a : Kˣ} (ha : (x:K) = a.val) :
    by_prime (finite_local τ π s) (principal K a) = 1 := by
  have hr₁ := (Nat.cast_dvd_cast (dvd_mul_right (m^2) n)).trans hr
  have hr₂ := (Nat.cast_dvd_cast (dvd_mul_left n (m^2))).trans hr
  obtain ⟨A,hA,v,hi,hu⟩ := split_principal hx hr
  have hh (i : A) : Regular m (red (v i)) ∧ (n:kappa (v i)) ≠ 0 := by
    have ht := hu i
    rw [Nat.cast_mul,Nat.cast_pow] at ht
    exact ⟨⟨fun h => ht (by rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul]),⟨ζ,hz⟩⟩,
      fun h => ht (by rw [h,mul_zero])⟩
  rw [factor_principal _ ha v hi]
  apply Units.ext
  change Units.coeHom R _ = 1
  rw [map_prod]
  have hprod := reduce_N hz τ hs π hc v (fun i => (hh i).1) hx hi hr₁ hr₂
  rw [←mul_one (∏ i, Units.coeHom R (finite_local τ π s (v i)))]
  conv_lhs => rhs; rw [←reduce_Q hz π hm v hi hr₂]
  rw [←prod_mul_distrib,←hprod]
  exact prod_congr rfl fun i _ => finite_local_formula τ hs π (hh i).1 hc.1 (hh i).2

include hz hs hm hc in
theorem finite_ray {x : Kˣ} (hr : InRay (m^2*n) x) :
    by_prime (finite_local τ π s) (principal K x) = 1 := by
  obtain ⟨a,b,ha,hb,h₁,h₂,he⟩ := hr
  let α := Units.mk0 (a:K) (RingOfIntegers.coe_ne_zero_iff.mpr ha)
  let β := Units.mk0 (b:K) (RingOfIntegers.coe_ne_zero_iff.mpr hb)
  have hx : α = x * β := Units.ext he
  have hA := finite_integral hz τ hs π hm hc ha h₁ (a:=α) rfl
  have hB := finite_integral hz τ hs π hm hc hb h₂ (a:=β) rfl
  rw [hx,map_mul,map_mul,hB,mul_one] at hA
  exact hA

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

variable [IsAlgClosed E] {R : Type*} [CommRing R] {n : ℕ} [CharP R n]
    (π : 𝓞 E →+* R) (hm : 2 < m) (hc : Indices.conductor m)

open PositiveBG.SinglePlace Reduction Primes

theorem regular_point (v : Place K) (hv : v ∉ atPrime K m) (hζ : IsPrimitiveRoot ζ m) :
    Regular m (red (point v)) := by
  refine ⟨fun h => hv ?_,⟨ζ,hζ⟩⟩
  rw [← map_natCast (red (point v)),Ideal.Quotient.eq_zero_iff_mem] at h
  exact h

theorem not_mem (v : Place K) {b : ℕ} (hv : v ∉ atPrime K b) : (b:kappa (point v)) ≠ 0 := by
  intro h
  rw [← map_natCast (red (point v)),Ideal.Quotient.eq_zero_iff_mem] at h
  exact hv h

theorem good_mul (v : Place K) {b : ℕ} (hv : v ∉ atPrime K m) (hb : v ∉ atPrime K b) :
    v ∉ atPrime K (m^2*b) := by
  intro h
  have h₀ : red (point v) (↑(m^2*b:ℕ)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_natCast,Nat.cast_mul,Nat.cast_pow] at h₀
  exact mul_ne_zero (pow_ne_zero 2 (not_mem v hv)) (not_mem v hb) h₀

include hz hs hm hc in
theorem interpolate (Q : RayAvatar.Quotient K (m^2*n)) :
    ∃ χ : GK K →* Rˣ, IsLocallyConstant χ ∧
      ∀ z : Frobenius K, ∀ hv : z.v ∉ atPrime K m, z.v ∉ atPrime K n →
        (χ z.φ⁻¹).val * (Primes.norm z.v:R) =
          π (extInt τ ((regular_point z.v hv hz).N s)) := by
  let f := (by_prime (finite_local τ π s)).comp (Dwork.Hecke.away K (m^2*n)).subtype
  have hf : Q.cl.ker ≤ f.ker := by
    intro I hI
    obtain ⟨x,hx,he⟩ := Q.principalRay I hI
    change by_prime (finite_local τ π s) I.val = 1
    rw [←he]
    exact finite_ray hz τ hs π hm hc hx
  let g := MonoidHom.liftOfSurjective Q.cl Q.onto ⟨f,hf⟩
  have he : g.comp Q.cl = f := congrArg Subtype.val
    ((MonoidHom.liftOfSurjective Q.cl Q.onto).symm_apply_apply ⟨f,hf⟩)
  refine ⟨g.comp Q.recMap,Q.locally.comp g,fun z hv hn => ?_⟩
  rw [MonoidHom.comp_apply,Q.geometric z (good_mul z.v hv hn),←MonoidHom.comp_apply,he]
  change (by_prime (finite_local τ π s) (primeIdeal (primeOf (point z.v)))).val * _ = _
  rw [by_prime_spec,show Primes.norm z.v = _ from prime_norm (point z.v)]
  exact finite_local_formula τ hs π (regular_point z.v hv hz) hc.1 (not_mem _ hn)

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

theorem scalar_dvd (E : Type v) [Field E] [CharZero E] (n r : ℕ) (hn : n ≠ 0) :
    (n:𝓞 E) ∣ (r:𝓞 E) ↔ n ∣ r := by
  refine ⟨?_,Nat.cast_dvd_cast⟩
  rintro ⟨y,hy⟩
  have he := congrArg (inc E) hy
  rw [map_natCast,map_mul,map_natCast] at he
  have hh : IsIntegral ℤ ((r:ℚ)/n) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ E).injective).mp
    rw [map_div₀,map_natCast,map_natCast,he,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]
    exact y.prop
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn)] at hz
  rw [←Int.natCast_dvd_natCast]
  refine ⟨z,(algebraMap ℤ ℚ).injective_int ?_⟩
  rw [map_natCast,map_mul,map_natCast,mul_comm,hz]

abbrev coeffRing (E : Type v) [Field E] (n : ℕ) :=
  𝓞 E ⧸ Ideal.span ({(n:𝓞 E)}:Set (𝓞 E))

abbrev coeffMap (E : Type v) [Field E] (n : ℕ) : 𝓞 E →+* coeffRing E n :=
  Ideal.Quotient.mk _

scoped instance coeffChar (E : Type v) [Field E] [CharZero E] (n : ℕ) [NeZero n] :
    CharP (coeffRing E n) n where
  cast_eq_zero_iff r := by
    rw [← map_natCast (coeffMap E n),Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton,scalar_dvd _ _ _ (NeZero.ne n)]

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.finite_ray
#print axioms BUFM.PoleProof.Jacobi.General.interpolate
#print axioms BUFM.PoleProof.Jacobi.General.coeffChar

end


-- KDFraction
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
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
open IsDiscreteValuationRing
variable {p : ℕ} [Fact p.Prime]

abbrev digit (p : ℕ) := PUnit.{u+1} → ZMod p
lemma digit_card (p : ℕ) [NeZero p] : Nat.card (digit.{u} p) = p := by
  rw [digit,Nat.card_fun,Nat.card_zmod,Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance,inferInstance⟩,pow_one]

lemma norm_Z (F : Mass G p) :
    F.norm (LocalRank.trivial G Integer.{u}) = F.value (LocalRank.trivial G (digit.{u} p)) := by
  haveI := (Orbit.integer_parts PUnit.{u+1} p).right
  haveI := Orbit.integer_tor PUnit.{u+1} p
  rw [Mass.norm,F.one (A:=tor p _),div_one]
  refine F.iso (i:=Orbit.rez PUnit.{u+1} p) (Orbit.base_k _) ?_ (Orbit.rez_bij _ _)
  intro g x
  obtain ⟨x,rfl⟩ := take_surj p x
  rfl

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] [CharZero R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    (σ : G →* RingAut R) (τ : G →* RingAut K)
    (c : ∀ g x, τ g (algebraMap R K x) = algebraMap R K (σ g x))
    {t : R} (fix : ∀ g, σ g t = t) (ht : t ∈ maximalIdeal R) (hn : t ≠ 0)

include c fix ht hn
lemma fraction (F : Mass G p) :
    Parts p (units K) ∧ F.norm (unitAction τ) = F.norm (ringAction σ) *
      F.value (LocalRank.trivial G (digit.{u} p)) := by
  obtain ⟨u,hu⟩ := exists_irreducible R
  have s := valuation_exact σ τ c hu
  obtain ⟨a,r⟩ := ring_norm σ fix F ht hn
  have b := Orbit.integer_parts PUnit.{u+1} p
  exact ⟨s.middle a b,by rw [F.norm_exact s a b,r,norm_Z]⟩
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDQuotient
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
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
variable {S : Type u} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Finite (ResidueField S)]
    [Algebra R S] [Module.Finite R S] [IsDomain R] (hi : Function.Injective (algebraMap R S))
    [Module R M] (f : M →ₗ[R] S)

include hi in
lemma lattice (h : ∀ y : S, ∃ r : R, r ≠ 0 ∧ r • y ∈ LinearMap.range f) :
    Finite (S ⧸ f.toAddMonoidHom.range) := by
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R:=R) (M:=S))
  choose r hr he using h
  let d := ∏ y ∈ s, r y
  have hn : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => hr _)
  have hd : ∀ y : S, d • y ∈ LinearMap.range f := by
    let U := (LinearMap.range f).comap (d • LinearMap.id)
    have hU : Submodule.span R (s : Set S) ≤ U := by
      rw [Submodule.span_le]
      intro y hy
      change d • y ∈ LinearMap.range f
      obtain ⟨v,hv⟩ := Finset.dvd_prod_of_mem r (show y ∈ s from hy)
      rw [show d = r y * v from hv,mul_comm,mul_smul]
      exact Submodule.smul_mem _ _ (he y)
    rw [hs] at hU
    exact fun y => hU (Submodule.mem_top)
  let a := algebraMap R S d
  have ha : a ≠ 0 := (map_ne_zero_iff _ hi).mpr hn
  haveI := trunc_finite ha
  let q := QuotientAddGroup.mk' f.toAddMonoidHom.range
  let u : (S ⧸ ideal a) →+ (S ⧸ f.toAddMonoidHom.range) :=
    QuotientAddGroup.lift (ideal a).toAddSubgroup q (by
      intro x hx
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp (show x ∈ ideal a from hx)
      obtain ⟨z,hz⟩ := hd y
      rw [Algebra.smul_def] at hz
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨z,hz⟩)
  refine Finite.of_surjective u ?_
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  exact ⟨Ideal.Quotient.mk _ y,rfl⟩

variable (p : ℕ) (X : Type u)
def piMap : mod p (X → M) →+ (X → mod p M) :=
  QuotientAddGroup.lift _ ((take p M).compLeft X) (by
    rintro _ ⟨x,rfl⟩
    exact funext fun i => (take_eq _ _).mpr ⟨x i,rfl⟩)

lemma piMap_take (x : X → M) : piMap p X (take p _ x) = fun i => take p M (x i) := rfl
lemma piMap_bij : Function.Bijective (piMap p X (M:=M)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨y,rfl⟩ := take_surj p x
    intro h
    choose z hz using fun i => (take_eq p (y i)).mp (congrFun h i)
    exact (take_eq p _).mpr ⟨z,funext hz⟩
  · intro x
    choose y hy using fun i => take_surj p (x i)
    exact ⟨take p _ y,funext hy⟩

lemma pi_tors [Subsingleton (tors p M)] : Subsingleton (tors p (X → M)) := by
  refine ⟨fun x y => Subtype.ext (funext fun i => ?_)⟩
  let v := fun a : tors p (X → M) => (⟨a.val i,congrFun a.property i⟩ : tors p M)
  exact congrArg Subtype.val (Subsingleton.elim (v x) (v y))

lemma pi_parts [Finite X] (h : Parts p M) [Subsingleton (tors p M)] : Parts p (X → M) := by
  haveI := h.right
  haveI := pi_tors p X (M:=M)
  exact ⟨inferInstance,Finite.of_injective _ (piMap_bij _ _).1⟩
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- GExtension
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] {K : Type w} [Field K] [IsAlgClosed K]

theorem integral_extension (hi : Function.Injective (algebraMap A B)) (f : A →+* K) :
    ∃ g : B →+* K, g.comp (algebraMap A B)=f := by
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q,hQ,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S:=B) (RingHom.ker f) (by
      intro x hx
      rw [RingHom.mem_ker.mp hx |> fun he ↦ hi (he.trans (map_zero _).symm)]
      exact Ideal.zero_mem _)
  let P := Q.comap (algebraMap A B)
  let f₁ := Ideal.Quotient.lift P f (by
    intro a ha
    rw [show P=RingHom.ker f from hc] at ha
    exact ha)
  have hf : Function.Injective f₁ := by
    intro x y h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    rw [show P=RingHom.ker f from hc,RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr h
  letI : Algebra (A ⧸ P) K := f₁.toAlgebra
  haveI : FaithfulSMul (A ⧸ P) K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  haveI : FaithfulSMul (A ⧸ P) (B ⧸ Q) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    intro x y h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    change algebraMap A B (x-y) ∈ Q
    rw [map_sub]
    exact Ideal.Quotient.eq.mp h
  let g : (B ⧸ Q) →ₐ[A ⧸ P] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q),
    RingHom.ext fun a ↦ g.commutes (Ideal.Quotient.mk P a)⟩

theorem integral_extension' (K : Type w) [Field K] [IsAlgClosed K]
    {R : Type x} [CommRing R] [Algebra R K]
    (hi : Function.Injective (algebraMap A B))
    (hj : Function.Injective (algebraMap R K))
    (hc : ∀ x : K, IsIntegral R x → ∃ y, algebraMap R K y=x) (f : A →+* R) :
    ∃ g : B →+* R, g.comp (algebraMap A B)=f := by
  obtain ⟨g,hg⟩ := integral_extension hi ((algebraMap R K).comp f)
  choose s hs using fun b ↦ hc (g b) (IsIntegral.map_of_comp_eq f g hg.symm
    (Algebra.IsIntegral.isIntegral b))
  let t : B →+* R :=
    { toFun := s
      map_zero' := hj (by rw [hs,map_zero,map_zero])
      map_one' := hj (by rw [hs,map_one,map_one])
      map_add' := fun _ _ ↦ hj (by rw [hs,map_add,map_add,hs,hs])
      map_mul' := fun _ _ ↦ hj (by rw [hs,map_mul,map_mul,hs,hs]) }
  refine ⟨t,RingHom.ext fun a ↦ hj ?_⟩
  change algebraMap R K (s (algebraMap A B a)) = _
  rw [hs]
  exact DFunLike.congr_fun hg a

#print axioms integral_extension'
end BUFM.Periods.Specializations
end

end


-- GOrbit
section





set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {A : Type u} [CommRing A] {F : Type v} [Field F]
    {Ω : Type w} [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]
    [Algebra A F] [Algebra F Ω] [IsScalarTower A F Ω]
    {k : Type x} [Field k] {k' : Type y} [CommRing k']
local notation "D" => integralClosure A Ω

def conj (σ : Ω ≃ₐ[F] Ω) : D →ₐ[A] D :=
  (((σ.restrictScalars A).toAlgHom.comp (D).val).codRestrict D fun z ↦
    IsIntegral.map (σ.restrictScalars A) (show IsIntegral A z.val from z.property))

theorem conj_apply (σ : Ω ≃ₐ[F] Ω) (z : D) : (conj σ z).val = σ z.val := rfl

variable [Normal F Ω]

theorem orbit_prod (F : Type v) [Field F] [Algebra F Ω] [Normal F Ω] (x : Ω) :
    ∃ s : Multiset (Ω ≃ₐ[F] Ω),
      (s.map fun σ ↦ X-C (σ x)).prod = (minpoly F x).map (algebraMap F Ω) := by
  let P := (minpoly F x).map (algebraMap F Ω)
  have hx : IsAlgebraic F x := Algebra.IsAlgebraic.isAlgebraic x
  have hp : P.Monic := (minpoly.monic hx.isIntegral).map _
  have h : ∀ y ∈ P.roots, ∃ σ : Ω ≃ₐ[F] Ω, σ x=y := by
    intro y hy
    apply minpoly.exists_algEquiv_of_root' hx
    rw [←eval_map_algebraMap]
    exact (mem_roots hp.ne_zero).mp hy
  choose! f hf using h
  refine ⟨P.roots.map f,?_⟩
  change _ = P
  conv_rhs => rw [eq_prod_roots_of_monic_of_splits_id hp (IsAlgClosed.splits P)]
  rw [Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun y hy ↦ by
    simp only [Function.comp_apply,hf y hy])

theorem orbit_coefficient (F : Type v) [Field F] [Algebra A F] [Algebra F Ω]
    [IsScalarTower A F Ω] [Normal F Ω] (k' : Type y) [CommRing k']
    (z : D) (ρ : D →+* k) (hz : ρ z ≠ 0) :
    ∃ a : D, ρ a ≠ 0 ∧ a.val ∈ (algebraMap F Ω).range ∧
      ∀ τ : D →+* k', τ a ≠ 0 → ∃ σ : Ω ≃ₐ[F] Ω, τ (conj σ z) ≠ 0 := by
  obtain ⟨s,hs⟩ := orbit_prod F z.val
  let P := (s.map fun σ ↦ X-C (conj σ z)).prod
  let i := (D).val.toRingHom
  have hi : Function.Injective i := Subtype.val_injective
  have he : P.map i = (minpoly F z.val).map (algebraMap F Ω) := by
    unfold P
    rw [Polynomial.map_multiset_prod,Multiset.map_map,←hs]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun σ _ ↦ by
      simp only [Function.comp_apply,Polynomial.map_sub,map_X,map_C]; rfl)
  have hp : Polynomial.eval z P = 0 := by
    apply hi
    rw [←eval₂_at_apply,←eval_map,he,map_zero,eval_map_algebraMap]
    exact minpoly.aeval F z.val
  let Q := P-X^s.card
  have hq : ρ (Polynomial.eval z Q) ≠ 0 := by
    unfold Q
    rw [eval_sub,hp,eval_pow,eval_X,map_sub,map_zero,map_pow,zero_sub]
    exact neg_ne_zero.mpr (pow_ne_zero _ hz)
  have h : ∃ n : ℕ, ρ (Q.coeff n) ≠ 0 := by
    by_contra! hn
    have h₀ : Q.map ρ=0 := Polynomial.ext fun n ↦ by rw [coeff_map,hn,coeff_zero]
    rw [←eval₂_at_apply,←eval_map,h₀,eval_zero] at hq
    exact hq rfl
  obtain ⟨n,hn⟩ := h
  refine ⟨Q.coeff n,hn,⟨(minpoly F z.val-X^s.card).coeff n,?_⟩,?_⟩
  · change _ = i _
    unfold Q
    rw [←coeff_map,←coeff_map,Polynomial.map_sub,Polynomial.map_sub,
      Polynomial.map_pow,Polynomial.map_pow,map_X,map_X,he]
  intro τ ht
  by_contra! hτ
  have h₀ : Q.map τ = 0 := by
    unfold Q P
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_multiset_prod,Multiset.map_map]
    have hfun : Polynomial.map τ ∘ (fun σ : Ω ≃ₐ[F] Ω ↦ X-C (conj σ z)) =
        fun _ ↦ (X : k'[X]) := by
      funext σ
      rw [Function.comp_apply,Polynomial.map_sub,map_X,map_C,hτ,C_0,sub_zero]
    rw [hfun,Multiset.map_const',Multiset.prod_replicate,sub_self]
  exact ht (by rw [←coeff_map,h₀,coeff_zero])

#print axioms orbit_coefficient
end BUFM.Periods.Specializations
end

end


-- GPrimitive
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    {A : Type v} [CommRing A] [IsDomain A] {B : Type w} [CommRing B]

theorem compare (a b : R) : a ∣ b ∨ b ∣ a := by
  obtain ⟨c,h|h⟩ := ValuationRing.cond a b
  · exact .inl ⟨c,h.symm⟩
  · exact .inr ⟨c,h.symm⟩

theorem exists_min_dvd {ι : Type x} (f : ι → R) {s : Finset ι} (h : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, f i ∣ f j := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty h)
  | @insert i s _ ih =>
    by_cases he : s.Nonempty
    · obtain ⟨j,hj,m⟩ := ih he
      rcases compare (f i) (f j) with hij|hji
      · refine ⟨i,Finset.mem_insert_self _ _,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact dvd_refl _
        exact hij.trans (m _ hk)
      · refine ⟨j,Finset.mem_insert_of_mem hj,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact hji
        exact m _ hk
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at *
    simp

def Factors (i : R →+* A) (ρ : A →+* B) : Prop :=
  ∀ x : A, x ≠ 0 → ∃ a : R, a≠0 ∧ ∃ z, x=i a*z ∧ ρ z≠0

theorem Factors.finite {i : R →+* A} {ρ : A →+* B} (h : Factors i ρ)
    {ι : Type x} (f : ι → A) {s : Finset ι} (hs : s.Nonempty)
    (hf : ∀ j ∈ s, f j ≠ 0) :
    ∃ a : R, a≠0 ∧ (∀ j ∈ s, i a ∣ f j) ∧ ∃ j ∈ s, ∃ z, f j=i a*z ∧ ρ z≠0 := by
  choose! a ha z hz hy using fun j hj ↦ h (f j) (hf j hj)
  obtain ⟨j,hj,m⟩ := exists_min_dvd a hs
  refine ⟨a j,ha j hj,?_,j,hj,z j,hz j hj,hy j hj⟩
  intro k hk
  exact (map_dvd i (m _ hk)).trans ⟨z k,hz k hk⟩

theorem Factors.polynomial {i : R →+* A} {ρ : A →+* B} (h : Factors i ρ) :
    Factors (C.comp i) (mapRingHom ρ) := by
  intro P hP
  have hs : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (by simpa only [Ne,support_eq_empty] using hP)
  obtain ⟨a,ha,h₁,j,_,z,hz,hy⟩ := h.finite P.coeff hs (fun j hj ↦ mem_support_iff.mp hj)
  have hd : C (i a) ∣ P := (C_dvd_iff_dvd_coeff _ _).mpr fun n ↦ by
    by_cases hn : n ∈ P.support
    · exact h₁ _ hn
    rw [not_ne_iff.mp (mt mem_support_iff.mpr hn)]
    exact dvd_zero _
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨a,ha,Q,hQ,?_⟩
  have hi : i a ≠ 0 := by
    intro e
    rw [e,C_0,zero_mul] at hQ
    exact hP hQ
  rw [hQ,coeff_C_mul] at hz
  have he := mul_left_cancel₀ hi hz
  intro h₀
  have h₁ := congrArg (fun p : B[X] ↦ p.coeff j) h₀
  change (Q.map ρ).coeff j = (0:B[X]).coeff j at h₁
  rw [coeff_map,he,coeff_zero] at h₁
  exact hy h₁

variable [IsLocalRing R]
theorem ground_factors (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
    [IsLocalRing R] : Factors (RingHom.id R) (residue R) :=
  fun x hx ↦ ⟨x,hx,1,(mul_one _).symm,by rw [map_one];exact one_ne_zero⟩

def reduce (R : Type u) [CommRing R] [IsLocalRing R] := mapRingHom (residue R)

theorem poly_factors (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
    [IsLocalRing R] : Factors C (reduce R) := (ground_factors R).polynomial

theorem pair_factors {f g : R[X]} (hf : f≠0) (hg : g≠0) :
    ∃ a : R, a≠0 ∧ ∃ f₀ g₀ : R[X], f=C a*f₀ ∧ g=C a*g₀ ∧ (reduce R f₀≠0 ∨ reduce R g₀≠0) := by
  obtain ⟨a,ha,f₀,hf₀,hf'⟩ := poly_factors R f hf
  obtain ⟨b,hb,g₀,hg₀,hg'⟩ := poly_factors R g hg
  rcases compare a b with ⟨c,rfl⟩|⟨c,rfl⟩
  · exact ⟨a,ha,f₀,C c*g₀,hf₀,by rw [hg₀,map_mul,mul_assoc],Or.inl hf'⟩
  · exact ⟨b,hb,C c*f₀,g₀,by rw [hf₀,map_mul,mul_assoc],hg₀,Or.inr hg'⟩

#print axioms pair_factors
end BUFM.Periods.Specializations
end

end


-- GTransfer
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [IsLocalRing R]
    {F : Type v} [Field F] {Ω : Type w} [Field Ω] [IsAlgClosed Ω]
    [Algebra R[X] Ω] [Algebra R[X] F] [IsFractionRing R[X] F]
    [Algebra F Ω] [IsScalarTower R[X] F Ω] [Normal F Ω]
    {k : Type x} [Field k] {l : Type y} [Field l]
local notation "D" => integralClosure R[X] Ω

theorem homogeneous (F : Type v) [Field F] [Algebra R[X] F] [IsFractionRing R[X] F]
    [Algebra F Ω] [IsScalarTower R[X] F Ω]
    {z : Ω} (hz : z≠0) (h : z ∈ (algebraMap F Ω).range) :
    ∃ f g : R[X], algebraMap R[X] Ω f = z*algebraMap R[X] Ω g ∧
      (reduce R f≠0 ∨ reduce R g≠0) := by
  obtain ⟨a,rfl⟩ := h
  have ha : a≠0 := by rintro rfl; exact hz (map_zero _)
  obtain ⟨f,g,hg,hfg⟩ := IsFractionRing.div_surjective (A:=R[X]) a
  have hf : f ≠ 0 := by rintro rfl;rw [map_zero,zero_div] at hfg; exact ha hfg.symm
  have hgn := nonZeroDivisors.ne_zero hg
  have hgg : algebraMap R[X] F g ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hgn
  have hfe := (div_eq_iff hgg).mp hfg
  obtain ⟨b,hb,f₀,g₀,hf₀,hg₀,h₀⟩ := pair_factors hf hgn
  have hh : algebraMap R[X] F f₀ = a * algebraMap R[X] F g₀ := by
    apply mul_left_cancel₀ (show algebraMap R[X] F (C b) ≠ 0 from
      mt IsFractionRing.to_map_eq_zero_iff.mp (C_ne_zero.mpr hb))
    rw [←map_mul,←hf₀,hfe,hg₀,map_mul,mul_left_comm]
  refine ⟨f₀,g₀,?_,h₀⟩
  rw [IsScalarTower.algebraMap_apply R[X] F Ω,IsScalarTower.algebraMap_apply R[X] F Ω,hh,map_mul]

theorem move (F : Type v) [Field F] [Algebra R[X] F] [IsFractionRing R[X] F]
    [Algebra F Ω] [IsScalarTower R[X] F Ω] [Normal F Ω]
    (l : Type y) [Field l] (z : D) (ρ : D →+* k)
    (hg : ∀ P, ρ (algebraMap R[X] D P) ≠ 0 ↔ reduce R P≠0)
    (hz : ρ z ≠ 0) :
    ∃ f : R[X], reduce R f≠0 ∧
      ∀ τ : D →+* l, τ (algebraMap R[X] D f) ≠ 0 →
        ∃ σ : Ω ≃ₐ[F] Ω, τ (conj σ z) ≠ 0 := by
  obtain ⟨a,ha,hf,hm⟩ := orbit_coefficient F l z ρ hz
  have h₀ : a.val ≠ 0 := by
    intro e
    exact ha ((congrArg ρ (show a=0 from Subtype.ext e)).trans (map_zero _))
  obtain ⟨f,g,he,hu⟩ := homogeneous (R:=R) F h₀ hf
  have he' : algebraMap R[X] D f = a*algebraMap R[X] D g := Subtype.ext he
  refine ⟨f,?_,?_⟩
  · rcases hu with h|h
    · exact h
    apply (hg f).mp
    rw [he',map_mul]
    exact mul_ne_zero ha ((hg g).mpr h)
  intro τ ht
  apply hm τ
  rw [he',map_mul] at ht
  exact left_ne_zero_of_mul ht

#print axioms move
end BUFM.Periods.Specializations
end

end


-- GUnit
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [IsLocalRing R]
    {F : Type v} [Field F] {Ω : Type w} [Field Ω] [IsAlgClosed Ω]
    [Algebra R[X] Ω] [Algebra R[X] F] [IsFractionRing R[X] F]
    [Algebra F Ω] [IsScalarTower R[X] F Ω] [Normal F Ω]
    {k : Type x} [Field k] {l : Type y} [Field l]
local notation "D" => integralClosure R[X] Ω

theorem move_unit [IsIntegrallyClosed R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    (hi : Function.Injective (algebraMap R[X] Ω))
    (ha : ∀ x : Ω, IsAlgebraic R[X] x)
    (z : D) (ρ : D →+* k)
    (hg : ∀ P, ρ (algebraMap R[X] D P) ≠ 0 ↔ reduce R P≠0)
    (hz : ρ z ≠ 0) :
    ∃ f : R[X], reduce R f≠0 ∧ ∀ c : R, IsUnit (Polynomial.eval c f) →
      ∃ w : D →+* R, w.comp (algebraMap R[X] D)=evalRingHom c ∧ IsUnit (w z) := by
  haveI : FaithfulSMul R[X] Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI := FractionRing.liftAlgebra R[X] Ω
  haveI := FractionRing.isScalarTower_liftAlgebra R[X] Ω
  haveI : IsAlgClosure (FractionRing R[X]) Ω :=
    ⟨inferInstance,⟨fun x ↦ (IsFractionRing.isAlgebraic_iff _ _ _).mp (ha x)⟩⟩
  obtain ⟨f,hf,hm⟩ := move (FractionRing R[X]) (ResidueField R) z ρ hg hz
  refine ⟨f,hf,?_⟩
  intro c hc
  have h : Function.Injective (algebraMap R[X] D) := fun x y h ↦
    hi (congrArg Subtype.val h)
  obtain ⟨g,hg⟩ := integral_extension' K h (IsFractionRing.injective R K)
    (fun _ hx ↦ IsIntegrallyClosed.isIntegral_iff.mp hx) (evalRingHom c)
  have ht := (residue_ne_zero_iff_isUnit _).mpr hc
  have hh : ((residue R).comp g) (algebraMap R[X] D f) ≠ 0 := by
    rw [RingHom.comp_apply,←RingHom.comp_apply g,hg]
    exact ht
  obtain ⟨σ,hσ⟩ := hm _ hh
  refine ⟨g.comp (conj σ).toRingHom,?_,(residue_ne_zero_iff_isUnit _).mp hσ⟩
  apply RingHom.ext
  intro a
  rw [RingHom.comp_apply,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    AlgHom.commutes,←RingHom.comp_apply,hg]

#print axioms move_unit
end BUFM.Periods.Specializations
end

end


-- GDenominator
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [IsLocalRing R]
    {A : Type v} [CommRing A] {O : Type w} [CommRing O] [IsDomain O]

theorem reciprocal [Algebra A O] {x : O} {P : A[X]}
    (h : aeval x P=0) (a : A) (ha : IsUnit (algebraMap A O (Polynomial.eval a P))) :
    ∃ u : O, IsUnit u ∧ IsIntegral A u ∧ IsIntegral A (u*x) := by
  let i := algebraMap A O
  let Q := P.comp (X+C a)
  have he : Q.coeff 0 = Polynomial.eval a P := by
    unfold Q
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
  have h₀ : Q.coeff 0 ≠ 0 := by
    intro hz
    apply ha.ne_zero
    rw [←he,hz,map_zero]
  have h₁ : Q.reverse.leadingCoeff = Polynomial.eval a P := by
    rw [reverse_leadingCoeff,trailingCoeff,natTrailingDegree_eq_zero.mpr (Or.inr h₀),he]
  have hd := sub_dvd_eval_sub x (i a) (P.map i)
  have hx : eval₂ i x P=0 := h
  rw [eval_map,eval_map,hx,eval₂_at_apply,zero_sub] at hd
  have hu := isUnit_of_dvd_unit hd ha.neg
  letI := hu.invertible
  have hv : eval₂ i (⅟(x-i a)) Q.reverse = 0 := by
    rw [eval₂_reverse_eq_zero_iff]
    unfold Q
    rw [eval₂_comp,eval₂_add,eval₂_X,eval₂_C,sub_add_cancel]
    exact hx
  let b := i (Polynomial.eval a P)
  let u := b * ⅟(x-i a)
  have hi : IsIntegral A u := by
    have ht := i.isIntegralElem_leadingCoeff_mul _ _ hv
    rw [h₁] at ht
    exact ht
  have he' : u*(x-i a)=b := by
    unfold u
    rw [mul_assoc,invOf_mul_self,mul_one]
  have hut := isUnit_of_dvd_unit (show u ∣ b from ⟨_,he'.symm⟩) ha
  refine ⟨u,hut,hi,?_⟩
  rw [mul_sub] at he'
  rw [sub_eq_iff_eq_add.mp he']
  exact isIntegral_algebraMap.add (hi.mul isIntegral_algebraMap)

theorem avoid [Infinite (ResidueField R)] {Q : (R[X])[X]}
    (h : Q.map (reduce R) ≠ 0) :
    ∃ a, reduce R (Polynomial.eval a Q) ≠ 0 := by
  by_contra! hn
  apply h
  apply eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (C_injective (R:=ResidueField R)))
  rintro _ ⟨y,rfl⟩
  obtain ⟨a,rfl⟩ := residue_surjective y
  change Polynomial.eval (C (residue R a)) (Q.map (reduce R)) = 0
  rw [←show reduce R (C a)=C (residue R a) from map_C _,eval_map,eval₂_at_apply,hn]

variable [Algebra R[X] O]

theorem one_denominator [Infinite (ResidueField R)]
    (hi : Function.Injective (algebraMap R[X] O))
    (hg : ∀ P, IsUnit (algebraMap R[X] O P) ↔ reduce R P≠0)
    {x : O} (hx : IsAlgebraic R[X] x) :
    ∃ u : O, IsUnit u ∧ IsIntegral R[X] u ∧ IsIntegral R[X] (u*x) := by
  obtain ⟨P,hP,hx⟩ := hx
  obtain ⟨b,hb,Q,hQ,h⟩ := (poly_factors R).polynomial P hP
  obtain ⟨a,ha⟩ := avoid (Q:=Q) h
  apply reciprocal (P:=Q) _ a ((hg _).mpr ha)
  change P = C (C b)*Q at hQ
  rw [hQ,map_mul,aeval_C] at hx
  exact (mul_eq_zero.mp hx).resolve_left (fun he ↦
    (C_ne_zero.mpr hb) (hi (he.trans (map_zero _).symm)))

theorem denominator [Infinite (ResidueField R)]
    (hi : Function.Injective (algebraMap R[X] O))
    (hg : ∀ P, IsUnit (algebraMap R[X] O P) ↔ reduce R P≠0)
    (ha : ∀ x : O, IsAlgebraic R[X] x) (s : Finset O) :
    ∃ u : O, IsUnit u ∧ IsIntegral R[X] u ∧ ∀ x ∈ s, IsIntegral R[X] (u*x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,isUnit_one,isIntegral_one,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨u,hu,hiu,hs⟩ := ih
    obtain ⟨v,hv,hiv,hx⟩ := one_denominator hi hg (ha x)
    refine ⟨u*v,hu.mul hv,hiu.mul hiv,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [mul_assoc]
      exact hiu.mul hx
    rw [mul_comm u v,mul_assoc]
    exact hiv.mul (hs _ hy)

#print axioms denominator
end BUFM.Periods.Specializations
end

end


-- GRestrict
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [IsLocalRing R]
    {A : Type v} [CommRing A] {O : Type w} [CommRing O] [IsDomain O]

variable {Ω : Type x} [Field Ω] [IsAlgClosed Ω] [Algebra O Ω] [IsFractionRing O Ω]
    [IsIntegrallyClosed O] [IsLocalRing O]

def into_closure [Algebra A O] [Algebra A Ω] [IsScalarTower A O Ω] :
    integralClosure A O →ₐ[A] integralClosure A Ω :=
  ((IsScalarTower.toAlgHom A O Ω).comp (integralClosure A O).val).codRestrict _
    fun z ↦ IsIntegral.algebraMap (A:=O) (B:=Ω) (show IsIntegral A z.val from z.property)

theorem integral_descent (Ω : Type x) [Field Ω] [Algebra O Ω] [IsFractionRing O Ω]
    [Algebra A O] [Algebra A Ω] [IsScalarTower A O Ω] :
    ∃ r : integralClosure A Ω →+* O,
      ∀ z : integralClosure A O, r (into_closure z) = z.val := by
  let i := (integralClosure A Ω).val.toRingHom
  let j := algebraMap O Ω
  have hi : Function.Injective j := IsFractionRing.injective _ _
  choose s hs using fun z : integralClosure A Ω ↦
    IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral O (i z) from
      IsIntegral.tower_top (show IsIntegral A z.val from z.property))
  let r : integralClosure A Ω →+* O :=
    { toFun := s
      map_zero' := hi (by rw [hs,map_zero,map_zero])
      map_one' := hi (by rw [hs,map_one,map_one])
      map_add' := fun _ _ ↦ hi (by rw [hs,map_add,map_add,hs,hs])
      map_mul' := fun _ _ ↦ hi (by rw [hs,map_mul,map_mul,hs,hs]) }
  exact ⟨r,fun z ↦ hi (hs _)⟩

variable [Algebra R[X] O] [IsIntegrallyClosed R]
local notation "D" => integralClosure R[X] O

theorem move_local (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    (Ω : Type x) [Field Ω] [Algebra O Ω] [IsFractionRing O Ω] [IsAlgClosed Ω]
    [Algebra R[X] Ω] [IsScalarTower R[X] O Ω]
    (hi : Function.Injective (algebraMap R[X] O))
    (ha : ∀ x : Ω, IsAlgebraic R[X] x)
    (hg : ∀ P, IsUnit (algebraMap R[X] O P) ↔ reduce R P≠0)
    (z : D) (hz : IsUnit z.val) :
    ∃ f : R[X], reduce R f≠0 ∧ ∀ c : R, IsUnit (Polynomial.eval c f) →
      ∃ w : D →+* R, w.comp (algebraMap R[X] D)=evalRingHom c ∧ IsUnit (w z) := by
  obtain ⟨r,hr⟩ := integral_descent (A:=R[X]) (O:=O) Ω
  have hi' : Function.Injective (algebraMap R[X] Ω) := by
    rw [IsScalarTower.algebraMap_eq R[X] O Ω]
    exact (IsFractionRing.injective O Ω).comp hi
  let ρ := (residue O).comp r
  let t := into_closure (A:=R[X]) (O:=O) (Ω:=Ω)
  have hq : ∀ z : D, ρ (t z)≠0 ↔ IsUnit z.val := fun z ↦ by
    change residue O (r (into_closure z))≠0 ↔ _
    rw [hr,residue_ne_zero_iff_isUnit]
  have hg' : ∀ P, ρ (algebraMap R[X] (integralClosure R[X] Ω) P)≠0 ↔ reduce R P≠0 :=
    fun P ↦ by rw [←t.commutes P,hq];exact hg P
  obtain ⟨f,hf,h⟩ := move_unit K hi' ha (t z) ρ hg' ((hq z).mpr hz)
  refine ⟨f,hf,?_⟩
  intro c hc
  obtain ⟨w,hw,hu⟩ := h c hc
  refine ⟨w.comp t.toRingHom,?_,hu⟩
  apply RingHom.ext
  intro P
  change w (t (algebraMap R[X] D P)) = _
  rw [t.commutes]
  exact DFunLike.congr_fun hw P

#print axioms move_local
end BUFM.Periods.Specializations
end

end


-- GPartial
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [IsLocalRing R]
    {A : Type v} [CommRing A] {O : Type w} [CommRing O] [IsDomain O]

structure Partial (t : O → R) (s : Finset O) : Prop where
  add : ∀ x ∈ s, ∀ y ∈ s, x+y∈s → t (x+y)=t x+t y
  mul : ∀ x ∈ s, ∀ y ∈ s, x*y∈s → t (x*y)=t x*t y

section Ratios
variable [Algebra A O]
local notation "D" => integralClosure A O

theorem ratio (z : D) (w : D →+* R) (hw : IsUnit (w z)) (s : Finset O)
    (hs : ∀ x ∈ s, IsIntegral A (z.val*x)) :
    ∃ t : O → R, Partial t s ∧ ∀ P, t (algebraMap A O P)=w (algebraMap A D P) := by
  choose! t ht using fun (x : O) (h : IsIntegral A (z.val*x)) ↦
    (show w z ∣ w (⟨z.val*x,h⟩:D) from hw.dvd)
  have e (x : O) (y : D) (h : y.val=z.val*x) : w z*t x = w y := by
    have hi : IsIntegral A (z.val*x) := h ▸ (show IsIntegral A y.val from y.property)
    rw [←ht x hi,show (⟨z.val*x,hi⟩:D)=y from Subtype.ext h.symm]
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · intro x hx y hy _
    apply hw.mul_left_cancel
    rw [mul_add,←ht x (hs x hx),←ht y (hs y hy),←map_add]
    exact e _ _ (mul_add _ _ _).symm
  · intro x hx y hy hxy
    apply hw.mul_left_cancel
    apply hw.mul_left_cancel
    rw [←mul_assoc (w z) (w z) (t x*t y),mul_mul_mul_comm (w z) (w z) (t x) (t y)]
    rw [←ht x (hs x hx),←ht y (hs y hy),←map_mul]
    rw [←ht _ (hs _ hxy),←map_mul]
    apply congrArg w
    apply Subtype.ext
    change z.val*(z.val*(x*y)) = (z.val*x)*(z.val*y)
    rw [←mul_assoc,mul_mul_mul_comm]
  intro P
  apply hw.mul_left_cancel
  rw [←map_mul]
  exact e _ _ rfl
end Ratios

variable [Algebra R[X] O] [IsIntegrallyClosed R] [Infinite (ResidueField R)]
    [IsIntegrallyClosed O] [IsLocalRing O]

theorem specialize (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    (Ω : Type x) [Field Ω] [Algebra O Ω] [IsFractionRing O Ω] [IsAlgClosed Ω]
    [Algebra R[X] Ω] [IsScalarTower R[X] O Ω]
    (hi : Function.Injective (algebraMap R[X] O))
    (ha : ∀ x : Ω, IsAlgebraic R[X] x)
    (hg : ∀ P, IsUnit (algebraMap R[X] O P) ↔ reduce R P≠0)
    (s : Finset O) :
    ∃ f : R[X], reduce R f≠0 ∧ ∀ c : R, IsUnit (Polynomial.eval c f) →
      ∃ t : O → R, Partial t s ∧ ∀ P : R[X], t (algebraMap R[X] O P)=Polynomial.eval c P := by
  haveI : Algebra.IsAlgebraic R[X] Ω := ⟨ha⟩
  haveI := Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom R[X] O Ω)
    (IsFractionRing.injective O Ω)
  obtain ⟨u,hu,hU,hs⟩ := denominator hi hg Algebra.IsAlgebraic.isAlgebraic s
  let z : integralClosure R[X] O := ⟨u,hU⟩
  obtain ⟨f,hf,h⟩ := move_local K Ω hi ha hg z hu
  refine ⟨f,hf,?_⟩
  intro c hc
  obtain ⟨w,hw,hz⟩ := h c hc
  obtain ⟨t,ht,he⟩ := ratio z w hz s hs
  exact ⟨t,ht,fun P ↦ (he P).trans (DFunLike.congr_fun hw P)⟩

#print axioms specialize
end BUFM.Periods.Specializations
end

end


-- GRelation
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R]
    {O : Type v} [CommRing O] [IsDomain O] [Algebra R O]

def Relation (R : Type u) [CommRing R] [Algebra R O] (y x : O) : Prop :=
  ∃ P : (R[X])[X], P≠0 ∧ eval₂ (aeval y).toRingHom x P=0

theorem relation_iff {x y : O} (hy : Transcendental R y) :
    Relation R y x ↔ IsAlgebraic (Algebra.adjoin R {y}) x := by
  refine Iff.trans ?_ (iff_of_eq (congrArg (fun S : Subalgebra R O ↦ IsAlgebraic S x)
    (Algebra.adjoin_singleton_eq_range_aeval R y).symm))
  let e := (aeval (R:=R) y).rangeRestrict.toRingHom
  have he : Function.Injective e := fun _ _ h ↦ transcendental_iff_injective.mp hy
    (congrArg Subtype.val h)
  constructor
  · rintro ⟨P,hP,h⟩
    refine ⟨P.map e,mt (Polynomial.map_eq_zero_iff he).mp hP,?_⟩
    rw [aeval_def,eval₂_map]
    exact h
  rintro ⟨Q,hQ,h⟩
  obtain ⟨P,rfl⟩ := Polynomial.map_surjective e
    (aeval (R:=R) y).rangeRestrict_surjective Q
  refine ⟨P,fun h ↦ hQ (h ▸ Polynomial.map_zero e),?_⟩
  rw [aeval_def,eval₂_map] at h
  exact h

theorem change_variable {x y : O}
    (hx : Transcendental R x)
    (h : ∀ z : O, Relation R x z) (hy : Transcendental R y) :
    ∀ z : O, Relation R y z := by
  by_cases e : x=y
  · exact e ▸ h
  have h₁ : IsAlgebraic (Algebra.adjoin R {x}) y := (relation_iff hx).mp (h y)
  have h₂ : IsAlgebraic (Algebra.adjoin R {y}) x := by
    by_contra hn
    have h₀ : AlgebraicIndepOn R id ({y}:Set O) :=
      algebraicIndependent_unique_type_iff.mpr hy
    have ha : AlgebraicIndepOn R id ({x,y}:Set O) :=
      (AlgebraicIndepOn.insert_iff (by simpa using e)).mpr
        ⟨h₀,by rw [Set.image_id];exact hn⟩
    rw [Set.pair_comm] at ha
    have hb := ((AlgebraicIndepOn.insert_iff (by simpa using Ne.symm e)).mp ha).2
    rw [Set.image_id] at hb
    exact hb h₁
  intro z
  apply (relation_iff hy).mpr
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic (s:={x}) (by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz.1]
    exact h₂) ((relation_iff hx).mp (h z))

def Generic (R : Type u) [CommRing R] [IsLocalRing R] [Algebra R O] (x : O) : Prop :=
  ∀ P : R[X], IsUnit (aeval x P) ↔ reduce R P≠0

theorem Generic.trans [ValuationRing R] [IsLocalRing R] [FaithfulSMul R O]
    {x : O} (h : Generic R x) : Transcendental R x := by
  rintro ⟨P,hP,hx⟩
  obtain ⟨a,ha,Q,hQ,hq⟩ := poly_factors R P hP
  rw [hQ,map_mul,aeval_C] at hx
  exact mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R O)).mpr ha)
    ((h Q).mpr hq).ne_zero hx

#print axioms change_variable
end BUFM.Periods.Specializations
end

end


-- GCurve
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

theorem closed_valuation (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] :
    IsIntegrallyClosed R := by
  let v := ValuationRing.valuation R (FractionRing R)
  have hv : v.Integers R :=
    ⟨IsFractionRing.injective _ _,fun x ↦ (ValuationRing.mem_integer_iff _ _ _).mpr ⟨x,rfl⟩,
      fun _ hx ↦ (ValuationRing.mem_integer_iff _ _ _).mp hx⟩
  exact hv.integrallyClosed

theorem closed_fractions (R : Type u) [CommRing R] [IsDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K] :
    IsAlgClosed (FractionRing R) :=
  IsAlgClosed.of_ringEquiv K _ (IsFractionRing.ringEquivOfRingEquiv (RingEquiv.refl R))

structure Curve (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    (O : Type v) [CommRing O] [IsDomain O] [Algebra R O] : Prop where
  faithful : FaithfulSMul R O
  base : IsAlgClosed (FractionRing R)
  rich : IsAlgClosed (ResidueField R)
  closed : IsAlgClosed (FractionRing O)
  start : ∃ x : O, Generic R x ∧ ∀ z : O, Relation R x z

theorem Curve.relation (C₀ : Curve R O) {y : O} (hy : Transcendental R y) :
    ∀ z : O, Relation R y z := by
  haveI := C₀.faithful
  obtain ⟨x,hx,h⟩ := C₀.start
  exact change_variable hx.trans h hy

theorem Curve.specialization (C₀ : Curve R O) {y : O} (hy : Generic R y)
    (s : Finset O) :
    ∃ f : R[X], reduce R f≠0 ∧ ∀ c : R, IsUnit (Polynomial.eval c f) →
      ∃ t : O → R, Partial t s ∧ (∀ a, t (algebraMap R O a)=a) ∧ t y=c := by
  haveI := C₀.faithful
  haveI := C₀.base
  haveI := C₀.rich
  haveI := C₀.closed
  haveI := closed_valuation R
  haveI := closed_valuation O
  letI : Algebra R[X] O := (aeval y).toRingHom.toAlgebra
  have hi : Function.Injective (algebraMap R[X] O) := transcendental_iff_injective.mp hy.trans
  haveI : FaithfulSMul R[X] (FractionRing O) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ((IsFractionRing.injective O _).comp hi)
  haveI : Algebra.IsAlgebraic R[X] (FractionRing O) :=
    (IsFractionRing.isAlgebraic_iff' _ O _).mp ⟨C₀.relation hy.trans⟩
  obtain ⟨f,hf,h⟩ := specialize (FractionRing R) (FractionRing O) hi
    Algebra.IsAlgebraic.isAlgebraic hy s
  refine ⟨f,hf,?_⟩
  intro c hc
  obtain ⟨t,ht,hτ⟩ := h c hc
  change ∀ P : R[X], t (aeval y P)=_ at hτ
  refine ⟨t,ht,fun a ↦ ?_,?_⟩
  · simpa only [aeval_C,eval_C] using hτ (C a)
  · simpa only [aeval_X,eval_X] using hτ X

#print axioms Curve.specialization
end BUFM.Periods.Specializations
end

end


-- GSamples
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

open Filter

abbrev Sample (R : Type u) (O : Type v) := ℕ × (O → R)

def samples (R : Type u) [CommRing R] [IsDomain R]
    (O : Type v) [CommRing O] [IsDomain O] [Algebra R O] : Filter (Sample R O) where
  sets := {S | ∃ (s : Finset O) (n : ℕ), ∀ (w : Sample R O), n ≤ w.1 →
    (∀ a : R, w.2 (algebraMap R O a)=a) → Partial w.2 s → w∈S}
  univ_sets := ⟨∅,0,fun _ _ _ _ ↦ Set.mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨s,n,h⟩ hst
    exact ⟨s,n,fun w hn ha hp ↦ hst (h w hn ha hp)⟩
  inter_sets := by
    rintro S T ⟨s,n,h⟩ ⟨t,m,k⟩
    refine ⟨s∪t,max n m,?_⟩
    intro w hn ha hp
    have mono : ∀ r : Finset O, r⊆s∪t → Partial w.2 r := fun r h ↦
      ⟨fun x hx y hy hz ↦ hp.add x (h hx) y (h hy) (h hz),
       fun x hx y hy hz ↦ hp.mul x (h hx) y (h hy) (h hz)⟩
    exact ⟨h w (le_of_max_le_left hn) ha (mono _ Finset.subset_union_left),
      k w (le_of_max_le_right hn) ha (mono _ Finset.subset_union_right)⟩

theorem level (n : ℕ) : ∀ᶠ w in samples R O, n ≤ w.1 := ⟨∅,n,fun _ h _ _ ↦ h⟩

theorem constant (a : R) : ∀ᶠ w in samples R O, w.2 (algebraMap R O a)=a :=
  ⟨∅,0,fun _ _ h _ ↦ h a⟩

theorem adding (x y : O) : ∀ᶠ w in samples R O, w.2 (x+y)=w.2 x + w.2 y :=
  ⟨{x,y,x+y},0,fun _ _ _ h ↦ h.add x (by simp) y (by simp) (by simp)⟩

theorem multiplying (x y : O) : ∀ᶠ w in samples R O, w.2 (x*y)=w.2 x * w.2 y :=
  ⟨{x,y,x*y},0,fun _ _ _ h ↦ h.mul x (by simp) y (by simp) (by simp)⟩

theorem subtracting (x y : O) : ∀ᶠ w in samples R O, w.2 (x-y)=w.2 x - w.2 y :=
  (adding (R:=R) (x-y) y).mono fun _ h ↦ eq_sub_iff_add_eq.mpr
    (by rw [←h,sub_add_cancel])

theorem powering (x : O) (n : ℕ) : ∀ᶠ w in samples R O, w.2 (x^n)=w.2 x ^ n := by
  induction n with
  | zero => simpa only [pow_zero,map_one] using constant (O:=O) (1:R)
  | succ n ih =>
    exact ((multiplying (x^n) x).and ih).mono fun _ ⟨h,k⟩ ↦ by rw [pow_succ,h,k,pow_succ]

theorem unit_pair [Infinite (ResidueField R)] {P : R[X]} (hP : reduce R P≠0) (a : R) :
    ∃ c : R, IsUnit (Polynomial.eval (c+a) P) ∧ IsUnit (Polynomial.eval c P) := by
  let Q := reduce R P
  have hq : Q.comp (X+C (residue R a))*Q ≠ 0 :=
    mul_ne_zero (mt comp_X_add_C_eq_zero_iff.mp hP) hP
  by_contra! he
  apply hq
  apply Polynomial.zero_of_eval_zero
  intro x
  obtain ⟨c,rfl⟩ := residue_surjective x
  rw [eval_mul,eval_comp,eval_add,eval_X,eval_C,←map_add]
  change Polynomial.eval (residue R (c+a)) (P.map (residue R)) *
    Polynomial.eval (residue R c) (P.map (residue R))=0
  rw [eval_map,eval_map,eval₂_at_apply,eval₂_at_apply]
  by_cases h : IsUnit (Polynomial.eval (c+a) P)
  · rw [not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit _).mp (he c h)),mul_zero]
  rw [not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit _).mp h),zero_mul]

theorem Curve.difference (H : Curve R O) {y : O} (hy : Generic R y)
    {P : Sample R O → Prop} (h : ∀ᶠ w in samples R O, P w) (a : R) :
    ∃ w w' : Sample R O, P w ∧ P w' ∧ w.2 y - w'.2 y = a := by
  haveI := H.rich
  obtain ⟨s,n,h⟩ := h
  obtain ⟨f,hf,hs⟩ := H.specialization hy s
  obtain ⟨c,h₁,h₂⟩ := unit_pair hf a
  obtain ⟨t,ht,h₃,h₄⟩ := hs _ h₁
  obtain ⟨u,hu,h₅,h₆⟩ := hs _ h₂
  exact ⟨⟨n,t⟩,⟨n,u⟩,h _ le_rfl h₃ ht,h _ le_rfl h₅ hu,by
    change t y-u y=a
    rw [h₄,h₆,add_sub_cancel_left]⟩

theorem Curve.exists_sample (H : Curve R O)
    {P : Sample R O → Prop} (h : ∀ᶠ w in samples R O, P w) : ∃ w, P w := by
  obtain ⟨y,hy,_⟩ := H.start
  obtain ⟨w,_,hw,_,_⟩ := H.difference hy h 0
  exact ⟨w,hw⟩

#print axioms Curve.difference
end BUFM.Periods.Specializations
end

end


-- GScalars
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

theorem closed_scalar {K : Type w} [Field K] [IsAlgClosed K]
    {L : Type x} [Field L] [Algebra K L] {x : L} (hx : IsAlgebraic K x) :
    ∃ a : K, algebraMap K L a = x := by
  have hm : (minpoly K x).leadingCoeff = 1 := minpoly.monic hx.isIntegral
  have hd : (minpoly K x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx.isIntegral)
  have h := minpoly.aeval K x
  rw [eq_X_add_C_of_degree_eq_one hd,hm,C_1,one_mul,aeval_add,aeval_X,aeval_C,
    add_eq_zero_iff_eq_neg] at h
  exact ⟨-(minpoly K x).coeff 0,by rw [map_neg];exact h.symm⟩

theorem scalar_root [IsAlgClosed (FractionRing R)] (a : R) {n : ℕ} (hn : 0<n) :
    ∃ b : R, b^n=a := by
  haveI := closed_valuation R
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R (FractionRing R) a) hn
  have hi : IsIntegral R b := IsIntegral.of_pow hn (by rw [hb];exact isIntegral_algebraMap)
  obtain ⟨c,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨c,(IsFractionRing.injective R (FractionRing R)) (by rw [map_pow,hb])⟩

theorem Curve.localHom (H : Curve R O) : IsLocalHom (algebraMap R O) := by
  obtain ⟨x,hx,_⟩ := H.start
  constructor
  intro a ha
  have h := hx (C a)
  rw [aeval_C] at h
  apply (residue_ne_zero_iff_isUnit _).mp
  intro e
  exact (h.mp ha) (by change Polynomial.map (residue R) (C a)=0;rw [map_C,e,C_0])

theorem Curve.dvd_iff (H : Curve R O) {a b : R} :
    algebraMap R O a ∣ algebraMap R O b ↔ a ∣ b := by
  haveI := H.localHom
  have hi := (faithfulSMul_iff_algebraMap_injective _ _).mp H.faithful
  refine ⟨fun h ↦ ?_,map_dvd _⟩
  by_cases hb : b=0
  · exact hb ▸ dvd_zero _
  rcases compare a b with e|⟨c,rfl⟩
  · exact e
  obtain ⟨d,hd⟩ := h
  rw [map_mul,mul_assoc] at hd
  have hu : IsUnit (algebraMap R O c) := isUnit_of_dvd_unit
    (show algebraMap R O c ∣ 1 from ⟨d,mul_left_cancel₀
      ((map_ne_zero_iff _ hi).mpr hb) ((mul_one _).trans hd)⟩) isUnit_one
  exact (associated_mul_unit_left b c ((isUnit_map_iff _ _).mp hu)).dvd

theorem Curve.scalar (H : Curve R O) {x : O} (hx : IsAlgebraic R x) :
    ∃ a : R, algebraMap R O a=x := by
  haveI := H.faithful
  haveI := H.base
  have hi := FaithfulSMul.algebraMap_injective R O
  let K := FractionRing R
  let L := FractionRing O
  haveI : FaithfulSMul R L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ((IsFractionRing.injective O L).comp hi)
  letI := FractionRing.liftAlgebra R L
  haveI := FractionRing.isScalarTower_liftAlgebra R L
  have hx' : IsAlgebraic K (algebraMap O L x) :=
    (IsFractionRing.isAlgebraic_iff R K L).mp hx.algebraMap
  obtain ⟨a,ha⟩ := closed_scalar hx'
  obtain ⟨b,c,hc,rfl⟩ := IsFractionRing.div_surjective (A:=R) a
  rw [map_div₀,←IsScalarTower.algebraMap_apply R K L,←IsScalarTower.algebraMap_apply R K L,
    div_eq_iff ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R L)).mpr
      (nonZeroDivisors.ne_zero hc)),mul_comm,IsScalarTower.algebraMap_apply R O L,
    IsScalarTower.algebraMap_apply R O L,←map_mul] at ha
  have h := IsFractionRing.injective O L ha
  obtain ⟨d,rfl⟩ := H.dvd_iff.mp (show algebraMap R O c ∣ algebraMap R O b from ⟨x,h⟩)
  rw [map_mul] at h
  exact ⟨d,mul_left_cancel₀ ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero hc)) h⟩

#print axioms Curve.scalar
end BUFM.Periods.Specializations
end

end
