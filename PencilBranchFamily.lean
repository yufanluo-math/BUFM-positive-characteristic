import PencilBranchField
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

open scoped Polynomial
variable {n : ℕ} [NeZero n] {K : Type u} [Field K]

def parameter (n : ℕ) : E := 1 - embed X ^ n

theorem parameter_nonscalar (a : ℂ) : parameter n ≠ scalar a := by
  intro e
  have h : (1 : ℂ⟦X⟧) - X ^ n = C ℂ a := by
    apply faithful
    rw [map_sub,map_one,map_pow]
    exact e
  have he := congrArg (constantCoeff ℂ) h
  rw [map_sub,map_one,map_pow,constantCoeff_X,zero_pow (NeZero.ne n),sub_zero,constantCoeff_C] at he
  rw [←he,map_one,sub_eq_self] at h
  exact pow_ne_zero _ X_ne_zero h

theorem parameter_transcendental (n : ℕ) [NeZero n] :
    letI := scalar.toAlgebra
    Transcendental ℂ (parameter n) := by
  letI := scalar.toAlgebra
  intro e
  have hi := isAlgebraic_iff_isIntegral.mp e
  obtain ⟨a,ha⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k:=ℂ) (K:=integralClosure ℂ E) |>.2 (⟨parameter n,hi⟩ : integralClosure ℂ E)
  exact parameter_nonscalar a (congrArg Subtype.val ha.symm)

theorem parameter_injective (β : K →+* ℂ) (q : K[X] →+* E)
    (hc : ∀ a, q (Polynomial.C a) = scalar (β a))
    (hx : q Polynomial.X = parameter n) : Injective q := by
  letI := scalar.toAlgebra
  have h : q = ((Polynomial.aeval (parameter n) : ℂ[X] →ₐ[ℂ] E).toRingHom).comp
      (Polynomial.mapRingHom β) := by
    apply Polynomial.ringHom_ext
    · intro a
      change q _ = Polynomial.aeval (parameter n) (Polynomial.map β (Polynomial.C a))
      rw [hc,Polynomial.map_C,Polynomial.aeval_C]
      rfl
    change q _ = Polynomial.aeval (parameter n) (Polynomial.map β Polynomial.X)
    rw [hx,Polynomial.map_X,Polynomial.aeval_X]
  rw [h]
  exact (transcendental_iff_injective.mp (parameter_transcendental n)).comp
    (Polynomial.map_injective _ β.injective)

theorem base_injective [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    (d : K[X]) [IsLocalization.Away d R]
    (β : K →+* ℂ) (ρ : R →+* E)
    (hc : ∀ a, ρ (algebraMap K R a) = scalar (β a))
    (hx : ρ (algebraMap K[X] R Polynomial.X) = parameter n) : Injective ρ := by
  have hi : Injective (ρ.comp (algebraMap K[X] R)) :=
    parameter_injective β _ (fun a => by
      change ρ (algebraMap K[X] R (algebraMap K K[X] a)) = _
      rw [←IsScalarTower.algebraMap_apply,hc]) hx
  refine (injective_iff_map_eq_zero ρ).mpr fun r hr => ?_
  obtain ⟨s,hs⟩ := IsLocalization.surj (Submonoid.powers d) r
  have h := (injective_iff_map_eq_zero _).mp hi s.1 (by
    rw [RingHom.comp_apply,←hs,map_mul,hr,zero_mul])
  apply (IsLocalization.map_units R s.2).mul_right_cancel
  rw [hs,h,map_zero,zero_mul]


end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

open scoped Polynomial
variable {n : ℕ} [NeZero n] {K : Type u} [Field K]

variable {A : Type u} [CommRing A] [Algebra R A] [Module.Finite R A]
    [Algebra R Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic R Ω] [FaithfulSMul R Ω]
    {S : Type w} [Finite S]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra K A] [IsScalarTower K R A]

abbrev coord (K R A : Type u) [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] :=
  algebraMap R A (algebraMap K[X] R Polynomial.X)

structure Family (K R A : Type u) [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] [Algebra K A]
    (β : K →+* ℂ) (σ : Equiv.Perm S) (n : ℕ) where
  val : S → A →+* E
  inj : Injective val
  base : ∀ x a, val x (algebraMap K A a) = scalar (β a)
  point : ∀ x, val x (coord K R A) = parameter n
  loop : ∀ x a, val (σ x) a = spin (root n) (val x a)

omit [Module.Finite R A] in
theorem over_eq {F : Type v} [CommRing F] (d : K[X]) [IsLocalization.Away d R] {b c : A →+* F}
    (hb : ∀ a, b (algebraMap K A a) = c (algebraMap K A a))
    (hc : b (coord K R A) = c (coord K R A)) :
    ∀ r, b (algebraMap R A r) = c (algebraMap R A r) := by
  have e : b.comp (algebraMap R A) = c.comp (algebraMap R A) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply Polynomial.ringHom_ext
    · intro a
      have h : algebraMap K[X] R (Polynomial.C a) = algebraMap K R a :=
        (IsScalarTower.algebraMap_apply K K[X] R a).symm
      simp only [RingHom.comp_apply,h,←IsScalarTower.algebraMap_apply K R A]
      exact hb _
    exact hc
  exact fun r => DFunLike.congr_fun e r

variable {β : K →+* ℂ} {σ : Equiv.Perm S}
    (e : S ≃ (A →ₐ[R] Ω)) (d : K[X]) [IsLocalization.Away d R]
    (b : Family K R A β σ n)

include e d in
theorem Family.exhaust (g : A →+* E)
    (hc : ∀ a, g (algebraMap K A a) = scalar (β a))
    (hx : g (coord K R A) = parameter n) :
    ∃! y, b.val y = g := by
  let ρ := g.comp (algebraMap R A)
  have hi : Injective ρ := base_injective d β ρ
    (fun a => by rw [RingHom.comp_apply,←IsScalarTower.algebraMap_apply,hc]) hx
  exact exhaustive e ρ hi b.val b.inj (fun y =>
    over_eq (R:=R) d (fun a => (b.base y a).trans (hc a).symm)
      ((b.point y).trans hx.symm)) g (fun _ => rfl)

include e d in
theorem Family.twist (τ : ℂ →+* ℂ) (hτ : ∀ a, τ (β a) = β a) :
    ∃ γ : Equiv.Perm S, ∀ x a, b.val (γ x) a = conjugate τ (b.val x a) := by
  have hh (x : S) : ∃! y, b.val y = (conjugate τ).comp (b.val x) := by
    apply Family.exhaust e d b
    · intro a
      rw [RingHom.comp_apply,b.base,conjugate_scalar,hτ]
    rw [RingHom.comp_apply,b.point,parameter,map_sub,map_one,map_pow,conjugate_X]
  choose γ hγ using fun x => (hh x).exists
  have hi : Injective γ := by
    intro x y h
    apply b.inj
    ext a
    apply (conjugate τ).injective
    exact DFunLike.congr_fun ((hγ x).symm.trans ((congrArg b.val h).trans (hγ y))) a
  exact ⟨Equiv.ofBijective γ ⟨hi,Finite.surjective_of_injective hi⟩,
    fun x a => DFunLike.congr_fun (hγ x) a⟩


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.Family.twist
