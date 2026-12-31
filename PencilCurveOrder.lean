import PencilCurveFields
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.NumberTheory.NumberField.Basic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}

theorem invert_pi [IsDomain R] [IsDiscreteValuationRing R] (k : Type v) [Field k]
    [Algebra R k] [IsFractionRing R k] {π : R} (hπ : Irreducible π) :
    IsLocalization.Away π k := by
  refine IsLocalization.Away.mk _ (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective R k)).mpr hπ.ne_zero)) ?_
    (fun a b h => ⟨0,by rw [IsFractionRing.injective R k h]⟩)
  intro s
  obtain ⟨x,y,hy,hs⟩ := IsFractionRing.div_surjective (A:=R) s
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hy) hπ
  refine ⟨n,x*↑u⁻¹,?_⟩
  have e := (div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective R k)).mpr
    (nonZeroDivisors.ne_zero hy))).mp hs
  rw [map_mul,e,map_mul,map_pow,mul_assoc,mul_comm (algebraMap R k (u:R)),mul_assoc,
    ←map_mul,Units.mul_inv,map_one,mul_one]


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
attribute [local instance] RingHom.ker_isPrime
variable [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [Algebra S R]
  (ν₀ : S →+* k) [IsLocalization.AtPrime R (RingHom.ker ν₀)]

def redLoc (R : Type u) [CommRing R] [Algebra S R] (ν₀ : S →+* k)
    [IsLocalization.AtPrime R (RingHom.ker ν₀)] : R →+* k :=
  IsLocalization.lift (M:=(RingHom.ker ν₀).primeCompl) (g:=ν₀)
    (fun y => isUnit_iff_ne_zero.mpr (fun e => y.2 (RingHom.mem_ker.mpr e)))

@[simp] theorem redLoc_map (a : S) : redLoc R ν₀ (algebraMap S R a) = ν₀ a :=
  IsLocalization.lift_eq _ _

theorem redLoc_surj (h : Surjective ν₀) : Surjective (redLoc R ν₀) := by
  intro a
  obtain ⟨b,rfl⟩ := h a
  exact ⟨_,redLoc_map ν₀ b⟩

theorem redLoc_ker (h : Surjective ν₀) {π : R} (hπ : Irreducible π) (a : R) :
    redLoc R ν₀ a = 0 ↔ π ∣ a := by
  rw [←RingHom.mem_ker,
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (redLoc R ν₀) (redLoc_surj ν₀ h)),
    hπ.maximalIdeal_eq,Ideal.mem_span_singleton]

variable (τ₀ : S →+* S) (σ : k →+* k) (he : ∀ z, ν₀ (τ₀ z) = σ (ν₀ z))

def shiftLoc : R →+* R :=
  IsLocalization.lift (M:=(RingHom.ker ν₀).primeCompl)
    (g:=(algebraMap S R).comp τ₀)
    (fun y => (IsLocalization.AtPrime.isUnit_to_map_iff R (RingHom.ker ν₀) _).mpr
      (show τ₀ y ∉ RingHom.ker ν₀ from fun e => y.2 (RingHom.mem_ker.mpr
        ((map_eq_zero_iff _ σ.injective).mp ((he y).symm.trans (RingHom.mem_ker.mp e))))))

@[simp] theorem shiftLoc_map (a : S) :
    shiftLoc ν₀ τ₀ σ he (algebraMap S R a) = algebraMap S R (τ₀ a) := IsLocalization.lift_eq _ _

theorem shiftLoc_red (a : R) :
    redLoc R ν₀ (shiftLoc ν₀ τ₀ σ he a) = σ (redLoc R ν₀ a) := by
  have h : (redLoc R ν₀).comp (shiftLoc ν₀ τ₀ σ he) = σ.comp (redLoc R ν₀) := by
    apply IsLocalization.ringHom_ext (RingHom.ker ν₀).primeCompl
    ext x
    simp [he]
  exact DFunLike.congr_fun h a


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
attribute [local instance] RingHom.ker_isPrime
variable [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [Algebra S R]
  (ν₀ : S →+* k) [IsLocalization.AtPrime R (RingHom.ker ν₀)]
variable [NeZero m] [NeZero (m:k)] {D : Type u} [Field D] [NeZero (m:D)] [Algebra S D]
    [Algebra R D] [IsScalarTower S R D] [IsFractionRing R D]
    {K : Type w} [Field K] [IsAlgClosed K] [NeZero (m:K)] [Algebra D K]
    [Algebra.IsAlgebraic D K]
    (τ₀ : S →+* S) (σ : k →+* k) (he : ∀ z, ν₀ (τ₀ z) = σ (ν₀ z))
    (τ' : K →+* K) (hτ : ∀ z, τ' (algebraMap D K (algebraMap S D z)) =
      algebraMap D K (algebraMap S D (τ₀ z)))

include hτ in
theorem loc_tau (u : R) :
    τ' (algebraMap D K (algebraMap R D u)) =
      algebraMap D K (algebraMap R D (shiftLoc ν₀ τ₀ σ he u)) := by
  let ι := (algebraMap D K).comp (algebraMap R D)
  have e : τ'.comp ι = ι.comp (shiftLoc ν₀ τ₀ σ he) := by
    apply IsLocalization.ringHom_ext (RingHom.ker ν₀).primeCompl
    ext a
    simpa only [ι,RingHom.comp_apply,shiftLoc_map,←IsScalarTower.algebraMap_apply] using hτ a
  exact DFunLike.congr_fun e u


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
attribute [local instance] RingHom.ker_isPrime
variable [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [Algebra S R]
  (ν₀ : S →+* k) [IsLocalization.AtPrime R (RingHom.ker ν₀)]
variable [NeZero m] [NeZero (m:k)] {D : Type u} [Field D] [NeZero (m:D)] [Algebra S D]
    [Algebra R D] [IsScalarTower S R D] [IsFractionRing R D]
    {K : Type w} [Field K] [IsAlgClosed K] [NeZero (m:K)] [Algebra D K]
    [Algebra.IsAlgebraic D K]
    (τ₀ : S →+* S) (σ : k →+* k) (he : ∀ z, ν₀ (τ₀ z) = σ (ν₀ z))
    (τ' : K →+* K) (hτ : ∀ z, τ' (algebraMap D K (algebraMap S D z)) =
      algebraMap D K (algebraMap S D (τ₀ z)))
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {r s : ℕ} [NeZero s] [NeZero (s:k)]
    [IsDedekindDomain (RingAt k m)] [IsIntegrallyClosed (RingAt k s)]
    [IsDedekindDomain (RingAt (Fld k s) s)] (hd : r*m=s)
    (j : F →+* k) (hc : Fintype.card Fˣ=s)
    (hσ : ∀ z, σ z ^ (s+1) = z)
    (χ₀ : Fˣ → S) (hχ₀ : ∀ y, χ₀ y ^ m = 1) (hχ : ∀ y, ν₀ (χ₀ y) = (j y)^r)
    (χ' : Fˣ → K) (hχ' : ∀ u, χ' u ^ m = 1)
    (hχ₁ : ∀ u, algebraMap D K (algebraMap S D (χ₀ u)) = χ' u)

include R ν₀ τ₀ he hτ χ₀ hχ₀ hχ hχ₁ hd hc hσ in
theorem beta_local (hν : Surjective ν₀) (hn : (n:k) ≠ 0)
    {ζ : S} (hζ : ζ^m = -1) (ht : τ₀ ζ = ζ) {f : RingAt D m}
    (hf : f ≠ 0) (hw : Window (algebraMap S D ζ) n f) :
    ∃ t : RingAt K m, t^n = jacobiWord χ' hχ' n (s+1)
      (coeffMap (algebraMap D K) m f) (coeffMap τ' m (coeffMap (algebraMap D K) m f)) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  letI := invert_pi D hπ
  letI := ((algebraMap D K).comp (algebraMap R D)).toAlgebra
  haveI : IsScalarTower R D K := IsScalarTower.of_algebraMap_eq' rfl
  haveI : NoZeroSMulDivisors R K := NoZeroSMulDivisors.iff_algebraMap_injective.mpr
    (show Injective ((algebraMap D K).comp (algebraMap R D)) from
      (algebraMap D K).injective.comp (IsFractionRing.injective R D))
  haveI : Algebra.IsAlgebraic R K := ⟨fun x => (IsFractionRing.isAlgebraic_iff R D K).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)⟩
  let χ := fun y => algebraMap S R (χ₀ y)
  have hx (i) : χ i ^m = 1 := by rw [show χ i = _ from rfl, ←map_pow,hχ₀,map_one]
  have hz : (algebraMap S R ζ)^m = -1 := by rw [←map_pow,hζ,map_neg,map_one]
  have hτ' : ∀ c : R, τ' (algebraMap R K c) =
      algebraMap R K (shiftLoc ν₀ τ₀ σ he c) := loc_tau ν₀ τ₀ σ he τ' hτ
  have hh (i) : algebraMap R K (χ i) = χ' i := by
    change algebraMap D K (algebraMap R D (algebraMap S R (χ₀ i))) = χ' i
    rw [←IsScalarTower.algebraMap_apply S R D,hχ₁]
  exact beta_over χ hx hd j hc (redLoc R ν₀) (redLoc_surj ν₀ hν)
    (fun u => (redLoc_map ν₀ _).trans (hχ u)) (shiftLoc ν₀ τ₀ σ he) σ hσ
    (shiftLoc_red ν₀ τ₀ σ he) (redLoc_ker ν₀ hν hπ) hπ.ne_zero hz hn
    (algebraMap D K) (fun _ => rfl) τ' hτ' χ' hχ' hh
    (by rw [shiftLoc_map,ht]) hf (by rw [←IsScalarTower.algebraMap_apply];exact hw)


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type u} [CommRing S]
    {m n : ℕ}
attribute [local instance] RingHom.ker_isPrime
variable [IsDomain S] [IsDedekindDomain S] (ν₀ : S →+* k)
variable [NeZero m] [NeZero (m:k)] {D : Type u} [Field D] [NeZero (m:D)] [Algebra S D]
    [IsFractionRing S D]
    {K : Type w} [Field K] [IsAlgClosed K] [NeZero (m:K)] [Algebra D K]
    [Algebra.IsAlgebraic D K]
    (τ₀ : S →+* S) (σ : k →+* k) (he : ∀ z, ν₀ (τ₀ z) = σ (ν₀ z))
    (τ' : K →+* K) (hτ : ∀ z, τ' (algebraMap D K (algebraMap S D z)) =
      algebraMap D K (algebraMap S D (τ₀ z)))
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {r s : ℕ} [NeZero s] [NeZero (s:k)]
    [IsDedekindDomain (RingAt k m)] [IsIntegrallyClosed (RingAt k s)]
    [IsDedekindDomain (RingAt (Fld k s) s)] (hd : r*m=s)
    (j : F →+* k) (hc : Fintype.card Fˣ=s)
    (hσ : ∀ z, σ z ^ (s+1) = z)
    (χ₀ : Fˣ → S) (hχ₀ : ∀ y, χ₀ y ^ m = 1) (hχ : ∀ y, ν₀ (χ₀ y) = (j y)^r)
    (χ' : Fˣ → K) (hχ' : ∀ u, χ' u ^ m = 1)
    (hχ₁ : ∀ u, algebraMap D K (algebraMap S D (χ₀ u)) = χ' u)

include ν₀ τ₀ he hτ χ₀ hχ₀ hχ hχ₁ hd hc hσ in
theorem beta_order (hν : Surjective ν₀) (hP : RingHom.ker ν₀ ≠ ⊥)
    (hn : (n:k) ≠ 0) {ζ : S} (hζ : ζ^m = -1) (ht : τ₀ ζ = ζ) {f : RingAt D m}
    (hf : f ≠ 0) (hw : Window (algebraMap S D ζ) n f) :
    ∃ t : RingAt K m, t^n = jacobiWord χ' hχ' n (s+1)
      (coeffMap (algebraMap D K) m f) (coeffMap τ' m (coeffMap (algebraMap D K) m f)) := by
  let P := RingHom.ker ν₀
  let R := Localization.AtPrime P
  haveI := IsDedekindDomain.isDedekindDomainDvr S
  haveI : IsDiscreteValuationRing R :=
    IsDedekindDomainDvr.is_dvr_at_nonzero_prime P hP inferInstance
  have hh (x : P.primeCompl) : IsUnit (algebraMap S D x) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective S D)).mpr
      (nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors x.2)))
  letI := (IsLocalization.lift (S:=R) hh).toAlgebra
  haveI : IsScalarTower S R D := IsScalarTower.of_algebraMap_eq
    (fun z => (IsLocalization.lift_eq (S:=R) hh z).symm)
  haveI : IsFractionRing R D := IsFractionRing.isFractionRing_of_isLocalization
    P.primeCompl R D P.primeCompl_le_nonZeroDivisors
  exact beta_local (R:=R) ν₀ τ₀ σ he τ' hτ hd j hc hσ χ₀ hχ₀ hχ χ' hχ' hχ₁
    hν hn hζ ht hf hw


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.beta_order
