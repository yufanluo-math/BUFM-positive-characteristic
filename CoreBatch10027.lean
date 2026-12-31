import CoreBatch00524
import CoreBatch10021
import Mathlib.FieldTheory.Galois.Profinite
import CoreBatch00515
import Mathlib.FieldTheory.Galois.Infinite
import CoreBatch00544


-- Positive.ContinuousActionOnAllIntegralElementsAtInfinity
section




/-! # Continuous actions on the integral closure -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open scoped BigOperators
variable {G : Type u} [Group G]
variable [Algebra K E] [Algebra R K] [Algebra R E] [IsScalarTower R K E]
  [Algebra.IsAlgebraic K E]

def onIntegral (R : Type u) [CommRing R] [Algebra R K] [Algebra R E] [IsScalarTower R K E]
    (g : E ≃ₐ[K] E) : integralClosure R E →+* integralClosure R E :=
  (g.restrictScalars R).mapIntegralClosure.toRingEquiv.toRingHom

theorem onIntegral_lc (K : Type u) [Field K] [Algebra K E] [Algebra R K] [IsScalarTower R K E]
    [Algebra.IsAlgebraic K E] (x : integralClosure R E) :
    IsLocallyConstant (fun g : E ≃ₐ[K] E ↦ onIntegral R g x) := by
  let f : integralClosure R E → E := Subtype.val
  intro s
  have hf : Function.Injective f := Subtype.val_injective
  have he : (fun g : E ≃ₐ[K] E ↦ onIntegral R g x) ⁻¹' s =
      (fun g : E ≃ₐ[K] E ↦ g x.val) ⁻¹' (f '' s) := by
    rw [show (fun g : E ≃ₐ[K] E ↦ g x.val) =
      f ∘ (fun g : E ≃ₐ[K] E ↦ onIntegral R g x) from rfl,Set.preimage_comp,
        Set.preimage_image_eq _ hf]
  rw [he]
  exact BUFM.PositiveBG.LinePaths.GeometricLine.Orbits.point_lc x.val _

def integralAction (H : Subgroup (E ≃ₐ[K] E)) : OnRing H (integralClosure R E) where
  a g := onIntegral R g.val
  unit := rfl
  mul _ _ := rfl
  lc x := (onIntegral_lc K x).comp_continuous continuous_subtype_val

end BUFM.PoleInertia

end
end


-- Positive.ConjugacyAboveTheChosenPrimeFromPreservationOfZeros
section





/-! # A conjugation fixing a specified prime from preservation of zeros -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open scoped BigOperators
variable {G : Type u} [Group G]
variable [Algebra K E] [Algebra R K] [Algebra R E] [IsScalarTower R K E] [IsGalois K E]

theorem invariant_value (α : E) (x : integralClosure R E)
    (hx : ∀ g : (IntermediateField.adjoin K ({α} : Set E)).fixingSubgroup,
      onIntegral R g.val x = x) : ∃ p : K[X], aeval α p = x.val := by
  let M := IntermediateField.adjoin K ({α} : Set E)
  have hM : x.val ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M,IntermediateField.mem_fixedField_iff]
    exact fun g hg ↦ congrArg Subtype.val (hx ⟨g,hg⟩)
  change x.val ∈ (IntermediateField.adjoin K ({α} : Set E)).toSubalgebra at hM
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_integral
    (Algebra.IsIntegral.isIntegral (R:=K) α),Algebra.adjoin_singleton_eq_range_aeval] at hM
  exact hM

/-- For a Galois extension the one-function test finds a conjugation
above the chosen prime, with no prescribed automorphism in the hypothesis. -/
theorem PreservesZeros.at_prime
    {P : Ideal (integralClosure R E)} (hP : P.IsMaximal)
    {α β : E} (h : PreservesZeros K P α β) :
    ∃ a : E ≃ₐ[K] E, (∀ x, onIntegral R a x ∈ P ↔ x ∈ P) ∧ a α = β := by
  letI := hP
  obtain ⟨τ,hτ⟩ := h.conjugate
  let Q := Ideal.comap (onIntegral R τ) P
  let M := IntermediateField.adjoin K ({α} : Set E)
  let H := M.fixingSubgroup
  let A : OnRing H (integralClosure R E) := integralAction H
  letI : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R:=K) α)
  letI : CompactSpace H := isCompact_iff_compactSpace.mp M.fixingSubgroup_isClosed.isCompact
  have hf : ∀ x, (∀ g, A.a g x = x) → x ∈ P → x ∈ Q := by
    intro x hx hpx
    obtain ⟨p,hp⟩ := invariant_value (K:=K) α x hx
    apply h p x (onIntegral R τ x) hp _ hpx
    rw [← hτ,aeval_algHom_apply,hp]
    rfl
  obtain ⟨g,hg⟩ := A.conjugate P Q hP hf
  refine ⟨τ * g.val,hg,?_⟩
  exact (congrArg τ ((M.mem_fixingSubgroup_iff g.val).mp g.prop α
    (IntermediateField.mem_adjoin_simple_self K α))).trans hτ

end BUFM.PoleInertia

end
end


-- Positive.AConjugationAtThePoleForASingleTestFunction
section


/-! # A conjugation at infinity from a single value -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open scoped BigOperators
variable {G : Type u} [Group G]
theorem over_parameter_maximal
    (P : Ideal (integralClosure k[X] (ClosedAt k))) [P.IsPrime]
    (h : algebraMap k[X] (integralClosure k[X] (ClosedAt k)) X ∈ P) : P.IsMaximal := by
  apply Ideal.IntegralClosure.isMaximal_of_isMaximal_comap
  apply Ideal.IsPrime.isMaximal (Ideal.comap_isPrime _ P)
  intro he
  have hm : X ∈ Ideal.comap (algebraMap k[X] (integralClosure k[X] (ClosedAt k))) P := h
  rw [he] at hm
  exact X_ne_zero hm

theorem over_parameter_turn [CharZero k]
    (P : Ideal (integralClosure k[X] (ClosedAt k))) [P.IsPrime]
    (h : algebraMap k[X] (integralClosure k[X] (ClosedAt k)) X ∈ P)
    {α β : ClosedAt k} (hz : PreservesZeros (FunctionFieldAt k) P α β) :
    ∃ a : ClosedAt k ≃ₐ[FunctionFieldAt k] ClosedAt k,
      (∀ x, onIntegral k[X] a x ∈ P ↔ x ∈ P) ∧ a α = β := by
  exact hz.at_prime (over_parameter_maximal P h)

end BUFM.PoleInertia

end
end


-- Positive.PreservationOfZerosPassesToTheLimitOfBranches
section



/-! # Preservation of zeros under specialization of the embeddings and primes -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter
variable {ι : Type*} {D : Type*} (V : Ultrafilter ι)
variable [Algebra K E] [Algebra R K] [Algebra R E] [IsScalarTower R K E]

theorem PreservesZeros.of_motion {P : Ideal (integralClosure R E)}
    {α β : E} (a : E ≃ₐ[K] E) (ha : ∀ x, onIntegral R a x ∈ P ↔ x ∈ P)
    (he : a α = β) : PreservesZeros K P α β := by
  intro p x y hx hy hP
  have h : onIntegral R a x = y := by
    apply Subtype.ext
    change a x.val = y.val
    rw [← hx,← aeval_algHom_apply,he,hy]
  exact h ▸ (ha x).mpr hP

omit [Algebra R K] [IsScalarTower R K E] in
theorem PreservesZeros.passage (P : ι → Ideal (integralClosure R E)) (a b : ι → E)
    {α β : E} (ha : ∀ᶠ i in (V : Filter ι), a i = α)
    (hb : ∀ᶠ i in (V : Filter ι), b i = β)
    (h : ∀ᶠ i in (V : Filter ι), PreservesZeros K (P i) (a i) (b i)) :
    PreservesZeros K (commonIdeal V P) α β := by
  intro p x y hx hy hP
  have hw : ∀ᶠ i in (V : Filter ι), x ∈ P i := hP
  change ∀ᶠ i in (V : Filter ι), y ∈ P i
  filter_upwards [ha,hb,h,hw] with i hi hj hk hl
  rw [hi,hj] at hk
  exact hk p x y hx hy hl

end BUFM.PoleInertia

end
end
