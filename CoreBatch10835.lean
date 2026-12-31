import Packed743.B0081
import CoreBatch00487


-- Extended755.E015
section



/-! # Good Euler polynomials in prime cyclic base change -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar

open Matrix
variable {N K : Type u} [Field N] [NumberField N] [Field K] [NumberField K]
    [Algebra N K] {n : ℕ} {Y : Packets.{u}}

theorem conjugacy_after_residue_power (B : LocalWD.Family N n) (T : LocalWD.Family K n)
    (hb : ∀ v, (B.localAt v).FrobeniusSemisimple)
    (ht : ∀ v, (T.localAt v).FrobeniusSemisimple)
    (v : Place K)
    (h : ((B.raw (Reduction.below N v)).val ^ residuePower N v).charpoly =
           (T.raw v).val.charpoly) :
    IsConj (B.raw (Reduction.below N v) ^ residuePower N v) (T.raw v) := by
  apply SatakePolynomial.isConj_of_charpoly _ (ht v)
  · rwa [Units.val_pow_eq_pow_val]
  · rw [Units.val_pow_eq_pow_val]
    change Module.End.IsSemisimple
      (toLinAlgEquiv' ((B.raw (Reduction.below N v)).val ^ residuePower N v))
    rw [map_pow]
    exact (hb _).pow _

end Published
end BUFM.PositiveBG

end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar

open Matrix
variable {N K : Type u} [Field N] [NumberField N] [Field K] [NumberField K]
    [Algebra N K] {n : ℕ} {Y : Packets.{u}}

def PrimeCyclicPolynomials (W : Packets.{u}) : Prop :=
  ∀ {N K : Type u} [Field N] [NumberField N] [Field K] [NumberField K] [Algebra N K]
    [IsGalois N K] [IsCyclic (K ≃ₐ[N] K)] {n : ℕ}
    (π : (W.classes N n).Rep), unitary W.spectrum π → (finrank N K).Prime →
    ∀ C : ClassChar N, (∀ a, C.full a = 1 ↔ Infinity.Global.PrincipalNorm K a) →
    orderOf C.full = finrank N K → (∀ t, ‖(C.full t).val‖ = 1) → ¬ EulerFixed W.spectrum π C →
      ∃ σ : (W.classes K n).Rep, (∀ᶠ v in cofinite,
        ((((W.classes N n).finitePart π).raw (Reduction.below N v)).val ^
          residuePower N v).charpoly = (((W.classes K n).finitePart σ).raw v).val.charpoly) ∧
      ∀ s : Emb K, ∀ w,
        total ((W.classes N n).arch π (s.comp (IsScalarTower.toAlgHom ℚ N K))) w =
          total ((W.classes K n).arch σ s) w

theorem PrimeCyclicPolynomials.change (h : PrimeCyclicPolynomials Y)
    (hs : ∀ {N : Type u} [Field N] [NumberField N] {n : ℕ}
      (π : (Y.spectrum.systems N n).Rep) (v : Place N),
      (((Y.spectrum.systems N n).finitePart π).localAt v).FrobeniusSemisimple) :
    PrimeCyclicChange Y := by
  intro N K _ _ _ _ _ _ _ n _ π hu hp C hc ho ha ht
  obtain ⟨σ,hb,hv⟩ := h (K:=K) (n:=n) π hu hp C hc ho ha ht
  refine ⟨σ,?_,hv⟩
  filter_upwards [hb] with v hr
  exact fun _ _ ↦ conjugacy_after_residue_power ((Y.classes N n).finitePart π)
    ((Y.classes K n).finitePart σ) (hs π) (hs σ) v hr

end Published
end BUFM.PositiveBG

end
end


-- Extended755.E322
section


/-! # A single normalized induction on the actual smooth spaces -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue

open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}

variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical

open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}

open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

open LocalWD.Infinity LocalWD.Infinity.LocalType LocalWD.Infinity.LocalType.Logarithm
open SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments

open LocalWD.LinearLabels.Simultaneous
variable {Λ : Type u} [Fintype Λ]

/-- A single presentation of the irreducible local product, in an
unspecified order of the inducing factors. -/
def oneInduction (U : Λ → LocalSpace (panel v) (ULift.{u} (Fin n)))
    (V : LocalSpace (panel v) ι) : Prop :=
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  ∃ l : LinearOrder Λ,
    letI := l
    ∃ D : Jacquet.Parabolic.Blocks ι (blockAt (fun _ : Λ ↦ n)),
    ∃ e : smoothVectors (actualAction (v:=v) U D) ≃ₗ[ULift.{u} ℂ] V.space,
      ∀ g x, e (translate (actualAction (v:=v) U D) g x) = V.r g (e x)

omit [IsGalois K K'] in
theorem oneInduction.change_representatives
    {U : Λ → LocalSpace (panel v) (ULift.{u} (Fin n))} {V : LocalSpace (panel v) ι}
    (h : oneInduction (v:=v) U V)
    {Z : Λ → LocalSpace (panel v) (ULift.{u} (Fin n))}
    (hr : ∀ i, linkedSpaces (v:=v) (Z i) (U i)) :
    oneInduction (v:=v) Z V := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  obtain ⟨l,D,e,he⟩ := h
  letI := l
  refine ⟨l,D,?_⟩
  unfold linkedSpaces at hr
  choose f hf using hr
  obtain ⟨d,hd⟩ := D.induced_tensor_iso (P:=panel v)
    (C:=fun i ↦ (Z i).compact) (H:=fun i ↦ (U i).compact)
    (fun i ↦ (Z i).r) (fun i ↦ (U i).r) (D.normalize (panel v) (panelVal v) 0)
    (normScale v) f hf
  refine ⟨d.trans e,fun g x ↦ ?_⟩
  exact (congrArg e (hd g x)).trans (he g (d x))

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end
