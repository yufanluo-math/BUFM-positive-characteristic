import CoreBatch10848
import Packed743.B0081
import CoreBatch10854
import CoreBatch10840
import Packed743.B0062
import Packed743.B0063
import CoreBatch10805
import CoreBatch10837
import CoreBatch10845


-- Extended755.E324
section




/-! # One product at one prime above each split place -/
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

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}
open PlaceRing LocalWeil LocalWD.SplitPair LocalWD.Parameter.LocalClass
open LocalWD.LinearLabels
variable {v : Place F} {x y : Place D} {E : Arithmetic.{u}}
set_option maxHeartbeats 11200000

/-- At a split place use a single normalized induction on actual
smooth factors at one prime above it. -/
def oneProduct (Y : CuspidalData.{u}) (J : FieldView F D)
    (π : (Y.factors.all D n).Rep) (σ : (Y.factors.all F m).Rep) : Prop :=
  ∀ (E : Arithmetic.{u}) (v : Place F) (hs : SplitAt J v),
    ∃ x : Fibre D v,
      oneInduction (v:=x.val)
        (fun a : D ≃ₐ[F] D ↦ (Y.factors.all D n).space (atAut (n:=n) Y.packets π a) x.val)
        (overUpper E hs x.prop ((Y.factors.all F m).space σ v))


theorem oneProduct.induction {π : (Y.factors.all D n).Rep}
    {σ : (Y.factors.all F (finrank F D * n)).Rep}
    (h : oneProduct (n:=n) (m:=finrank F D * n) Y J π σ)
    (hy : Y.withClassTransfer) :
    smoothProduct (n:=n) (m:=finrank F D * n) Y J π σ := by
  obtain ⟨_,_,b,hb,_⟩ := hy
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,(Y.factors.all D n).positive π⟩⟩⟩
  letI : Nonempty (ULift.{u} (Fin (finrank F D * n))) :=
    ⟨⟨⟨0,(Y.factors.all F _).positive σ⟩⟩⟩
  intro E v hs
  obtain ⟨x,hx⟩ := h E v hs
  obtain ⟨H,_⟩ := hb x.val
  let W := Y.factors.all D n
  let Z := atAut (F:=F) (n:=n) Y.packets π
  refine ⟨x,oneInduction.all_on_smooth_spaces (C:=fun a ↦ W.parameter Y.correspondence (Z a) x.val)
    H hx (overUpper_simple E hs x.prop ((Y.factors.all F _).simple σ v))
    (W.positive π) ?_ (fun a ↦ W.frobenius Y.correspondence (Z a) x.val) ?_⟩
  · simp [IsGalois.card_aut_eq_finrank]
  · intro a
    exact inverse_at_forward Y.correspondence (Y.inductionFromParameters b) _ (W.simple (Z a) x.val) _
      (W.parameter_label Y.correspondence (Z a) x.val)
end CuspOrbit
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

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}
open PlaceRing LocalWeil LocalWD.SplitPair LocalWD.Parameter.LocalClass
open LocalWD.LinearLabels
variable {v : Place F} {x y : Place D} {E : Arithmetic.{u}}
set_option maxHeartbeats 11200000

theorem smoothProduct.one {π : (Y.factors.all D n).Rep}
    {σ : (Y.factors.all F (finrank F D * n)).Rep}
    (h : smoothProduct (n:=n) (m:=finrank F D * n) Y J π σ)
    (hy : Y.withClassTransfer) :
    oneProduct (n:=n) (m:=finrank F D * n) Y J π σ := by
  obtain ⟨_,_,_,hb,_⟩ := hy
  letI : Nonempty (ULift.{u} (Fin (finrank F D * n))) :=
    ⟨⟨⟨0,(Y.factors.all F _).positive σ⟩⟩⟩
  intro E v hs
  obtain ⟨x,hx⟩ := h E v hs
  obtain ⟨H,_⟩ := hb x.val
  obtain ⟨l,D',_⟩ := H.layers (ι:=ULift.{u} (Fin (finrank F D * n)))
    (fun _ : D ≃ₐ[F] D ↦ n) (fun _ ↦ (Y.factors.all D n).positive π)
    (by simp [IsGalois.card_aut_eq_finrank])
  exact ⟨x,l,D',hx l D'⟩
end CuspOrbit
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E325
section



/-! # Cyclic descent with one ordering at each split place -/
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

def OrbitWithOneOrder (Y : CuspidalData.{u}) : Prop :=
  let W := Y.packets
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)]
    (J : FieldView F D) {n : ℕ} (π : (W.spectrum.catalogue.cusps D n).Rep), (finrank F D).Prime →
    unitary W.spectrum π → Independent F (W.spectrum.catalogue.cusps D n) π →
    ∃ (σ : (W.spectrum.catalogue.cusps F (finrank F D * n)).Rep),
      CuspOrbit.Lifts (F:=F) (D:=D) (n:=n) (m:=finrank F D * n) W π σ ∧
      CuspOrbit.oneProduct (n:=n) (m:=finrank F D * n) Y J π σ


theorem orbit_one_order {Y : CuspidalData.{u}} (hy : Y.withClassTransfer) :
    OrbitWithOneOrder Y ↔ OrbitWithoutCharacter Y := by
  constructor
  · intro h F D _ _ _ _ _ _ _ J n π hp hu hi
    obtain ⟨σ,hb,ht⟩ := h J (n:=n) π hp hu hi
    exact ⟨σ,hb,ht.induction hy⟩
  · intro h F D _ _ _ _ _ _ _ J n π hp hu hi
    obtain ⟨σ,hb,ht⟩ := h J (n:=n) π hp hu hi
    exact ⟨σ,hb,ht.one hy⟩
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E329
section




/-! # The full local parameters of the single smooth product -/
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

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}
open PlaceRing LocalWeil LocalWD.SplitPair LocalWD.Parameter.LocalClass
open LocalWD.LinearLabels
variable {v : Place F} {x y : Place D} {E : Arithmetic.{u}}
set_option maxHeartbeats 11200000
open Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open scoped Classical

theorem equivariance_of_tensor_and_transfer (hL : Y.withClassTransfer)
    (U : CharacterTensor Y) (hm : SatakeChoice.Independence Y.system) : Y.equivariant := by
  have hl := (hL.inert hm).fixed
  obtain ⟨b,_⟩ := hL.2.2
  have hu := (U.laws_of_fixed_parabolics hl).parameters Y (Y.inductionFromParameters b)
  exact hl.ordered.traces.rows.equivariant hm hu


theorem oneProduct.split_parameters (hL : Y.withClassTransfer)
    (U : CharacterTensor Y) (hm : SatakeChoice.Independence Y.system)
    (E : Arithmetic.{u})
    {π : (Y.packets.classes D n).Rep} {σ : (Y.packets.classes F (finrank F D * n)).Rep}
    (h : oneProduct (n:=n) (m:=finrank F D * n) Y J π σ) :
    AtEverySplit J ((Y.packets.classes D n).finitePart π)
      ((Y.packets.classes F (finrank F D * n)).finitePart σ) := by
  have hy := equivariance_of_tensor_and_transfer hL U hm
  exact ((h.induction hL).upper.implies_local_sum hy E).recovers hy hm E
end CuspOrbit
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E331
section




/-! # Prime cyclic descent with separate conditions on the three sets of places -/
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


/-- Prime cyclic descent with disjoint local tests. At infinity only
the original source occurs. -/
def OrbitByPlaces (Y : CuspidalData.{u}) : Prop :=
  let W := Y.packets
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)]
    (J : FieldView F D) {n : ℕ} (π : (W.spectrum.catalogue.cusps D n).Rep), (finrank F D).Prime →
    unitary W.spectrum π → Independent F (W.spectrum.catalogue.cusps D n) π →
    ∃ (σ : (W.spectrum.catalogue.cusps F (finrank F D * n)).Rep),
      CuspOrbit.archSum (F:=F) (D:=D) (n:=n) (m:=finrank F D * n) W π σ ∧
      CuspOrbit.awayPolynomials (n:=n) (m:=finrank F D * n) W J π σ ∧
      CuspOrbit.oneProduct (n:=n) (m:=finrank F D * n) Y J π σ



theorem orbit_by_places {Y : CuspidalData.{u}} (E : Arithmetic.{u})
    (hL : Y.withClassTransfer) (U : CharacterTensor Y)
    (hm : LocalWD.SatakeChoice.Independence Y.system) :
    OrbitByPlaces Y ↔ OrbitWithoutCharacter Y := by
  rw [← orbit_one_order hL]
  have hy := CuspOrbit.equivariance_of_tensor_and_transfer hL U hm
  constructor
  · intro h F D _ _ _ _ _ _ _ J n π hp hu hi
    obtain ⟨σ,ha,hf,hs⟩ := h J (n:=n) π hp hu hi
    exact ⟨σ,⟨hf.all hy hm E (hs.split_parameters hL U hm E),
      (CuspOrbit.archSum_iff hy hm).mp ha⟩,hs⟩
  · intro h F D _ _ _ _ _ _ _ J n π hp hu hi
    obtain ⟨σ,hb,hs⟩ := h J (n:=n) π hp hu hi
    refine ⟨σ,(CuspOrbit.archSum_iff hy hm).mpr hb.infinity,?_,hs⟩
    filter_upwards [hb.good] with w hw using fun _ ↦ hw
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E333
section





/-! # The two cyclic induction tests over the common correspondence -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 1600000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
open BaseChange.Satake.Cuspidal Crystalline
namespace Published

theorem orbit_of_local_comparisons {W : CuspidalData.{u}} (A : PerPlaceArithmetic.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K], LocalWD.Infinity.Global.NormSubgroups K)
    (L : W.withPrimeTests) (U : CharacterTensor W) (m : LocalWD.SatakeChoice.Independence W.system) :
    OrbitByPlaces W ↔ OrbitWithoutCharacter W :=
  let N : W.symbols.FiniteNorm := L.fixed.1
  orbit_by_places ((A.fixed N).completions (fun K _ _ ↦ (B K).fixed N)) L.fixed U m
end Published
end BUFM.PositiveBG

end
end
