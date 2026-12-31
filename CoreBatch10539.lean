import Packed743.B0005
import CoreBatch10364
import CoreBatch10277
import CoreBatch00572
import CoreBatch00744
import CoreBatch00256


-- Extended755.E075
section




/-! # A lift of a real vector to one character and the trace of the real projector -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

namespace Circles
open RealOrder RealOrder.ReductionMap
variable {U : Circles C π} (T : U.AtPrime p) [CharZero K]
  (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C) (n : ℕ)


open RealOrder.ReductionMap.Residual



variable {X hω n}

theorem real_complex_projection (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C) (n : ℕ) :
    (complexAt X ω).mapMatrix (projection hω X n) =
      (C.stalk Cplx.{u}).projector hω (Betti.chosenAt (std.symm.toRingHom.comp X.j) hω) n := by
  rw [complexAt,← RingHom.mapMatrix_comp,RingHom.comp_apply,specification,
    ← Projective.projective_average hω ((X.complex hω).betti hω),forget,Betti.projectorAt]

theorem real_complex_idempotent (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C)
    (hd : n + 2 < m) :
    (complexAt X ω).mapMatrix (projection hω X n) =
      (C.flipData hω (Betti.primitiveAt (std.symm.toRingHom.comp X.j) hω) hd).idempotent := by
  rw [real_complex_projection]
  exact (C.flipData hω (Betti.primitiveAt _ hω) hd).real_sum (Mirror.evaluation hω (Betti.primitiveAt _ hω))

end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

namespace Circles
open RealOrder RealOrder.ReductionMap
variable {U : Circles C π} (T : U.AtPrime p) [CharZero K]
  (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C) (n : ℕ)


open RealOrder.ReductionMap.Residual



variable {X hω n}


omit [CharZero K] in
theorem dimension_of_projection {W k : Type u} [Fintype W] [DecidableEq W] [Field k] [CharZero k]
    (P : Matrix W W k) (hi : P * P = P) (ht : P.trace = n) : finrank k (Image P) = n := by
  have hp : LinearMap.IsProj (Image P) P.toLin' :=
    ⟨fun x ↦ LinearMap.mem_range_self P.toLin' x, fun x hx ↦ fixes hi ⟨x,hx⟩⟩
  have h := hp.trace
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k W)] at h
  change (LinearMap.toMatrix' P.toLin').trace = _ at h
  rw [LinearMap.toMatrix'_toLin',ht] at h
  exact Nat.cast_injective h.symm

theorem real_complex_dimension (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C)
    (ho : Odd m) (he : Even n) (hd : n + 2 < m) :
    finrank Cplx.{u} (Image ((complexAt X ω).mapMatrix (projection hω X n))) = n := by
  refine dimension_of_projection _ ?_ ?_
  · rw [← map_mul,projective_idem hω X n hd]
  rw [real_complex_projection]
  exact Betti.traceAt _ hω (((X.complex hω).betti hω).count hω ho he hd) hd

end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

namespace Circles
open RealOrder RealOrder.ReductionMap
variable {U : Circles C π} (T : U.AtPrime p) [CharZero K]
  (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C) (n : ℕ)


open RealOrder.ReductionMap.Residual



variable {X hω n}


theorem real_from_one_character (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C)
    (hd : n + 2 < m)
    (x : Image ((complexAt X ω).mapMatrix (projection hω X n))) :
    ∃ y ∈ Diamond.weight (linear (C.stalk Cplx.{u}).ρ)
      (Mirror.character n hω (Betti.primitiveAt (std.symm.toRingHom.comp X.j) hω)),
        x.val = y + (C.stalk Cplx.{u}).J.toLin' y := by
  obtain ⟨v,hv⟩ := x.property
  rw [← hv,Matrix.toLin'_apply,real_complex_idempotent hω X hd]
  exact (C.flipData hω (Betti.primitiveAt _ hω) hd).image v

end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Extended755.E245
section





/-! # The geometric lemma at the standard Borel of every finite completion. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Jacquet BUFM.Jacquet.Series
open BUFM.PositiveBG.PlaceRing
open scoped Pointwise Classical BigOperators Matrix
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 440000
theorem locally_compact {P : Panel.Place.{u}} (t : PanelTopology P) (ι : Type u)
    [Fintype ι] [LinearOrder ι] :
    letI := t.top
    LocallyCompactSpace (GL ι P.F) := by
  letI := t.top
  letI := t.sep
  letI := t.ring
  have ho : IsOpen (P.hyp ι : Set (GL ι P.F)) := (t.open_gl ι).isOpen_range
  exact (t.compact_gl ι).locallyCompactSpace_of_mem_nhds_of_group
    (ho.mem_nhds (P.hyp ι).one_mem)

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Jacquet BUFM.Jacquet.Series
open BUFM.PositiveBG.PlaceRing
open scoped Pointwise Classical BigOperators Matrix
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 440000
theorem geometric_at_prime {K : Type u} [Field K] [NumberField K]
    {ι : Type u} [Fintype ι] [LinearOrder ι] (v : Place K)
    {F : Type u} [Field F] [CharZero F] {w : F} (hw : w ≠ 0)
    (hroot : w^2 = (Primes.norm v:F)) :
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    (UpperPoints.atPrime v ι 1).GeometricalLemma (panelVal v) hw := by
  letI := (placeTopology v).top
  letI := (placeTopology v).sep
  letI := (placeTopology v).ring
  letI := locally_compact (placeTopology v) ι
  apply geometric_in_frame (UpperPoints.atPrime v ι 1) (panelVal v) hw
    ((placeTopology v).upper_compact ι) _ ((placeTopology v).compact_gl ι)
    (BUFM.Isobaric.Chamber.iwasawa (panelVal v) ι)
  rwa [PlaceRing.size]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Jacquet BUFM.Jacquet.Series
open BUFM.PositiveBG.PlaceRing
open scoped Pointwise Classical BigOperators Matrix
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 440000
open BUFM.Primes.Marking.Ambient.Projection

/-- The former complex geometric-lemma input, now a theorem without arguments. -/
theorem complex_geometric_lemma : ComplexGeometricLemma.{u} := by
  intro K _ _ ι _ _ _ v
  letI : CharZero (ULift.{u} ℂ) := ULift.ringEquiv.toRingHom.charZero
  exact geometric_at_prime (ι:=ι) v (ComplexRoots.root complexScalars.{u}.toRingHom v).ne_zero
    (ComplexRoots.square complexScalars.{u}.toRingHom v)

end BUFM.PositiveBG.CellCalculation

end
end
