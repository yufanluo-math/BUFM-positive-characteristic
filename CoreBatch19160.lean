import CoreBatch16185
import CoreBatch10890
import CoreBatch10929
import CoreBatch10042
import CoreBatch00497
import CoreBatch10924
import CoreBatch10902
import CoreBatch10519
import CoreBatch19157


-- CompatWeilColumns
section


/-! # Extension of coefficients of the Weil module on the distinguished component
The Weil action is transported as a whole. This preserves its ordinary
semisimplification including the inertia action at the coefficient prime.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 400000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)

open GroundChange
variable (M : IntermediateField ℚ_[p] F) [FiniteDimensional ℚ_[p] M]
    [Algebra L.E M] [IsScalarTower ℚ_[p] L.E M] [IsScalarTower L.E M F]
    {J : Type u} [Fintype J] [DecidableEq J] (b : Basis J L.E M)

open BUFM.Isobaric.WeilFactors

def columnAction (A : L.WeilOperators) : group z →* End L.K₀ (J → L.V) where
  toFun g := {
    toFun := fun x i ↦ A.T g (x i)
    map_add' := fun x y ↦ funext fun i ↦ map_add (A.T g) (x i) (y i)
    map_smul' := fun a x ↦ funext fun i ↦ map_smul (A.T g) a (x i) }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change A.T 1 (x i) = x i
    rw [map_one]
    rfl
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    funext i
    change A.T (g*h) (x i) = A.T g (A.T h (x i))
    rw [map_mul]
    rfl

theorem column_iterate (m : ℕ) (x : J → L.V) (i : J) :
    ((L.expanded M b).φ^[m] x) i = L.φ^[m] (x i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg L.φ ih

def expandedOperators (A : L.WeilOperators) : (L.expanded M b).WeilOperators where
  T := L.columnAction (J:=J) A
  linear := by
    intro g a x
    funext i
    change A.T g (∑ j, L.act (coeff b a i j) (x j)) =
      ∑ j, L.act (coeff b a i j) (A.T g (x j))
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ A.linear g _ _
  inertia := by
    intro k x
    funext i
    exact A.inertia k (x i)
  geometricFrob := by
    intro x
    funext i
    exact (A.geometricFrob (x i)).trans (congrArg (L.move (geometric z)) (L.column_iterate M b _ x i).symm)

theorem projected_read (A : L.WeilOperators) (g : group z) (x : L.V) :
    A.projected g (Component.read F L.act x) = Component.read F L.act (A.T g x) :=
  Component.operator_read F L.act (A.T g) (A.linear g) x

theorem intertwine_columns (A : L.WeilOperators) (j : J) (g : group z) (x : L.Part) :
    L.componentEquiv M b j (A.projected g x) =
    (L.expandedOperators M b A).projected g (L.componentEquiv M b j x) := by
  induction x using Component.induction F L.act with
  | hz => simp only [map_zero]
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hs c x =>
    simp only [map_smul,L.projected_read A,L.read_column M b j,
      (L.expanded M b).projected_read]
    have hh : Pi.single j (A.T g x) =
        (L.expandedOperators M b A).T g (Pi.single j x) := by
      funext i
      change (Pi.single j (A.T g x) : J → L.V) i = A.T g ((Pi.single j x : J → L.V) i)
      by_cases h : i = j
      · subst i
        simp only [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]
    rw [hh]

def columnIso (A : L.WeilOperators) (j : J) :
    Iso (L.expandedOperators M b A).object A.object where
  e := (L.componentEquiv M b j).symm
  comm g x := by
    change (L.componentEquiv M b j).symm ((L.expandedOperators M b A).projected g x) =
      A.projected g ((L.componentEquiv M b j).symm x)
    apply (L.componentEquiv M b j).symm_apply_eq.mpr
    rw [L.intertwine_columns M b A j,LinearEquiv.apply_symm_apply]

variable {τ : group z →* Matrix (Fin n) (Fin n) F}

theorem enlarge_semisimplification (U : IntermediateField ℚ_[p] F) [FiniteDimensional ℚ_[p] U]
    (A : L.WeilOperators) (h : Same A.object (ofMatrix τ)) :
    ∃ L' : PeriodModule D z e₀ s, U ≤ L'.E ∧
      ∃ B : L'.WeilOperators, Same B.object (ofMatrix τ) := by
  let N := L.E ⊔ U
  have hN : L.E ≤ N := le_sup_left
  letI : Algebra L.E N := (IntermediateField.inclusion hN).toAlgebra
  letI : IsScalarTower ℚ_[p] L.E N := IsScalarTower.of_algebraMap_eq fun x ↦
    ((IntermediateField.inclusion hN).commutes x).symm
  letI : IsScalarTower L.E N F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : FiniteDimensional ℚ_[p] N := IntermediateField.finiteDimensional_sup _ _
  letI : FiniteDimensional L.E N := Module.Finite.of_restrictScalars_finite ℚ_[p] L.E N
  let B₁ := Module.Free.chooseBasis L.E N
  let j := Classical.arbitrary (Module.Free.ChooseBasisIndex L.E N)
  exact ⟨L.expanded N B₁,show U ≤ N from le_sup_right,L.expandedOperators N B₁ A,
    h.pull (L.columnIso N B₁ A j)⟩

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational



end
end


-- CompatWeilModel
section


/-! # Changing the Galois model over one finite extension of the coefficient field -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 400000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)


open BUFM.Isobaric.WeilFactors
variable {s' : decomp z.w →* Matrix (Fin n) (Fin n) F}

def rebaseOperators (r : decomp z.w →* Matrix (Fin n) (Fin n) L.E)
    (hr : L.E.val.toRingHom.mapMatrix.toMonoidHom.comp r = s')
    (S : GL (Fin n) L.E) (hS : ∀ g, S.val * L.t g = r g * S.val) (A : L.WeilOperators) :
    (L.rebase r hr S hS).WeilOperators where
  T := A.T
  linear := A.linear
  inertia := A.inertia
  geometricFrob := A.geometricFrob

theorem rebase_semisimplification
    (U : GL (Fin n) F) (h : ∀ g, U.val * s g = s' g * U.val)
    (hu : ∀ i j, U.val i j ∈ L.E) (hv : ∀ i j, U.inv i j ∈ L.E)
    (ht : ∀ g i j, s' g i j ∈ L.E)
    (A : L.WeilOperators) (hτ : Same A.object (ofMatrix ρ)) :
    ∃ L' : PeriodModule D z e₀ s', L'.E = L.E ∧
      ∃ B : L'.WeilOperators, Same B.object (ofMatrix ρ) := by
  let f : Matrix (Fin n) (Fin n) L.E →+* Matrix (Fin n) (Fin n) F := L.E.val.toRingHom.mapMatrix
  have hf : Function.Injective f := by
    intro C B hAB
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun C : Matrix (Fin n) (Fin n) F ↦ C i j) hAB)
  let T : Matrix (Fin n) (Fin n) L.E := Matrix.of fun i j ↦ ⟨U.val i j,hu i j⟩
  let T' : Matrix (Fin n) (Fin n) L.E := Matrix.of fun i j ↦ ⟨U.inv i j,hv i j⟩
  have hT : f T = U.val := rfl
  have hT' : f T' = U.inv := rfl
  let S : GL (Fin n) L.E := ⟨T,T',hf (by rw [map_mul,hT,hT',U.val_inv,map_one]),
    hf (by rw [map_mul,hT',hT,U.inv_val,map_one])⟩
  obtain ⟨r,hr⟩ := SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.over_chosen_coefficients s' L.E ht
  have hS (g) : S.val * L.t g = r g * S.val := by
    apply hf
    have h₁ : f (L.t g) = s g := DFunLike.congr_fun L.realizes g
    have h₂ : f (r g) = s' g := DFunLike.congr_fun hr g
    rw [map_mul,map_mul,show f S.val = U.val from hT,h₁,h₂,h]
  exact ⟨L.rebase r hr S hS,rfl,L.rebaseOperators r hr S hS A,hτ⟩

theorem transfer_semisimplification [Algebra.IsAlgebraic ℚ_[p] F]
    (U : GL (Fin n) F) (h : ∀ g, U.val * s' g = s g * U.val)
    (A : L.WeilOperators) (hτ : Same A.object (ofMatrix ρ)) :
    ∃ L' : PeriodModule D z e₀ s', ∃ B : L'.WeilOperators, Same B.object (ofMatrix ρ) := by
  obtain ⟨M,hM,_,hu,hv,hm⟩ := matrix_field L.E U
  obtain ⟨L₁,hM₁,A₁,hτ₁⟩ := L.enlarge_semisimplification M A hτ
  have ht (g) (i j) : s g i j ∈ L.E := by
    have he := DFunLike.congr_fun L.realizes g
    rw [← he]
    exact (L.t g i j).property
  have ht' (g) (i j) : s' g i j ∈ L₁.E := hM₁ (hm _ _ (h g) (ht g) i j)
  have hk (g) : U.inv * s g = s' g * U.inv := by
    rw [← mul_one (s g),← U.val_inv,← mul_assoc (s g),← h,← mul_assoc,← mul_assoc,U.inv_val,one_mul]
  obtain ⟨L₂,_,A₂,hτ₂⟩ := L₁.rebase_semisimplification (s':=s') U⁻¹ hk
    (fun i j ↦ hM₁ (hv i j)) (fun i j ↦ hM₁ (hu i j)) ht' A₁ hτ₁
  exact ⟨L₂,A₂,hτ₂⟩

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational



end
end


-- AutoResidualTrace
section


/-! # A single good-place congruence determines every reduction

Both representations have the same positive rank. Only the target is
assumed absolutely irreducible. The conjugacy criterion comes from image
spanning and the matrix trace pairing, also when the prime divides the rank.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 620000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}


variable {J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A}
open Infinity Infinity.Global NormSymbol SinglePlace.Induction GlobalArtin
open scoped Classical
open Filter
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FiniteUnits

variable {J₁ : FinitePairs.WDAttachment Φ₀ Y A}
set_option linter.unusedSectionVars false


/-- This congruence involves only the normalized unramified trace.
The integral lattice and the reduction map are both absent. -/
def ResidueAtGoodPlaces (Y : Published.CuspidalData.{u})
    (D : Coefficient.Comparison V.D) (x : (Y.factors.all K (Fintype.card ι)).Rep)
    (r : GK K →* GL ι V.D) : Prop :=
  ∀ᶠ v : Place K in cofinite,
    D.A.valuation (D.j (Potential.normPower v (Fintype.card ι) *
      (((Y.packets.spectrum.systems K _).finitePart x).raw v).val.trace) -
      (scalarExtension (base V) r (reference v).φ⁻¹).val.trace) < 1

theorem same_on_reference [Nonempty ι] {k : Type u} [Field k] [IsAlgClosed k]
    (C : Chebotarev K) {a b : GK K →* GL ι k}
    (hs : Simple b.range)
    (ha : IsLocallyConstant (fun g ↦ (a g).val.trace))
    (hb : IsLocallyConstant (fun g ↦ (b g).val.trace))
    (h : ∀ᶠ v : Place K in cofinite,
      (a (reference v).φ⁻¹).val.trace = (b (reference v).φ⁻¹).val.trace) :
    ∃ X : GL ι k, ∀ g, X * a g * X⁻¹ = b g := by
  apply SingleBlock.same_realization Reduction.Density.image_spanning hs
  let S := {v : Place K | (a (reference v).φ⁻¹).val.trace ≠ (b (reference v).φ⁻¹).val.trace}
  have hS : S.Finite := h
  have he : atOne (fun z : Frobenius K ↦ (a z.φ⁻¹).val.trace = (b z.φ⁻¹).val.trace) :=
    ⟨S,hS,fun v hv ↦ ⟨reference v,rfl,not_not.mp hv⟩⟩
  have hconj (q : GK K →* GL ι k) (x y : GK K) :
      (q (x * y * x⁻¹)).val.trace = (q y).val.trace :=
    IntegralModels.trace_conjugate (X:=q x) (by rw [map_mul,map_mul,map_inv])
  intro g
  obtain ⟨z,s,hz,h₁,h₂⟩ := C.oneLift he
    ((ha.isOpen_fiber (a g).val.trace).inter (hb.isOpen_fiber (b g).val.trace)) ⟨g,rfl,rfl⟩
  change (a (s * z.φ⁻¹ * s⁻¹)).val.trace = (a g).val.trace at h₁
  change (b (s * z.φ⁻¹ * s⁻¹)).val.trace = (b g).val.trace at h₂
  rw [← h₁,← h₂,hconj,hconj]
  exact hz

theorem ResidueAtGoodPlaces.of_model (ht : frobeniusTrace Y D x t)
    (hw : Model t w) (hf : Extends f)
    (h : ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
      ∀ g, X * GeneralLinearGroup.map f (w g) * X⁻¹ =
        geometric (LargeResidual.reduction r) g) :
    ResidueAtGoodPlaces Y D x r := by
  obtain ⟨X,hX⟩ := h
  filter_upwards [ht] with v hv
  let a := (reference v).φ⁻¹
  have he := IntegralModels.trace_conjugate (hX a)
  rw [IntegralModels.trace_map] at he
  have hb := (below_one_iff D hf r a (w a).val.trace).mpr he.symm
  rw [integralTrace hw] at hb
  rw [← hv]
  exact hb

theorem ResidueAtGoodPlaces.every_model [Nonempty ι]
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : ResidueAtGoodPlaces Y D x r)
    (ht : frobeniusTrace Y D x t)
    (hct : letI := Valued.mk' D.A.valuation
           Continuous fun g ↦ (t g).val)
    (hw : Model t w) (hf : Extends f) :
    ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
      ∀ g, X * GeneralLinearGroup.map f (w g) * X⁻¹ =
        geometric (LargeResidual.reduction r) g := by
  refine same_on_reference (a:=(GeneralLinearGroup.map f).comp w) C hs ?_ ?_ ?_
  · simp only [MonoidHom.comp_apply,IntegralModels.trace_map]
    exact trace_residue_lc D hw hf hct
  · simp only [residue_trace]
    exact geometricTrace_lc D hf hc
  filter_upwards [ht,h] with v hv hp
  rw [MonoidHom.comp_apply,IntegralModels.trace_map]
  apply (below_one_iff D hf r _ _).mp
  rw [integralTrace hw,hv]
  exact hp





end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- AutoSeedPlaces
section


/-! # The ordinary residual pair without an attachment parameter

The seed fixes the self-dual weight-zero cusp, its ordinary spaces and
the residual character. A congruence at almost all places then determines
the residual representation, including in ranks divisible by the prime.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 620000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}


variable {J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A}
open Infinity Infinity.Global NormSymbol SinglePlace.Induction GlobalArtin
open scoped Classical
open Filter
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FiniteUnits

variable {J₁ : FinitePairs.WDAttachment Φ₀ Y A}
set_option linter.unusedSectionVars false

theorem ResidueAtGoodPlaces.of_chosen (ht : NormalizedWD Y D x t)
    (h : ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
      ∀ g, X * reduceIn D t ht.continuous g * X⁻¹ =
        geometric (LargeResidual.reduction r) g) :
    ResidueAtGoodPlaces Y D x r := by
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have W := CompactBasis.exists_model D ht.continuous
  have f := residue_extension _ _ (closure_injective V.D)
  exact ResidueAtGoodPlaces.of_model ht.trace W.choose_spec f.choose_spec h

theorem ResidueAtGoodPlaces.chosen [Nonempty ι]
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : ResidueAtGoodPlaces Y D x r) (ht : NormalizedWD Y D x t) :
    ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
      ∀ g, X * reduceIn D t ht.continuous g * X⁻¹ =
        geometric (LargeResidual.reduction r) g := by
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have W := CompactBasis.exists_model D ht.continuous
  have f := residue_extension _ _ (closure_injective V.D)
  exact h.every_model C hs hc ht.trace ht.continuous W.choose_spec f.choose_spec

def SeedAtGoodPlaces (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (r : GK K →* GL ι V.D)
    (η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ) : Prop :=
  ResiduallyOdd (geometric (LargeResidual.reduction r)) η ∧
  ∃ (π : (Y.packets.spectrum.systems K (Fintype.card ι)).Rep)
    (_he : (A.cusps.π π).byDual (A.cusps.π π))
    (_hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes π 0),
    (Y.packets.spectrum.systems K _).classes.level ℓ π ∧
    (∀ v : Place K, (ℓ : OK K) ∈ v.val → OrdinaryOperators.Maximal V
      D.j v (((Y.packets.spectrum.systems K _).finitePart π).raw v)) ∧
    η = trivialTwist K V (Fintype.card ι) ∧ ResidueAtGoodPlaces Y D π r

variable {hK : RealBase K} {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}

theorem seedOnSystem.goodPlaces (h : seedOnSystem J₁ hK D r η) :
    SeedAtGoodPlaces Y A D r η := by
  obtain ⟨ho,π,he,hw,hl,hu,hη,hX⟩ := h
  have ht := (J₁.real (ι:=ι) π hK he 0 hw V D).choose_spec.1
  exact ⟨ho,π,he,hw,hl,hu,hη,ResidueAtGoodPlaces.of_chosen ht hX⟩

theorem SeedAtGoodPlaces.onSystem [Nonempty ι]
    (J₁ : FinitePairs.WDAttachment Φ₀ Y A) (hK : RealBase K)
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : SeedAtGoodPlaces Y A D r η) :
    seedOnSystem J₁ hK D r η := by
  obtain ⟨ho,π,he,hw,hl,hu,hη,hX⟩ := h
  have ht := (J₁.real (ι:=ι) π hK he 0 hw V D).choose_spec.1
  exact ⟨ho,π,he,hw,hl,hu,hη,hX.chosen C hs hc ht⟩

theorem seedOnSystem_iff [Nonempty ι]
    (J₁ : FinitePairs.WDAttachment Φ₀ Y A) (hK : RealBase K)
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val) :
    seedOnSystem J₁ hK D r η ↔ SeedAtGoodPlaces Y A D r η :=
  ⟨seedOnSystem.goodPlaces,SeedAtGoodPlaces.onSystem J₁ hK C hs hc⟩



end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- AutoOrdinaryPairs
section


/-! # Ordinary lifting formulated using good Frobenius values alone

The two implications transport every choice of the attachment, including
the reference reduction in its seed. No representation is selected in
the input GoodPlaceLifting.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 620000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}


variable {J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A}
open Infinity Infinity.Global NormSymbol SinglePlace.Induction GlobalArtin
open scoped Classical
open Filter
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FiniteUnits

variable {J₁ : FinitePairs.WDAttachment Φ₀ Y A}
set_option linter.unusedSectionVars false

def GoodPlaceLifting (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    RealBase K → 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (OnField Y.symbols.family (fieldInc κ) (scalarExtension (base V) r)) →
    Simple (geometric (LargeResidual.reduction r)).range →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    (∀ F : FieldView K (cyclotomicField K ℓ),
      let H := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H ∧ Adequate H ℓ) →
    Simple (scalarExtension (base V) r).range →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    Potential.Polarization.TotallyOdd D (MonoidHom.id (GK K))
      (scalarExtension (base V) r) (Potential.Polarization.extended μ) →
    SeedAtGoodPlaces Y A D r (specialCharacter μ) →
      LiftedPair Y A κ μ D r

theorem LiftedPair.onSystem (J₁ : FinitePairs.WDAttachment Φ₀ Y A) (hK : RealBase K)
    (h : LiftedPair Y A κ μ D r) : liftedOnSystem J₁ hK κ μ D r := by
  obtain ⟨π,a,hw,hπ,ht⟩ := h
  exact ⟨π,a,hw,hπ,fun hd ↦
    ht.sharesOnSystem (J₁.real (ι:=ι) π hK hd a hw V D).choose_spec.1⟩

theorem GoodPlaceLifting.onSystem (H : GoodPlaceLifting Y A)
    (J₁ : FinitePairs.WDAttachment Φ₀ Y A) : LiftingOnSystem J₁ := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  exact (H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd
    hres.goodPlaces).onSystem J₁ hK

theorem liftedOnSystem.goodPlaces {hK : RealBase K}
    (l : LocalClassification Y) (hm : HeckeIndependence A)
    (hμ : ∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι))
    (h : liftedOnSystem J₁ hK κ μ D r) : LiftedPair Y A κ μ D r := by
  obtain ⟨π,a,hw,hπ,ht⟩ := h
  have hd := (hπ.good l hm hμ).dual l hm
  have ha := (J₁.real (ι:=ι) π hK hd a hw V D).choose_spec.1
  refine ⟨π,a,hw,hπ,?_⟩
  filter_upwards [ht hd,ha.trace] with v hab hbc
  exact hab.trans hbc

theorem LiftingOnSystem.goodPlaces (H : LiftingOnSystem J₁)
    (l : LocalClassification Y) (hm : HeckeIndependence A)
    (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    GoodPlaceLifting Y A := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hn
  have h := hres.onSystem J₁ hK (C K) hs hodd.2.1
  exact (H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd h).goodPlaces l hm hμ

theorem liftingOnSystem_iff (J₁ : FinitePairs.WDAttachment Φ₀ Y A)
    (l : LocalClassification Y) (hm : HeckeIndependence A)
    (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    LiftingOnSystem J₁ ↔ GoodPlaceLifting Y A :=
  ⟨fun h ↦ h.goodPlaces l hm C, fun h ↦ h.onSystem J₁⟩




end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- CompatCM
section


/-! # Conjugate duality with the full multiplier

At an imaginary CM field use the relation of BLGGT, pp. 535–536 and
Theorem 2.1.1(1), before changing coordinates. The sign on the form
depends on the value of the multiplier on the real lift.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}

open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil

open Rational.Logarithm.Change.AttachedParameter

open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

open Infinity.Global.NormClasses AtCoefficient
variable {P₀ : LocalSymbols.{u}}

open Potential

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 340000


/-- The relation at one real place in the given representation coordinates. -/
def PolarAt (Q : FieldView L N) (t : GK N →* GL ι (Closure V.D))
    (χ : GK L →* (Closure V.D)ˣ) : Prop :=
  ∃ (τ : L →+* ℂ) (g : GK L), RealLift τ g ∧
    ∃ b : LinearMap.BilinForm (Closure V.D) (ι → Closure V.D),
      b.Nondegenerate ∧ (∀ x y, b x y = -(χ g).val * b y x) ∧
      ∀ u v : GK N, Q.emb v = g * Q.emb u * g → ∀ x y,
        b ((t u).val *ᵥ x) ((t v).val *ᵥ y) = (χ (Q.emb u)).val * b x y

omit [Fact p.Prime] [NumberField L] [NumberField N] [CharZero V.D] in
theorem polarAt_of_odd {t : GK N →* GL ι (Closure V.D)} {χ : GK L →* (Closure V.D)ˣ}
    (h : Polarization.TotallyOdd c Q.emb t χ) : PolarAt Q t χ := by
  obtain ⟨τ,g,hg,hχ,σ,b,hσ,hb,hs,he⟩ := h.2.2.1
  refine ⟨τ,g,hg,b,hb,?_,?_⟩
  · intro x y
    rw [hχ,Units.val_neg,Units.val_one,neg_neg,one_mul]
    exact hs.eq x y
  · intro u v hv x y
    have hv' : v = σ u := by
      apply Q.injective
      rw [hv,hσ,inv_eq_of_mul_eq_one_right hg.square]
    rw [hv']
    exact he _ _ _

omit [Fact p.Prime] [CharZero V.D] [NumberField K] in
theorem indexed_action (g : GK K) (x : Fin (Fintype.card ι) → Closure V.D) :
    LinearEquiv.funCongrLeft (Closure V.D) (Closure V.D) (Fintype.equivFin ι)
      (indexed t g *ᵥ x) = (t g).val *ᵥ
      LinearEquiv.funCongrLeft (Closure V.D) (Closure V.D) (Fintype.equivFin ι) x := by
  let e := Fintype.equivFin ι
  let F := Closure V.D
  change LinearEquiv.funCongrLeft F F e ((reindex e e (t g).val).mulVecLin x) = _
  rw [Matrix.mulVecLin_reindex,LinearMap.comp_apply,LinearMap.comp_apply]
  change LinearEquiv.funCongrLeft F F e ((LinearEquiv.funCongrLeft F F e).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

omit [Fact p.Prime] [NumberField L] [NumberField N] [CharZero V.D] in
theorem PolarAt.indexed_pairing {t : GK N →* GL ι (Closure V.D)} {χ : GK L →* (Closure V.D)ˣ}
    (h : PolarAt Q t χ) :
    ∃ (τ : L →+* ℂ) (g : GK L), RealLift τ g ∧
      Nonempty (CMSign.Pairing Q g χ (indexed t)) := by
  obtain ⟨τ,g,hg,b,hb,hs,he⟩ := h
  let E := LinearEquiv.funCongrLeft (Closure V.D) (Closure V.D) (Fintype.equivFin ι)
  let B := b.comp E.toLinearMap E.toLinearMap
  have hB (x y) : B x y = b (E x) (E y) := rfl
  refine ⟨τ,g,hg,⟨B,?_,fun x y ↦ hs _ _,?_⟩⟩
  · intro x hx
    apply E.injective
    rw [map_zero]
    apply hb
    intro y
    obtain ⟨z,rfl⟩ := E.surjective y
    exact hx z
  · intro u v huv x y
    rw [hB,hB,show E (indexed t u *ᵥ x) = _ from indexed_action (t:=t) u x,
      show E (indexed t v *ᵥ y) = _ from indexed_action (t:=t) v y]
    exact he u v huv _ _

def cmFactor (V : Curves.Valuation.{u} p) (Q : FieldView L N)
    (d : finrank L N = 2) (n : ℕ) : GK L →* (Closure V.D)ˣ :=
  let κ := (Coefficient.canonical p V.D).exists.choose
  CMSign.multiplier Q d (Tate.pass (Closure V.D) (Tate.cyc L κ)) n

theorem of_indexed_pairing {t : GK N →* GL ι (Closure V.D)} (h : CM Q)
    {τ : L →+* ℂ} {g : GK L} (hg : RealLift τ g)
    (b : CMSign.Pairing Q g (cmFactor V Q h.degree (Fintype.card ι)) (indexed t)) :
    symmetricForm Q t := by
  let κ := (Coefficient.canonical p V.D).exists.choose
  refine ⟨τ,g,hg,b.B,b.perfect,?_,?_⟩
  · intro x y
    have hs := b.symmetry x y
    unfold cmFactor at hs
    rwa [CMSign.negative _ h.imaginary (CMSign.tate_odd κ) hg,
      Units.val_neg,Units.val_one,neg_neg,one_mul] at hs
  · intro u v huv x y
    rw [b.equivariant u v huv]
    unfold cmFactor
    rw [CMSign.restricted]
    unfold Isobaric.power
    simp only [Tate.pass,Tate.cyc,MonoidHom.comp_apply,Q.cyclotomic]

theorem PolarAt.pull {t s : GK N →* GL ι (Closure V.D)} {X : GL ι (Closure V.D)}
    (hm : CM Q) (hx : ∀ u, X * t u * X⁻¹ = s u)
    (h : PolarAt Q s (cmFactor V Q hm.degree (Fintype.card ι))) :
    symmetricForm Q t := by
  obtain ⟨τ,g,hg,⟨b⟩⟩ := h.indexed_pairing
  obtain ⟨U,hU⟩ := indexed_transport hx
  obtain ⟨b'⟩ := b.pull U hU
  exact of_indexed_pairing hm hg b'

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end





end


-- CompatByPlaces
section




/-! # An independent model at each coefficient prime

A local semisimplification may be supplied by a different global
semisimple model at each place over the coefficient prime. Matching
geometric Frobenius traces outside a finite set suffice to transport
the whole semisimplified Weil comparison to the normalized model.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}

open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil

open Rational.Logarithm.Change.AttachedParameter

open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

open Infinity.Global.NormClasses AtCoefficient
variable {P₀ : LocalSymbols.{u}}

open Potential

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 340000


open Filter

omit [Fact p.Prime] [CharZero V.D] [NumberField L] [NumberField N] in
theorem baseForm_of_indexed {t : GK N →* GL ι (Closure V.D)}
    {χ : GK L →* (Closure V.D)ˣ} {τ : L →+* ℂ} {g : GK L} (hg : RealLift τ g)
    (b : CMSign.Pairing Q g χ (indexed t)) : PolarAt Q t χ := by
  let E := LinearEquiv.funCongrLeft (Closure V.D) (Closure V.D) (Fintype.equivFin ι)
  let B := b.B.comp E.symm.toLinearMap E.symm.toLinearMap
  have hB (x y) : B x y = b.B (E.symm x) (E.symm y) := rfl
  have he (u : GK N) (x : ι → Closure V.D) :
      E.symm ((t u).val *ᵥ x) = indexed t u *ᵥ E.symm x := by
    apply E.symm_apply_eq.mpr
    rw [show E (indexed t u *ᵥ E.symm x) = (t u).val *ᵥ E (E.symm x) from
      indexed_action (t:=t) u _, E.apply_symm_apply]
  refine ⟨τ,g,hg,B,?_,fun x y ↦ b.symmetry _ _,?_⟩
  · intro x hx
    apply E.symm.injective
    rw [map_zero]
    apply b.perfect
    intro y
    obtain ⟨z,rfl⟩ := E.symm.surjective y
    exact hx z
  · intro u v huv x y
    rw [hB,hB,he,he]
    exact b.equivariant u v huv _ _

theorem polarAt_iff_indexed {t : GK N →* GL ι (Closure V.D)} (hm : CM Q) :
    PolarAt Q t (cmFactor V Q hm.degree (Fintype.card ι)) ↔ symmetricForm Q t := by
  constructor
  · intro h
    obtain ⟨τ,g,hg,⟨b⟩⟩ := h.indexed_pairing
    exact of_indexed_pairing hm hg b
  · intro ht
    obtain ⟨τ,g,hg,⟨b⟩⟩ := ht.normalized hm.degree hm.imaginary
    exact baseForm_of_indexed hg b


theorem SeenFrobenius.transport_model {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {J : (GK K →* GL ι (Closure V.D)) → Prop}
    (C : Chebotarev K) (ht : NormalizedWD Y c x t) (h : SeenFrobenius Y c x J) :
    ∃ (s : GK K →* GL ι (Closure V.D)) (X : GL ι (Closure V.D)),
      (∀ g, X * t g * X⁻¹ = s g) ∧ J s := by
  obtain ⟨s,hs,hc,hf,hj⟩ := h
  have ha : sharesTraces s t := by
    filter_upwards [hf,ht.trace] with v hh hk
    exact hh.trans hk.symm
  obtain ⟨X,hX⟩ := ha.conjugate C hs hc ht
  exact ⟨s,X,fun g ↦ (hX g).symm,hj⟩

def AtCoefficientPlace (Φ : Rational.PeriodRings) (R : LocalWeil.Reciprocity P)
    (W : Spectra.{u}) (π : (W.systems K (Fintype.card ι)).Rep)
    (c : Coefficient.Comparison V.D) (v : Place K) (e₀ : Primes.below v = p)
    (t : GK K →* GL ι (Closure V.D)) : Prop :=
  letI := fieldStructure V
  let y := reference v
  ∃ (L : PeriodModule (Φ.log p) y e₀ ((indexed t).comp (decomp y.w).subtype))
    (M : L.WeilOperators), Same M.object
      (ofMatrix (complexAction R c.j ((W.systems K _).finitePart π) y))

theorem AtCoefficientPlace.transport {v : Place K} {e₀ : Primes.below v = p}
    {s : GK K →* GL ι (Closure V.D)} {X : GL ι (Closure V.D)}
    (h : ∀ g, X * t g * X⁻¹ = s g) (a : AtCoefficientPlace Φ R W π c v e₀ s) :
    AtCoefficientPlace Φ R W π c v e₀ t := by
  letI := fieldStructure V
  haveI := coefficient_closed V
  haveI := IsAlgClosure.isAlgebraic (R:=ℚ_[p]) (K:=Closure V.D)
  obtain ⟨U,hU⟩ := indexed_transport h
  obtain ⟨L,B,hB⟩ := a
  exact L.transfer_semisimplification
    (s':=(indexed t).comp (decomp (reference v).w).subtype) U (fun g ↦ hU g.val) B hB

theorem assemble_periods {x : (Y.factors.all K (Fintype.card ι)).Rep} (C : Chebotarev K)
    (ht : NormalizedWD Y c x t) (h : ∀ v : Place K, ∀ e₀ : Primes.below v = p,
      SeenFrobenius Y c x (AtCoefficientPlace Φ Y.symbols.family.weilSystem Y.packets.spectrum x c v e₀)) :
    OnePeriod Φ Y.symbols.family.weilSystem Y.packets.spectrum x c t := by
  intro v e₀
  obtain ⟨s,X,hX,hS⟩ := (h v e₀).transport_model C ht
  exact hS.transport hX

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end



end


-- CompatAttachment
section


/-! # One normalized attachment from placewise comparisons

The non-coefficient places use BLGGT, Theorem 2.1.1(2). At a coefficient
place only the underlying Weil semisimplification is imposed. The
ordinary, labelled and CM polarization tests have their own models.
-/


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}

open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil

open Rational.Logarithm.Change.AttachedParameter

open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

open Infinity.Global.NormClasses AtCoefficient
variable {P₀ : LocalSymbols.{u}}

open Potential

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 340000

structure PlacewiseAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep),
    RealBase N → (A.cusps.π π).byDual (A.cusps.π π) →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D), NormalizedWD Y c π t) ∧
      SeenFrobenius Y c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled
        (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
      (a = 0 → SeenFrobenius Y c π (ordinaryOnField Y.packets.spectrum Y.symbols π c))
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ hm : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D), NormalizedWD Y c π t) ∧
      SeenFrobenius Y c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled
        (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
      (∀ v : Place N, ∀ e₀ : Primes.below v = p,
        SeenFrobenius Y c π (AtCoefficientPlace Φ Y.symbols.family.weilSystem
          Y.packets.spectrum π c v e₀)) ∧
      (1 < Fintype.card ι →
        (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
        SeenFrobenius Y c π (fun t ↦ PolarAt Q t (cmFactor V Q hm.degree (Fintype.card ι))))

theorem PlacewiseAttachment.normalized
    (C : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K)
    (H : PlacewiseAttachment Φ Y A) : WDAttachment Φ Y A := by
  constructor
  · intro N ι _ _ _ _ π hn hd a ha p _ V _ c
    obtain ⟨⟨t,ht⟩,h₁,h₂⟩ := H.real π hn hd a ha V c
    obtain ⟨s,X,hX,hS⟩ := h₁.transport_model (C N) ht
    refine ⟨t,ht,Hodge.TensorLabel.LocalGround.labelled.transport (inverse_change hX) hS,?_⟩
    intro h₀ level ho
    obtain ⟨u,U,hU,hord⟩ := (h₂ h₀).transport_model (C N) ht
    exact hord level (ho.transport hU)
  · intro L N ι _ _ _ _ _ _ _ Q π a hm hc ha p _ V _ c
    obtain ⟨⟨t,ht⟩,h₁,h₂,h₃⟩ := H.cm Q π a hm hc ha V c
    obtain ⟨s,X,hX,hS⟩ := h₁.transport_model (C N) ht
    refine ⟨t,ht,Hodge.TensorLabel.LocalGround.labelled.transport (inverse_change hX) hS,
      assemble_periods (C N) ht h₂,?_⟩
    intro hi hdual
    obtain ⟨u,U,hU,hu⟩ := (h₃ hi hdual).transport_model (C N) ht
    exact PolarAt.pull hm hU hu

theorem WDAttachment.placewise (H : WDAttachment Φ Y A) : PlacewiseAttachment Φ Y A := by
  constructor
  · intro N ι _ _ _ _ π hn hd a ha p _ V _ c
    obtain ⟨t,ht,h₁,h₂⟩ := H.real π hn hd a ha V c
    exact ⟨⟨t,ht⟩,⟨t,ht.semi,ht.continuous,ht.trace,h₁⟩,
      fun h₀ ↦ ⟨t,ht.semi,ht.continuous,ht.trace,h₂ h₀⟩⟩
  · intro L N ι _ _ _ _ _ _ _ Q π a hm hc ha p _ V _ c
    obtain ⟨t,ht,h₁,h₂,h₃⟩ := H.cm Q π a hm hc ha V c
    exact ⟨⟨t,ht⟩,⟨t,ht.semi,ht.continuous,ht.trace,h₁⟩,
      (fun v e₀ ↦ ⟨t,ht.semi,ht.continuous,ht.trace,h₂ v e₀⟩),
      fun hi hdual ↦ ⟨t,ht.semi,ht.continuous,ht.trace,
        (polarAt_iff_indexed hm).mpr (h₃ hi hdual)⟩⟩

theorem placewise_iff_normalized
    (C : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) :
    PlacewiseAttachment Φ Y A ↔ WDAttachment Φ Y A :=
  ⟨fun h ↦ h.normalized C,WDAttachment.placewise⟩


end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end





end


-- CommonComparison
section





/-! # The common prime data in attachment, potential automorphy and ordinary lifting

The normalized attachment is recovered once from the local statements.
The primes needed for the comparison come from the existing arithmetic input.
The other two hypotheses can be stated without any choice of attachment.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 410000
namespace BUFM.PositiveBG
open SinglePlace SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD.Polar LocalWD.Polar.FinitePairs OrdinaryDual.OrdinaryPair Potential Crystalline
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
universe u
namespace Comparison
variable {d : FiniteReciprocity.{u}} {Φ : Rational.PeriodRings}
    {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {M : Rational.Models}

theorem attachment (E : Published.SupportArithmetic d)
    (H : PlacewiseAttachment Φ Y A) : WDAttachment Φ Y A :=
  H.normalized (fun K _ _ ↦ (E.split K).exact.quotients)

theorem good_primes (J : WDAttachment Φ Y A) (h : FrobeniusPotential M Y A) :
    PotentialOnSystem M J :=
  h.onSystem J

theorem ordinary (J : WDAttachment Φ Y A) (h : GoodPlaceLifting Y A) :
    LiftingOnSystem J :=
  h.onSystem J

open Published Published.CuspidalModel

theorem joint (E : Published.SupportArithmetic d)
    (l : LocalClassification Y) (hm : HeckeIndependence A) :
    (PlacewiseAttachment Φ Y A ∧ FrobeniusPotential M Y A ∧ GoodPlaceLifting Y A) ↔
      ∃ J : WDAttachment Φ Y A, PotentialOnSystem M J ∧ LiftingOnSystem J := by
  constructor
  · rintro ⟨H,b,c⟩
    exact ⟨attachment E H,good_primes _ b,ordinary _ c⟩
  · rintro ⟨J,b,c⟩
    exact ⟨J.placewise,b.goodPlaces,c.goodPlaces l hm (fun K _ _ ↦ (E.split K).exact.quotients)⟩

open Specialization.RadicalCover.Generic.Splitting.RegularDisc
theorem surface (P : Prop) (g : SectionlessSurface.{u} ∧ P) :
    AbhyankarSurface.{u} ∧ P := ⟨g.1.all,g.2⟩

theorem surface_iff (P : Prop) : SectionlessSurface.{u} ∧ P ↔ AbhyankarSurface.{u} ∧ P := by
  refine ⟨surface P, fun g ↦ ⟨?_,g.2⟩⟩
  intro R _ _ _ _ hr hd x hx _ hz V _ _ _ _ _ _ _ _
  exact g.1 R hr hd x hx hz V

end Comparison
end BUFM.PositiveBG




end
end


-- DiscFailure
section







/-! # The failure implication of Lemma 2.1 for the maximal extension
Only the three early arithmetic arguments are used here.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes
open scoped PowerSeries
open Geometry Curves
open SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open LocalWD.Infinity.Global.NormClasses Published
universe u
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 550000

theorem disc_of_field_failure (d : FiniteReciprocity.{u}) (E : SupportArithmetic d)
    (B : FiniteArtin.{u}) (h : ¬ Primes.GaloisModel.Inertial.{u,u}) :
    ∃ (p n : ℕ) (_ : Fact p.Prime), 2 ≤ n ∧ Minimal.{u,u} p n ∧
      ∃ V : Witness.{u,u} p n, V.Trivial ∧ V.Dense ∧
        (∃ z : V.K, IsPrimitiveRoot z (p^2)) ∧
        Nonempty ((ResidueField V.D.D)⟦X⟧ ≃+* V.D.D) := by
  let F := FiniteArtin.toGlobal d.every B
  let Q := LocalWD.Infinity.Global.NormClasses.allQuotients F
  have C := (arithmetic_of_norm_classes d.every
    (E.residue.kernels.framed Q).full.full.expand Q).2.fields.toGenericLaws
  exact disc_of_failure C (fun ht ↦
    h (Primes.GaloisModel.inertial_iff.mp (Boston.inertial_iff.mpr ht)))

end BUFM.PositiveBG
end



end


-- JrAutoOneParameterDerived
section


/-! # Derived intertwining on all archimedean one-parameter subgroups -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace OneParameter

namespace Line
variable (P : Line K n)

def arc (hn : 0 < n) : Arc K n where
  path := P.adjusted
  start := by rw [adjusted,P.start,neg_zero,P.root.start,map_one,one_mul]
  special t := by
    rw [adjusted,map_mul,Unitarize.det_scalar,P.root_power hn,← map_mul,
      ← P.add,add_neg_cancel,P.start,map_one]
  forward := P.adjusted_forward
  backward := P.adjusted_backward

theorem factor (hn : 0 < n) (d : Factor K n) (t : ℝ) :
    (d * (P.arc hn).path t) * Adelic.scalar n (P.root.path t) = d * P.path t := by
  change d * P.adjusted t * _ = _
  rw [adjusted,mul_assoc d,mul_assoc,← map_mul,← P.root.add,neg_add_cancel,
    P.root.start,map_one,mul_one]

def differentiates (x y : Form K n) : Prop :=
  ∀ d g, HasDerivAt (fun t ↦ (x (d * P.path t) g).down) (y d g).down 0

theorem characterize (hn : 0 < n) (x y : Form K n) :
    firstDerivative P.root (P.arc hn) x y ↔ P.differentiates x y := by
  simp only [firstDerivative,differentiates,P.factor]

end Line

def derived (X Y : IntegralSpace K n) (e : X.V ≃ₗ[Coefficient.{u}] Y.V) : Prop :=
  ∀ (P : Line K n) (x y : X.V), P.differentiates x.val y.val →
    P.differentiates (e x).val (e y).val

theorem transport {X Y : IntegralSpace K n} {e : X.V ≃ₗ[Coefficient.{u}] Y.V}
    (h : Commutes X Y e) : derived X Y e := by
  intro P x y hd
  exact (P.characterize X.positive _ _).mp
    (SplitCenter.Hilbert.full_equivariant h P.root (P.arc X.positive) x y
      ((P.characterize X.positive _ _).mpr hd))

end OneParameter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHilbertSpectrum
section


/-! # Passage from Hilbert multiplicity one to classical summands -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

open OneParameter

/-- The direct sums in (4.29) and (4.30) on the split-centre quotient,
Lemma 4.33 (3) implies (1), and Hilbert multiplicity one at fixed
unitary central character. -/
structure Spectrum (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  D : Decomposition K n
  H : Rep.Pieces (Point K n) D.I
  vectors : ∀ i, ContinuousRepresentatives (D.X i) (H.part i)
  globalization : ∀ i j, ∀ e : (D.X i).V ≃ₗ[Coefficient.{u}] (D.X j).V,
    (∀ g x, e ((D.X i).minimal.space.action g x) = (D.X j).minimal.space.action g (e x)) →
    (∀ k x, e ((D.X i).minimal.rotate k x) = (D.X j).minimal.rotate k (e x)) →
    (∀ (P : Line K n) (x : (D.X i).V), ∃ y : (D.X i).V, P.differentiates x.val y.val ∧
      P.differentiates (e x).val (e y).val) →
    (H.part i).same (H.part j)
  one : shalika H.space

theorem derivative (X : IntegralSpace K n) (P : Line K n) (x : X.V) :
    ∃ y : X.V, P.differentiates x.val y.val := by
  obtain ⟨ω,h⟩ := X.read.central
  refine ⟨lieAction X ω P.root (P.arc X.positive) x,(P.characterize X.positive _ _).mp ?_⟩
  exact derivative_formula (X:=X) (ω:=ω) h P.root (P.arc X.positive) x

theorem Spectrum.distinct (C : Spectrum K n) : C.D.distinct := by
  rintro i j ⟨e,he⟩
  apply C.H.unique i j ((C.vectors i).rank (C.H.irreducible i) C.one)
  apply C.globalization i j e he.finite he.compact
  intro P x
  obtain ⟨y,hy⟩ := derivative _ P x
  exact ⟨y,hy,OneParameter.transport he P x y hy⟩

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end
