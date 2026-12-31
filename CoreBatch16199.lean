import CoreBatch16158
import CoreBatch16166
import CoreBatch16147
import RedIKDual


-- RedIDReal
section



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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

namespace RealOrComplex
open Duality
variable {r : Bool} {s t : Emb K}

abbrev GLc.{a} (m : ℕ) := GL (Ix.{a} m) ℂ

/-- GL over ℝ or ℂ, using conjugation-fixed complex matrices for ℝ. -/
def group (r : Bool) (n : ℕ) : Subgroup (GLc.{u} n) where
  carrier := {x | r = true → GeneralLinearGroup.map (starRingEnd ℂ) x = x}
  one_mem' := fun _ ↦ map_one _
  mul_mem' {x y} hx hy h := (map_mul _ x y).trans (congrArg₂ (·*·) (hx h) (hy h))
  inv_mem' {x} hx h := (map_inv _ x).trans (congrArg Inv.inv (hx h))

/-- O(n) or U(n). -/
def compactMatrices (n : ℕ) : Subgroup (GLc.{u} n) where
  carrier := {x | Hermitian.dual x = GeneralLinearGroup.map (starRingEnd ℂ) x}
  one_mem' := (map_one _).trans (map_one _).symm
  mul_mem' {x y} hx hy := (map_mul _ x y).trans
    ((congrArg₂ (· * ·) hx hy).trans (map_mul _ x y).symm)
  inv_mem' {x} hx := (map_inv _ x).trans ((congrArg Inv.inv hx).trans (map_inv _ x).symm)

def rotations (r : Bool) (n : ℕ) : Subgroup (group.{u} r n) :=
  (compactMatrices n).comap (group r n).subtype

def upper (g : group.{u} r n) : Prop :=
  (∀ i j, j < i → g.val.val i j = 0) ∧ ∀ i, g.val.val i i = 1

def adjacent (g : group.{u} r n) : ℂ :=
  ∑ i, ∑ j, if j.down.val = i.down.val + 1 then g.val.val i j else 0

def localTrace (r : Bool) (z : ℂ) : ℂ := if r then z else z + conj z
def character (g : group.{u} r n) : ℂ :=
  Complex.exp (-(localTrace r (adjacent g) * (2 * Real.pi * Complex.I)))

def realFlag (s : Emb K) := decide (mate s = s)

theorem same_site (h : site t = site s) : t = s ∨ t = mate s := by
  have a := two t
  rw [h] at a
  rcases two s with e | e <;> rw [e] at a
  · rcases a with a|a
    · exact Or.inl a.symm
    exact Or.inr (by rw [a,Infinity.twice])
  rcases a with a|a
  · exact Or.inr a.symm
  exact Or.inl (by simpa only [Infinity.twice] using congrArg Infinity.mate a.symm)

def insert (s : Emb K) (g : group.{u} (realFlag s) n) : Adelic.Factor K n :=
  (Duality.insertAt s (g.val,1) (fun h ↦ Prod.ext
    (g.prop (decide_eq_true h)) (map_one (Units.map _)))).1

theorem insert_eval (s : Emb K) (g : group.{u} (realFlag s) n) (t : Emb K) :
    evaluate t (insert s g) =
      if t = s then g.val else if t = mate s then GeneralLinearGroup.map (starRingEnd ℂ) g.val else 1 := by
  have h : definedOver s (g.val,1) :=
    fun e ↦ Prod.ext (g.prop (decide_eq_true e)) (map_one (Units.map _))
  have he := congrArg Prod.fst (insert_at s (g.val,1) h t)
  unfold Duality.extend at he
  split_ifs at he ⊢ <;> exact he

theorem insert_on (s : Emb K) (g : group.{u} (realFlag s) n) : On {site s} (insert s g) := by
  apply LocalArch.same
  intro t
  rw [eval_slot]
  by_cases e : site t = site s
  · rw [if_pos (show site t ∈ ({site s} : Set (InfinitePlace K)) from e)]
  rw [if_neg (show site t ∉ ({site s} : Set (InfinitePlace K)) from e)]
  have ht : t ≠ s := fun h ↦ e (by rw [h])
  have hu : t ≠ mate s := fun h ↦ e (by rw [h,site_mate])
  rw [insert_eval,if_neg ht,if_neg hu]

end RealOrComplex

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIDEnter
section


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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

namespace RealOrComplex
open Duality
variable {r : Bool} {s t : Emb K}

theorem eval_conj (x : Adelic.Factor K n) (s : Emb K) :
    evaluate (mate s) x = GeneralLinearGroup.map (starRingEnd ℂ) (evaluate s x) :=
  Units.ext (Matrix.ext fun i j ↦ (x.val i j).prop s)

theorem eval_outside (x : atGroup v n) (t : Emb K) (h : site t ≠ v) :
    evaluate t x.val = 1 := by
  have e : slot {v} x.val = x.val := x.prop
  exact (congrArg (evaluate t) e.symm).trans
    ((eval_slot {v} x.val t).trans (if_neg (show site t ∉ ({v} : Set (InfinitePlace K)) from h)))

def atSite (s : Emb K) (n : ℕ) : atGroup (site s) n →* group (realFlag s) n :=
  ((evaluate s).comp (atGroup (site s) n).subtype).codRestrict _ (by
    intro x
    have h (e : mate s = s) : GeneralLinearGroup.map (starRingEnd ℂ) (evaluate s x.val) =
        evaluate s x.val := by rw [← eval_conj,e]
    exact fun e ↦ h (of_decide_eq_true e))

theorem site_injective (s : Emb K) (n : ℕ) : Function.Injective (atSite s n) := by
  intro a b h
  have e : evaluate s a.val = evaluate s b.val := congrArg Subtype.val h
  apply Subtype.ext
  apply LocalArch.same
  intro t
  by_cases h' : site t = site s
  · rcases same_site h' with h|h
    · rwa [h]
    rw [h,eval_conj,eval_conj,e]
  rw [eval_outside _ _ h',eval_outside _ _ h']

def enter (s : Emb K) (n : ℕ) : group (realFlag s) n →* atGroup (site s) n where
  toFun g := ⟨insert s g,insert_on s g⟩
  map_one' := by
    apply site_injective s n
    rw [map_one]
    apply Subtype.ext
    change evaluate s (insert s 1) = 1
    rw [insert_eval,if_pos rfl]
    rfl
  map_mul' x y := by
    apply site_injective s n
    rw [map_mul]
    apply Subtype.ext
    change evaluate s (insert s (x*y)) = evaluate s (insert s x) * evaluate s (insert s y)
    simp only [insert_eval,if_true,Subgroup.coe_mul]

theorem enter_right (s : Emb K) (x : group (realFlag s) n) :
    atSite s n (enter s n x) = x := by
  apply Subtype.ext
  change evaluate s (insert s x) = x.val
  rw [insert_eval,if_pos rfl]

theorem enter_left (s : Emb K) (x : atGroup (site s) n) :
    enter s n (atSite s n x) = x := site_injective _ _ (enter_right s _)

theorem enter_eval (s : Emb K) (n : ℕ) (x : group (realFlag s) n) (t : Emb K) :
    evaluate t (enter s n x).val =
    if t = s then x.val else if t = mate s then GeneralLinearGroup.map (starRingEnd ℂ) x.val else 1 :=
  insert_eval _ _ _

theorem enter_entry (s : Emb K) (n : ℕ) (x : group (realFlag s) n)
    (i j : Ix.{u} n) (t : Emb K) :
    ((enter s n x).val.val i j).val t = if t = s then x.val.val i j else
      if t = mate s then conj (x.val.val i j) else (1 : GLc.{u} n).val i j := by
  have h := congrArg (fun a ↦ a.val i j) (enter_eval s n x t)
  split_ifs at h ⊢ <;> exact h

theorem enter_continuous (s : Emb K) (n : ℕ) : Continuous (enter s n) := by
  have h : Continuous (fun x ↦ (enter s n x).val.val) := by
    apply continuous_matrix
    intro i j
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro t
    have he : Continuous (fun x : group (realFlag s) n ↦ x.val.val i j) :=
      (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
    simp only [Function.comp_apply,enter_entry]
    by_cases a : t = s
    · simp only [if_pos a];exact he
    by_cases b : t = mate s
    · simp only [if_neg a,if_pos b]; exact Complex.continuous_conj.comp he
    simp only [if_neg a,if_neg b];exact continuous_const
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  refine ⟨h,?_⟩
  have hi := h.comp continuous_inv
  simpa only [Function.comp_def,map_inv,Subgroup.coe_inv] using hi

theorem site_continuous (s : Emb K) (n : ℕ) : Continuous (atSite s n) := by
  have h : Continuous (fun x ↦ (atSite s n x).val.val) := by
    apply continuous_matrix
    intro i j
    have he : Continuous (fun x : atGroup (site s) n ↦ x.val.val i j) :=
      (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
    exact (continuous_apply s).comp (continuous_subtype_val.comp he)
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  refine ⟨h,?_⟩
  have hi := h.comp continuous_inv
  simpa only [Function.comp_def,map_inv,Subgroup.coe_inv] using hi

end RealOrComplex

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIDCompact
section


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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

namespace RealOrComplex
open Duality
variable {r : Bool} {s t : Emb K}

theorem compact_iff (x : GLc.{u} n) :
    x ∈ compactMatrices n ↔ ∀ i j, (x⁻¹).val j i = conj (x.val i j) := by
  constructor
  · intro h i j
    exact congrArg (fun g : GLc.{u} n ↦ g.val i j)
      (show Hermitian.dual x = GeneralLinearGroup.map (starRingEnd ℂ) x from h)
  exact fun h ↦ Units.ext (Matrix.ext h)

theorem compact_conj {x : GLc.{u} n} (h : x ∈ compactMatrices n) :
    GeneralLinearGroup.map (starRingEnd ℂ) x ∈ compactMatrices n := by
  rw [compact_iff]
  intro i j
  rw [← map_inv]
  exact congrArg (starRingEnd ℂ) ((compact_iff x).mp h i j)

theorem at_compact_iff (x : atGroup (site s) n) :
    x.val ∈ Adelic.unitary K n ↔ (atSite s n x).val ∈ compactMatrices n := by
  rw [unitary_iff]
  change _ ↔ evaluate s x.val ∈ compactMatrices n
  constructor
  · intro h
    rw [compact_iff]
    intro i j
    rw [← map_inv]
    exact (h s i j).trans ((x.val.val i j).prop s)
  intro h t i j
  have hm : evaluate t x.val ∈ compactMatrices n := by
    by_cases h' : site t = site s
    · rcases same_site h' with e | e
      · exact e.symm ▸ h
      rw [e,eval_conj]
      exact compact_conj h
    rw [eval_outside _ _ h']
    exact (compactMatrices n).one_mem
  have he := (compact_iff _).mp hm i j
  rw [← map_inv] at he
  exact he.trans ((x.val.val i j).prop t).symm

def enterK (s : Emb K) (n : ℕ) : rotations (realFlag s) n →* atCompact (site s) n where
  toFun k := ⟨⟨(enter s n k.val).val, (at_compact_iff (enter s n k.val)).mpr
    (by rw [enter_right];exact k.prop)⟩,(enter s n k.val).prop⟩
  map_one' := Subtype.ext (Subtype.ext (congrArg (fun y : atGroup (site s) n ↦ y.val) (map_one (enter s n))))
  map_mul' a b := Subtype.ext (Subtype.ext
    (congrArg (fun y : atGroup (site s) n ↦ y.val) (map_mul (enter s n) a.val b.val)))

theorem enterK_onto (s : Emb K) (n : ℕ) : Function.Surjective (enterK s n) := by
  intro k
  let x := includeCompact (site s) n k
  have h : atSite s n x ∈ rotations (realFlag s) n :=
    (at_compact_iff x).mp k.val.prop
  exact ⟨⟨atSite s n x,h⟩,Subtype.ext (Subtype.ext
    (congrArg (fun y : atGroup (site s) n ↦ y.val) (enter_left s x)))⟩

def readK (s : Emb K) (n : ℕ) : atCompact (site s) n →* rotations (realFlag s) n :=
  ((atSite s n).comp (includeCompact (site s) n)).codRestrict _
    (fun k ↦ (at_compact_iff _).mp k.val.prop)

theorem enterK_left (s : Emb K) (k : atCompact (site s) n) :
    enterK s n (readK s n k) = k :=
  Subtype.ext (Subtype.ext (congrArg (fun y : atGroup (site s) n ↦ y.val) (enter_left _ (includeCompact _ _ k))))

theorem enterK_right (s : Emb K) (k : rotations (realFlag s) n) :
    readK s n (enterK s n k) = k := Subtype.ext (enter_right _ k.val)

theorem enterK_commutes (s : Emb K) (n : ℕ) :
    (enter s n).comp (rotations (realFlag s) n).subtype =
      (includeCompact (site s) n).comp (enterK s n) := rfl

end RealOrComplex

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIDFlow
section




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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

namespace RealOrComplex
open Duality
variable {r : Bool} {s t : Emb K}

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : LocalModule (site s) n V} {θ : atCenter (site s) n →* ℂˣ}
    {i : V →ₗ[Coefficient.{u}] LocalPairSpace (site s) n}

structure DerivedPath (p : ℝ → group.{u} r n) : Prop where
  start : p 0 = 1
  add : ∀ t a, p (t+a) = p t * p a
  special : ∀ t, GeneralLinearGroup.det (p t).val = 1
  smooth : ∀ j k, DifferentiableAt ℝ (fun t ↦ (p t).val.val j k) 0

theorem path_det (s : Emb K) {g : group.{u} (realFlag s) n}
    (h : GeneralLinearGroup.det g.val = 1) :
    GeneralLinearGroup.det (enter s n g).val = 1 := by
  apply Units.ext
  apply Subtype.ext
  funext t
  change evalAt t (enter s n g).val.val.det = 1
  rw [RingHom.map_det]
  change (evaluate t (enter s n g).val).val.det = 1
  rw [enter_eval]
  have he : g.val.val.det = 1 := congrArg Units.val h
  split
  · exact he
  split
  · change ((starRingEnd ℂ).mapMatrix g.val.val).det = 1
    rw [← RingHom.map_det,he,map_one]
  exact det_one

theorem derivedSmooth {p : ℝ → group.{u} (realFlag s) n} (h : DerivedPath p) :
    SmoothEntry (fun t ↦ (enter s n (p t)).val) := by
  intro z j k
  simp only [enter_entry]
  by_cases e : z = s
  · simp only [if_pos e];exact h.smooth _ _
  by_cases a : z = mate s
  · simp only [if_neg e,if_pos a]
    exact Complex.conjCLE.differentiable.differentiableAt.comp _ (h.smooth _ _)
  simp only [if_neg e,if_neg a]
  exact differentiableAt_const _

def derivedFlow (s : Emb K) (p : ℝ → group.{u} (realFlag s) n) (h : DerivedPath p) :
    atFlow (site s) n := by
  let q := fun t ↦ (enter s n (p t)).val
  have hs : q 0 = 1 := by simp [q,h.start]
  have he (t u : ℝ) : q (t+u) = q t * q u := by simp [q,h.add]
  have hi (t : ℝ) : (q t)⁻¹ = q (-t) :=
    inv_eq_of_mul_eq_one_right (by rw [← he,add_neg_cancel,hs])
  have hd : SmoothEntry q := derivedSmooth h
  have hd' : SmoothEntry (fun t ↦ (q t)⁻¹) := by
    intro z j k
    simp only [hi]
    have he' : DifferentiableAt ℝ (fun t ↦ ((q t).val j k).val z) (-(0:ℝ)) := by
      rw [neg_zero];exact hd z j k
    exact he'.comp (0:ℝ) (differentiableAt_id.neg)
  exact ⟨⟨⟨q,hs,fun t ↦ path_det s (h.special t),hd,hd'⟩,he⟩,
    fun t ↦ (enter s n (p t)).prop⟩

theorem viewFlow (s : Emb K) (q : atFlow (site s) n) :
    DerivedPath (fun t ↦ atSite s n (pathAt q t)) where
  start := by rw [path_zero,map_one]
  add t a := by rw [path_add,map_mul]
  special t := by
    apply Units.ext
    change ((evalAt s).mapMatrix (q.val.path t).val).det = 1
    rw [← RingHom.map_det,show (q.val.path t).val.det = 1 from
      congrArg Units.val (q.val.special t),map_one]
  smooth j k := q.val.forward s j k

end RealOrComplex

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIDScalar
section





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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

namespace RealOrComplex
open Duality
variable {r : Bool} {s t : Emb K}

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : LocalModule (site s) n V} {θ : atCenter (site s) n →* ℂˣ}
    {i : V →ₗ[Coefficient.{u}] LocalPairSpace (site s) n}

theorem enter_scalar (s : Emb K) (z : torus (realFlag s)) (g : group.{u} (realFlag s) n)
    (hz : g.val.val = Matrix.scalar (Ix.{u} n) z.val.val) :
    ∃ a : atCenter (site s) n, enter s n g = centerAt a := by
  let a := (insertAt s (insertScalar s z) (scalar_over s z)).2
  have he (t : Emb K) :
      a.val.val t = if t = s then z.val.val else if t = mate s then conj z.val.val else 1 := by
    have h := congrArg Units.val (scalar_entries s t z)
    split_ifs at h ⊢ <;> exact h
  have eq : (enter s n g).val = Adelic.scalar n a := by
    apply Units.ext
    apply Matrix.ext
    intro j k
    apply Subtype.ext
    funext t
    change ((enter s n g).val.val j k).val t =
      ((Matrix.scalar (Ix.{u} n) a.val) j k).val t
    rw [enter_entry,hz,Matrix.scalar_apply,Matrix.scalar_apply,
      Matrix.diagonal_apply,Matrix.diagonal_apply]
    change _ = ((if j = k then a.val else 0 : realRing K)).val t
    by_cases e : j = k
    · subst k
      rw [if_pos rfl,if_pos rfl,he]
      have h : (1 : GLc.{u} n).val j j = 1 := Matrix.one_apply_eq _
      simp [h]
    rw [if_neg e,if_neg e]
    have h : (1 : GLc.{u} n).val j k = 0 := Matrix.one_apply_ne e
    simp [h]
  have ha : Adelic.scalar n a ∈ atGroup (site s) n := eq ▸ (enter s n g).prop
  exact ⟨⟨a,ha⟩,Subtype.ext eq⟩

end RealOrComplex

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIDCharacter
section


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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

namespace RealOrComplex
open Duality
variable {r : Bool} {s t : Emb K}

theorem enter_upper (s : Emb K) {g : group.{u} (realFlag s) n} (hg : upper g) :
    atUpper (enter s n g) := by
  constructor
  · intro i j h
    apply Subtype.ext
    funext t
    rw [enter_entry,hg.1 _ _ h]
    have e : (1 : GLc.{u} n).val i j = 0 := Matrix.one_apply_ne (ne_of_gt h)
    simp [e]
  intro i
  apply Subtype.ext
  funext t
  rw [enter_entry,hg.2 i]
  have e : (1 : GLc.{u} n).val i i = 1 := Matrix.one_apply_eq _
  simp [e]

theorem adjacent_at (x : Adelic.Factor K n) (s : Emb K) :
    evalAt s (simpleSum x) =
      ∑ i, ∑ j, if j.down.val = i.down.val + 1 then (evaluate s x).val i j else 0 := by
  unfold simpleSum
  simp only [map_sum,apply_ite (evalAt s),map_zero]
  rfl

theorem enter_trace (s : Emb K) (g : group.{u} (realFlag s) n) :
    ∑ t : Emb K, evalAt t (simpleSum (enter s n g).val) =
      localTrace (realFlag s) (adjacent g) := by
  have he (t : Emb K) :
      evalAt t (simpleSum (enter s n g).val) = if t = s then adjacent g
        else if t = mate s then conj (adjacent g) else 0 := by
    by_cases a : t = s
    · rw [if_pos a,adjacent_at,enter_eval,if_pos a]
      rfl
    by_cases b : t = mate s
    · rw [if_neg a,if_pos b,adjacent_at,enter_eval,if_neg a,if_pos b]
      unfold adjacent
      simp only [map_sum,apply_ite (starRingEnd ℂ),map_zero]
      rfl
    have h : site t ≠ site s := fun e ↦ (same_site e).elim a b
    rw [if_neg a,if_neg b,adjacent_at,eval_outside _ _ h]
    have hh := adjacent_at (1 : Adelic.Factor K n) t
    rw [simpleSum_one,map_zero,map_one] at hh
    exact hh.symm
  simp_rw [he]
  by_cases e : mate s = s
  · rw [Finset.sum_eq_single s]
    · simp [e,realFlag,localTrace]
    · intro t _ ht
      simp [e,ht]
    simp
  have eq (t : Emb K) :
      (if t = s then adjacent g else if t = mate s then conj (adjacent g) else 0) =
      (if t = s then adjacent g else 0) + if t = mate s then conj (adjacent g) else 0 := by
    by_cases h : t = s
    · simp [h,Ne.symm e]
    simp [h]
  simp_rw [eq,Finset.sum_add_distrib]
  simp [realFlag,e,localTrace]

theorem enter_character (s : Emb K) (g : group.{u} (realFlag s) n) :
    atWhittaker (enter s n g) = character g := by
  change TracePhase.infinite (K:=K) evalAt (simpleSum (enter s n g).val) = _
  rw [TracePhase.infinite,enter_trace]
  rfl

end RealOrComplex

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIDStandard
section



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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

namespace RealOrComplex
open Duality
variable {r : Bool} {s t : Emb K}

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : LocalModule (site s) n V} {θ : atCenter (site s) n →* ℂˣ}
    {i : V →ₗ[Coefficient.{u}] LocalPairSpace (site s) n}

abbrev BoundedPair (r : Bool) (n : ℕ) := Analytic.BSpace (group.{u} r n)

structure ModuleTest (r : Bool) (n : ℕ) (V : Type u)
    [AddCommGroup V] [Module Coefficient.{u} V] where
  compact : rotations.{u} r n →* Module.End Coefficient.{u} V
  infinitesimal : ∀ p : ℝ → group.{u} r n, DerivedPath p → Module.End Coefficient.{u} V
  finite : ∀ x, ∃ D : Submodule Coefficient.{u} V, FiniteDimensional Coefficient.{u} D ∧
    ∀ k, compact k x ∈ D
  types : ∀ D : Submodule Coefficient.{u} V, ∀ hD : SimplePart compact D,
    FiniteDimensional Coefficient.{u} D → finiteMultiplicity hD.2.1 ⊤
  simple : ∀ D : Submodule Coefficient.{u} V, Preserved compact D →
    (∀ p hp, ∀ x ∈ D, infinitesimal p hp x ∈ D) → D = ⊥ ∨ D = ⊤

structure SmoothBounded (B : ModuleTest r n V) (j : V →ₗ[Coefficient.{u}] BoundedPair r n) : Prop where
  injective : Function.Injective j
  smooth : ∀ x (m : ℕ) (p : (Fin m → ℝ) → group.{u} r n),
    (∀ a b, ContDiff ℝ ∞ (fun t ↦ (p t).val.val a b)) →
    (∀ a b, ContDiff ℝ ∞ (fun t ↦ ((p t).val)⁻¹.val a b)) →
    ContDiff ℝ ∞ (fun t ↦ j x (p t))
  central : ∀ (z : torus r) (g : group.{u} r n),
    g.val.val = Matrix.scalar (Ix.{u} n) z.val.val → ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ x, Analytic.shift _ g (j x) = c • j x
  compact : ∀ k x, j (B.compact k x) = Analytic.shift _ k.val (j x)
  infinitesimal : ∀ p hp x, HasDerivAt (fun t ↦ Analytic.shift _ (p t) (j x))
    (j (B.infinitesimal p hp x)) 0

theorem flow_inverse (s : Emb K) (q : atFlow (site s) n) :
    derivedFlow s _ (viewFlow s q) = q := by
  have he : (derivedFlow s _ (viewFlow s q)).val.path = q.val.path := by
    funext t
    exact congrArg (fun z : atGroup (site s) n ↦ z.val) (enter_left s (pathAt q t))
  have hu {a b : Flow K n} (e : a.path = b.path) : a = b := by
    rcases a with ⟨⟨p,h,h₁,h₂,h₃⟩,h₄⟩
    rcases b with ⟨⟨q,h',h₁',h₂',h₃'⟩,h₄'⟩
    change p = q at e
    subst q
    rfl
  exact Subtype.ext (hu he)

theorem transfer_admission (ha : B.Admissible) :
    ∀ D : Submodule Coefficient.{u} V, ∀ hD : SimplePart (B.compact.comp (enterK s n)) D,
    FiniteDimensional Coefficient.{u} D → finiteMultiplicity hD.2.1 ⊤ := by
  intro D hD hf
  have hs : SimplePart B.compact D := by
    refine ⟨hD.1,?_,fun U hu hp ↦ hD.2.2 _ hu (fun k ↦ hp _)⟩
    intro j
    obtain ⟨k,rfl⟩ := enterK_onto s n j
    exact hD.2.1 k
  haveI : FiniteDimensional Coefficient.{u} (homs hs.2.1 ⊤) := ha _ hs hf
  have hle : homs hD.2.1 ⊤ ≤ homs hs.2.1 ⊤ := by
    intro f hf'
    refine ⟨fun k z ↦ ?_,hf'.2⟩
    obtain ⟨a,rfl⟩ := enterK_onto s n k
    exact hf'.1 a z
  exact Submodule.finiteDimensional_of_le hle

def moduleAt (ha : B.Admissible) : ModuleTest (realFlag s) n V where
  compact := B.compact.comp (enterK s n)
  infinitesimal p hp := B.infinitesimal (derivedFlow s p hp)
  finite x := by
    obtain ⟨D,hD,h⟩ := B.finite x
    exact ⟨D,hD,fun k ↦ h _⟩
  types := transfer_admission ha
  simple := by
    intro D hk hd
    refine B.simple D ?_ ?_
    · intro k
      obtain ⟨j,rfl⟩ := enterK_onto s n k
      exact hk j
    intro q x hx
    have h := hd _ (viewFlow s q) x hx
    rwa [flow_inverse] at h

end RealOrComplex

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIDReframe
section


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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

namespace RealOrComplex
open Duality
variable {r : Bool} {s t : Emb K}

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : LocalModule (site s) n V} {θ : atCenter (site s) n →* ℂˣ}
    {i : V →ₗ[Coefficient.{u}] LocalPairSpace (site s) n}

def reframe (s : Emb K) (n : ℕ) :
    LocalPairSpace (site s) n →L[ℝ] BoundedPair (realFlag s) n where
  toFun := Analytic.reindex (enter s n) (enter_continuous s n)
  map_add' := fun _ _ ↦ map_add _ _ _
  map_smul' := fun _ _ ↦ BoundedContinuousFunction.ext (fun _ ↦ rfl)
  cont := (Analytic.reindex _ (enter_continuous s n)).continuous

def reframeMap (i : V →ₗ[Coefficient.{u}] LocalPairSpace (site s) n) :
    V →ₗ[Coefficient.{u}] BoundedPair (realFlag s) n :=
  (Analytic.reindex (enter s n) (enter_continuous s n)).toLinearMap.comp i

theorem smooth_enter (s : Emb K) {m : ℕ} {p : (Fin m → ℝ) → group.{u} (realFlag s) n}
    (h : ∀ a b, ContDiff ℝ ∞ (fun t ↦ (p t).val.val a b)) :
    ∀ a b z, ContDiff ℝ ∞ (fun t ↦ ((enter s n (p t)).val.val a b).val z) := by
  intro a b z
  simp only [enter_entry]
  by_cases e : z = s
  · simp only [if_pos e];exact h _ _
  by_cases e' : z = mate s
  · simp only [if_neg e,if_pos e']
    exact Complex.conjCLE.contDiff.comp (h _ _)
  simp only [if_neg e,if_neg e'];exact contDiff_const

theorem reframe_smooth (ha : B.Admissible) (hθ : ∀ z, ‖(θ z).val‖ = 1)
    (hi : Function.Injective i) (h : SmoothPair B θ i) :
    SmoothBounded (moduleAt ha) (reframeMap i) where
  injective := (Analytic.reindex_injective (enter_continuous s n)
    (fun x ↦ ⟨_,enter_left s x⟩)).comp hi
  smooth x m p hp hi' := by
    apply h.smooth x m (fun t ↦ enter s n (p t)) (smooth_enter _ hp)
    have he := smooth_enter s (p:=fun t ↦ (p t)⁻¹) hi'
    simpa only [map_inv,Subgroup.coe_inv] using he
  central z g hg := by
    obtain ⟨a,he⟩ := enter_scalar s z g hg
    refine ⟨_,hθ a, fun x ↦ ?_⟩
    change Analytic.shift _ g (Analytic.reindex (enter s n) (enter_continuous s n) (i x)) = _
    rw [← Analytic.reindex_shift,he,h.central]
    exact BoundedContinuousFunction.ext (fun _ ↦ rfl)
  compact k x := by
    change Analytic.reindex _ (enter_continuous s n) (i (B.compact (enterK s n k) x)) = _
    rw [h.compact]
    exact Analytic.reindex_shift _ _ (i x) k.val
  infinitesimal p hp x := by
    let q := derivedFlow s p hp
    have hd := (reframe s n).hasFDerivAt.comp_hasDerivAt 0 (h.infinitesimal q x)
    apply hd.congr_of_eventuallyEq
    filter_upwards with t
    exact (Analytic.reindex_shift _ (enter_continuous s n) (i x) (p t)).symm

end RealOrComplex

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIKUse
section



/-! # The finite-place multiplicity input from inverse-transpose duality -/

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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {ω : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open BUFM.Jacquet.Whittaker.GK LocalLanglands.SmoothDual

theorem additive_test (v : Place K) :
    GK.Character (fun x : (panel v).F ↦ (psiAt v (Multiplicative.ofAdd x)).val) where
  add x y := congrArg Units.val (map_mul (psiAt v) (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))
  zero := congrArg Units.val (map_one (psiAt v))
  nontrivial := by
    by_contra! h
    apply psiAt_nontrivial v
    exact MonoidHom.ext fun x ↦ Units.ext (h (Multiplicative.toAdd x))

theorem finiteUniqueness (hG : GelfandKazhdan.{u}) : FiniteUniqueness.{u} := by
  intro F _ _ m hm v V hV f h hf hh hn
  letI : Nonempty (Ix.{u} m) := ⟨⟨⟨0,by omega⟩⟩⟩
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI := (placeTopology v).sep
  letI := (placeTopology v).nonarch_gl (Ix.{u} m)
  obtain ⟨B⟩ := whittaker_pairing hG V hV
  have hu := whittaker_irreducible V hV
  have he : ∀ᶠ x in 𝓝 (0 : (panel v).F), (psiAt v (Multiplicative.ofAdd x)).val = 1 :=
    (psiAt_open v).mono fun x h ↦ congrArg Units.val h
  obtain ⟨U,hs,ht⟩ := (additive_test v).realize he (panel v).integral (panel v).nonzero
    (Local.clear (panel_factors v)) ((placeTopology v).upper_compact (Ix.{u} m))
    (K:=(panel v).hyp (Ix.{u} m)) ((placeTopology v).compact_gl (Ix.{u} m))
    ((placeTopology v).open_gl (Ix.{u} m)).isOpen_range
  exact B.uniqueness hu ht (fun j a ha ↦ hf a (UnitUpper.below (hs j ha))
    (UnitUpper.diagonal (hs j ha))) (fun j a ha ↦ hh a (UnitUpper.below (hs j ha))
    (UnitUpper.diagonal (hs j ha))) hn

/-- Use only the higher characters and their spectral laws. Inverse-transpose
duality is already a component of the transfer package. -/
theorem from_duality (hG : GelfandKazhdan.{u}) (A : InfiniteUniqueness.{u})
    (rs : RankinSelberg.{u}) {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) :
    MatrixIndependence.{u} :=
  ⟨Shalika.multiplicity (shalika (finiteUniqueness hG) A)
      U.arithmetic.proper.simple.scalar.spectral.laws.full.full.full.full.unitary,
    JacquetShalika.matrices rs.independence⟩


end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker.finiteUniqueness
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker.from_duality


end


-- RedIAUse
section



/-! # Global matrix independence from local Whittaker uniqueness at one
Archimedean place, finite duality and pairwise Rankin–Selberg facts -/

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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {ω : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalLanglands.SmoothDual

theorem from_local (hG : GelfandKazhdan.{u}) (A : SinglePlaceUniqueness.{u})
    (rs : RankinSelberg.{u}) {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) :
    MatrixIndependence.{u} :=
  from_duality hG (infinite_of_single A) rs U

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker.from_local


end


-- RedIBUse
section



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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

variable {D : Submodule Coefficient.{u} X.V}

variable {d : Adelic.Factor K n} {x : X.V}

/-- Single-place uniqueness only for admissible modules. Each compact type
in the simple module has finite multiplicity. -/
def AdmissibleUniqueness.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] (v : InfinitePlace F) {m : ℕ}, 1 < m →
    ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
      (D : LocalModule v m V), D.Admissible → ∀ (θ : atCenter v m →* ℂˣ), (∀ a, ‖(θ a).val‖ = 1) →
    ∀ W T : atGroup v m → V →ₗ[Coefficient.{a}] Coefficient.{a},
      LocalModel D θ W → LocalModel D θ T → T ≠ 0 →
      ∃ c : Coefficient.{a}, W = c • T

theorem admissible_proportional_at (A : AdmissibleUniqueness.{u}) (hn : 1 < n)
    (hη : ∀ z, ‖(η₀ z).val‖ = 1) (ha : Admissibility X.minimal)
    (hW : BoundedModel X η₀ S W) (hT : BoundedModel X η₀ S T)
    (ht : T d x ≠ 0) (hD : AtInfinity.Simple (factorOps X v) D) (hx : x ∈ D)
    {a : Adelic.Factor K n} (h : On {v}ᶜ a) :
    ∃ c : Coefficient.{u}, ∀ g, On {v} g → W (a*g) x = c * T (slot {v}ᶜ d * g) x := by
  have h0 : slice v T D (slot {v}ᶜ d) ≠ 0 := by
    intro e
    have he := congrArg (fun f : atGroup v n → D →ₗ[Coefficient.{u}] Coefficient.{u} ↦
      f ⟨slot {v} d,slot_on _ _⟩ ⟨x,hx⟩) e
    change T (slot {v}ᶜ d * slot {v} d) x = 0 at he
    rw [outside_first] at he
    exact ht he
  obtain ⟨c,hc⟩ := A v hn (localModule ha hD) (admissible_restriction ha hD) (centerCharacter v n η₀)
    (fun b ↦ hη _) _ _ (local_model ha hD hW h) (local_model ha hD hT (slot_on _ d)) h0
  refine ⟨c, fun g hg ↦ ?_⟩
  exact congrArg (fun f : atGroup v n → D →ₗ[Coefficient.{u}] Coefficient.{u} ↦
    f ⟨g,hg⟩ ⟨x,hx⟩) hc

theorem admissible_scalar_on_vector (A : AdmissibleUniqueness.{u}) (hn : 1 < n)
    (hη : ∀ z, ‖(η₀ z).val‖ = 1) (ha : Admissibility X.minimal)
    (hW : BoundedModel X η₀ S W) (hT : BoundedModel X η₀ S T)
    (ht : T d x ≠ 0) (hx : x ∈ pureVectors X) :
    ∃ c : Coefficient.{u}, ∀ b, W b x = c * T b x := by
  let c : Coefficient.{u} := W d x / T d x
  refine ⟨c,slots_induction d (fun b ↦ W b x = c * T b x) (div_mul_cancel₀ _ ht).symm ?_⟩
  intro v a ha' h g hg
  obtain ⟨D,hD,hx'⟩ := (hx v).resolve_left (by intro he;apply ht;rw [he,map_zero])
  obtain ⟨α,hα⟩ := admissible_proportional_at A hn hη ha hW hT ht hD hx' ha'
  obtain ⟨β,hβ⟩ := admissible_proportional_at A hn hη ha hT hT ht hD hx' ha'
  have e : α = c * β := by
    rw [hα _ (slot_on _ _),hβ _ (slot_on _ _),outside_first,← mul_assoc] at h
    exact mul_right_cancel₀ ht h
  rw [hα _ hg,hβ _ hg,e,mul_assoc]

theorem infinite_of_admissible (A : AdmissibleUniqueness.{u}) : InfiniteUniqueness.{u} := by
  intro F _ _ m hn X η hη h S hS W T hW hT ht
  obtain ⟨x,hx,d,hd⟩ := detect_pure h.character h.admissible T ht
  obtain ⟨c,hc⟩ := admissible_scalar_on_vector A hn hη h.admissible hW hT hd hx
  have he : S ≤ equalSpace W T c := by
    intro z hz b
    rw [hW.descend b z hz,hT.descend b z hz,mul_zero]
  have hh : equalSpace W T c ≠ S := by
    intro e
    exact hd (hT.descend d x (e ▸ (show x ∈ equalSpace W T c from hc)))
  have hall := (hS.2.2 _ he (stable_equal h hW hT c)).resolve_left hh
  refine ⟨c,?_⟩
  funext b
  apply LinearMap.ext
  intro z
  exact (show z ∈ equalSpace W T c from by rw [hall];exact Submodule.mem_top) b

open LocalLanglands.SmoothDual

theorem from_admissible (hG : GelfandKazhdan.{u}) (A : AdmissibleUniqueness.{u})
    (rs : RankinSelberg.{u}) {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) :
    MatrixIndependence.{u} :=
  from_duality hG (infinite_of_admissible A) rs U

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker.from_admissible


end
