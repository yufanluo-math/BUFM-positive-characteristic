import CoreBatch19136
import CoreBatch10929
import CoreBatch16128


-- KMPrimitive
section



/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 850000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}

theorem all_fixed (hX : Admissibility X.discrete.toMinimal)
    (h : (functions X).hecke v z) {x : X.V}
    (hx : ∀ k : (panel v).hyp (Ix.{u} n), (functions X).localAt v k.val x = x)
    (j : ℕ) (hj : 0 < j) (hn : j ≤ Fintype.card (Ix.{u} n)) :
    ∃ (D : Isobaric.Chamber.Places (Ix.{u} n) j) (T : Type u) (_ : Fintype T)
      (R : OrdinaryReps ((panel v).hyp (Ix.{u} n)) (step (panel v) D.val) T),
      (∑ y, (functions X).localAt v (R.line y)) x = complexLift.{u} (normalizedValue v z j) • x := by
  obtain ⟨V,hV,hc⟩ := Space.local_part hX.model.simple hX.model.finite v
  have hs : Realizes (v:=v) (functions X) V :=
    Space.separates hX.model.simple hV hc
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI : IsAlgClosed (ULift.{u} ℂ) := LocalWD.copyClosed
  letI : CharZero (ULift.{u} ℂ) := (complexLift.{u}).symm.toRingHom.charZero
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,X.positive⟩⟩⟩
  have hi : Panel.FullLevel.HasVector (A:=panel v) V.r := by
    obtain ⟨x,hx,hk,_⟩ := h.lower hs
    exact ⟨x,hx,fun g hg ↦ hk ⟨g,Panel.Place.include_ordinary hg⟩⟩
  obtain ⟨ξ,hξ,⟨a⟩⟩ := Panel.Frame.Spherical.of_iwahori
    (UpperPoints.atPrime v (Ix.{u} n) 1) V.r (panelVal v)
    (ComplexRoots.root (complexLift.{u}).toRingHom v).ne_zero
    ((placeTopology v).compact_gl _) ((placeTopology v).unit_open (panelVal v))
    hV hi
  have hq : (ComplexRoots.root complexLift.{u}.toRingHom v).val ^ 2 =
      (Fintype.card (panel v).K : ULift.{u} ℂ) := by rw [ComplexRoots.square,PlaceRing.size]
  obtain ⟨y,hy,hk,he⟩ := h.lower hs
  obtain ⟨D,T,t,R,hR⟩ := he j hj hn
  have ce := smul_left_injective _ hy (hR.symm.trans (on_embedding a hξ hq R hk))
  refine ⟨D,T,t,R,?_⟩
  rw [←complex_value,ce]
  obtain ⟨A⟩ := hs
  by_contra hn'
  obtain ⟨q,hq',heq⟩ := A.separate (sub_ne_zero.mpr hn')
  have eq := on_embedding a hξ hq R (v:=q x) (fun k ↦ by rw [←heq,hx])
  apply hq'
  rw [map_sub,map_smul,LinearMap.sum_apply,map_sum]
  simp only [heq,←LinearMap.sum_apply,eq,sub_self]


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 480000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}

abbrev Functional (X : ClassicalSpace K n) := X.V →ₗ[Coefficient.{u}] Coefficient.{u}

def Fixed (X : ClassicalSpace K n) (v : Place K) (x : X.V) : Prop :=
  ∀ k : (panel v).hyp (Ix.{u} n), (functions X).localAt v k.val x = x

def period (X : ClassicalSpace K n) (v : Place K) (L : Functional X) (x : X.V)
    (g : LocalGL n v) : ℂ :=
  complexLift.{u}.symm (L ((functions X).localAt v g x)) / complexLift.{u}.symm (L x)

lemma period_equations (hX : Admissibility X.discrete.toMinimal) (h : (functions X).hecke v z)
    (L : Functional X) {x : X.V} (hx : Fixed X v x) :
    Equations (panel v) (sqrtNorm v) z (period X v L x) := by
  intro j hj hn
  obtain ⟨D,T,t,R,he⟩ := all_fixed hX h hx j hj hn
  refine ⟨D,T,t,R,fun g ↦ ?_⟩
  have e := congrArg (fun y ↦ complexLift.{u}.symm (L ((functions X).localAt v g y))) he
  dsimp only at e
  simp only [LinearMap.sum_apply,map_sum,map_smul,smul_eq_mul,map_mul,
    RingEquiv.symm_apply_apply] at e
  simp only [period,map_mul,Module.End.mul_apply,←Finset.sum_div,e,normalizedValue,mul_div_assoc]

lemma root_square (v : Place K) : (sqrtNorm v).val ^ 2 = (Fintype.card (panel v).K : ℂ) := by
  rw [PlaceRing.size]
  change ((Real.sqrt (Primes.norm v : ℝ) : ℂ))^2 = _
  rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

def values (X : ClassicalSpace K n) (v : Place K) (L : Functional X) (x : X.V) :
    Rankin.Chamber.V (Fin n) :=
  reduced (panel v) (sqrtNorm v) (period X v L x) ∘ Minuscule.up

theorem period_table (hX : Admissibility X.discrete.toMinimal)
    {L : Functional X} {x : X.V} (hx : Fixed X v x)
    (h : Generic (panel v) (period X v L x)) : Table X v (values X v L x) := by
  exact ⟨h.base (sqrtNorm v),fun _ he ↦
    (h.rule (root_square v) (period_equations hX he L hx)).pieri⟩


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 520000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open FormTests

lemma successor {i k : Ix.{u} n} (h : i ⋖ k) :
    k.down.val = i.down.val+1 := by
  have he : i.down.val < k.down.val := h.1
  by_contra hh
  let j : Ix.{u} n := ⟨⟨i.down.val+1,lt_of_le_of_lt he k.down.isLt⟩⟩
  exact h.2 (c:=j) (Nat.lt_succ_self _) (show i.down.val+1 < k.down.val by omega)

variable {P : Panel.Place.{u}}

lemma elementary_upper {i k : Ix.{u} n} (h : i ⋖ k) (x : P.F) :
    UnitUpper (elementary P h.lt.ne x) := by
  constructor
  · intro a b he
    have H : ¬(i=a ∧ k=b) := by rintro ⟨rfl,rfl⟩; exact (not_lt_of_ge h.lt.le he)
    change Matrix.transvection i k x a b = 0
    simp [Matrix.transvection,Matrix.stdBasisMatrix,H,Matrix.one_apply_ne he.ne']
  intro a
  have H : ¬(i=a ∧ k=a) := fun e ↦ h.lt.ne (e.1.trans e.2.symm)
  change Matrix.transvection i k x a a = 1
  simp [Matrix.transvection,Matrix.stdBasisMatrix,H]

lemma elementary_phase {i k : Ix.{u} n} (h : i ⋖ k) (x : P.F) :
    simpleSum (elementary P h.lt.ne x) = x := by
  rw [simpleSum]
  have he (a b : Ix.{u} n) :
      (if b.down.val = a.down.val + 1 then (elementary P h.lt.ne x).val a b else 0) =
      if a = i then (if b = k then x else 0) else 0 := by
    change (if _ then Matrix.transvection i k x a b else 0) = _
    by_cases H : a = i
    · subst a
      by_cases hh : b = k
      · subst b
        simp [successor h,Matrix.transvection,Matrix.stdBasisMatrix,Matrix.one_apply_ne h.lt.ne]
      by_cases hb : b.down.val = i.down.val + 1
      · have hb' : i ≠ b := by intro e;subst b;omega
        simp [Matrix.transvection,Matrix.stdBasisMatrix,hb',hb,hh,Ne.symm hh,Matrix.one_apply_ne hb']
      simp [hb,hh]
    by_cases hb : b.down.val = a.down.val + 1
    · have hb' : a ≠ b := by intro e;subst b;omega
      simp [Matrix.transvection,Matrix.stdBasisMatrix,H,Ne.symm H,hb,Matrix.one_apply_ne hb']
    simp [H,hb]
  simp_rw [he]
  simp [Finset.sum_ite_irrel]

lemma integral_phase {g : GL (Ix.{u} n) P.F} (h : IntegralUnit P g) : simpleSum g ∈ P.O := by
  apply P.O.sum_mem
  intro i _
  apply P.O.sum_mem
  intro j _
  split
  · exact h.1 i j
  exact P.O.zero_mem

structure Primitive (X : ClassicalSpace K n) (v : Place K) (L : Functional X) : Prop where
  law : ∃ ψ : (panel v).F → ℂ, (∀ t ∈ (panel v).O, ψ t = 1) ∧
    (∃ t : (panel v).O, ψ (t.val * (panel v).π⁻¹) ≠ 1) ∧
    ∀ g, UnitUpper g → ∀ x, complexLift.{u}.symm (L ((functions X).localAt v g x)) =
      ψ (simpleSum g) * complexLift.{u}.symm (L x)

lemma Primitive.generic {L : Functional X} (h : Primitive X v L)
    {x : X.V} (hx : Fixed X v x) (hn : L x ≠ 0) : Generic (panel v) (period X v L x) := by
  obtain ⟨ψ,ht,⟨t,ht'⟩,he⟩ := h.law
  constructor
  · simp only [period,map_one,Module.End.one_apply]
    exact div_self (fun e ↦ hn (complexLift.{u}.symm.injective (e.trans (map_zero _).symm)))
  · intro k g
    simp only [period,map_mul,Module.End.mul_apply,hx k]
  · intro u hu g
    have H : UnitUpper u := ⟨hu.2.2,hu.2.1⟩
    simp only [period,map_mul,Module.End.mul_apply,he _ H,ht _ (integral_phase hu),one_mul]
  · intro i k hi
    refine ⟨t,_,ht',fun g ↦ ?_⟩
    simp only [period,map_mul,Module.End.mul_apply]
    have hh := he _ (elementary_upper (P:=panel v) hi (t.val * (panel v).π⁻¹))
    rw [elementary_phase hi] at hh
    rw [hh,mul_div_assoc]

theorem Primitive.table {L : Functional X} (h : Primitive X v L)
    (hX : Admissibility X.discrete.toMinimal) {x : X.V} (hx : Fixed X v x)
    (hn : L x ≠ 0) : Table X v (values X v L x) :=
  period_table hX hx (h.generic hx hn)


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMGlobalPeriod
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open scoped ComplexConjugate
variable {n : ℕ} {a : Fin n → ℂ} {W U : V (Fin n)}

lemma Pieri.sub (hw : Pieri a W) (hu : Pieri a U) : Pieri a (W - U) := by
  intro l hl k
  simp only [Pi.sub_apply,mul_sub,←hw l hl k,←hu l hl k,←sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  split <;> simp

lemma Pieri.vanish (hw : Pieri a W) (h : W 0 = 0)
    {l : Grid (Fin n)} (hl : Antitone l) : W l = 0 := by
  have he := hw.quotient le_rfl hw.conjugate
  rw [h,zero_mul,map_zero,zero_mul] at he
  have hh := coeff_lowerPair W (fun l ↦ conj (W l)) (degree l)
  rw [he,map_zero] at hh
  have hs : ∑ x ∈ shapes n (degree l), ‖W x‖^2 = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero,hh]
    apply sum_congr rfl
    intro x _
    rw [pad_refl,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hv := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hs l
    (mem_shapes.mpr ⟨rfl,hl⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)

theorem Pieri.unique (hw : Pieri a W) (hu : Pieri a U) (h : W 0 = U 0)
    {l : Grid (Fin n)} (hl : Antitone l) : W l = U l :=
  sub_eq_zero.mp ((hw.sub hu).vanish (sub_eq_zero.mpr h) hl)


end BUFM.PositiveBG.Rankin.Chamber
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 450000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}

variable {L : Functional X} {x y : X.V}

def direction (v : Place K) (l : Rankin.Chamber.Grid (Fin n)) : LocalGL n v :=
  tor (panel v) (Minuscule.up l)

lemma value_eq (hX : Admissibility X.discrete.toMinimal)
    (h : (functions X).hecke v z) (hL : Primitive X v L)
    (hx : Fixed X v x) (hy : Fixed X v y) (ex : L x ≠ 0) (ey : L y ≠ 0)
    {l : Rankin.Chamber.Grid (Fin n)} (hl : Antitone l) :
    period X v L x (direction v l) = period X v L y (direction v l) := by
  have tx := hL.table hX hx ex
  have ty := hL.table hX hy ey
  have he : values X v L x l = values X v L y l :=
    (tx.action _ h).unique (ty.action _ h) (tx.base.trans ty.base.symm) hl
  exact (div_left_inj' (scale_ne (sqrtNorm v) (Minuscule.up.{u} l))).mp he

def evaluate (L : Functional X) (x : X.V) : ℂ := complexLift.{u}.symm (L x)

lemma evaluate_add (L : Functional X) (x y : X.V) : evaluate L (x+y) = evaluate L x + evaluate L y := by
  simp [evaluate]

lemma evaluate_ne (ex : L x ≠ 0) : evaluate L x ≠ 0 :=
  fun h ↦ ex (complexLift.{u}.symm.injective (h.trans (map_zero _).symm))

lemma Primitive.ratio (hL : Primitive X v L) (hX : Admissibility X.discrete.toMinimal)
    (h : (functions X).hecke v z)
    (hx : Fixed X v x) (ex : L x ≠ 0) (hy : Fixed X v y)
    {l : Rankin.Chamber.Grid (Fin n)} (hl : Antitone l) :
    evaluate L ((functions X).localAt v (direction v l) y) =
      period X v L x (direction v l) * evaluate L y := by
  have he (u : X.V) (hu : Fixed X v u) (eu : L u ≠ 0) :
      evaluate L ((functions X).localAt v (direction v l) u) =
      period X v L x (direction v l) * evaluate L u := by
    rw [value_eq hX h hL hx hu ex eu hl]
    exact (div_mul_cancel₀ (evaluate L _) (evaluate_ne eu)).symm
  by_cases ey : L y = 0
  · have e := he (x+y) (fun k ↦ by rw [map_add,hx k,hy k]) (by rwa [map_add,ey,add_zero])
    rw [map_add,evaluate_add,evaluate_add,mul_add,he x hx ex] at e
    exact add_left_cancel e
  exact he y hy ey


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 180000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Rankin.Chamber
variable {S : Set (Place K)} {d : ℕ} {L : Functional X} {x : X.V}

abbrev Good (S : Set (Place K)) := ↥(Sᶜ : Set (Place K))
abbrev Exponents (S : Set (Place K)) (d : ℕ) := Good S →₀ Shape d

def adelic (r : ℕ) (l : Exponents S d) (s : List (Good S)) : FiniteGL K r :=
  (s.map fun v : Good S ↦ @onePlace K _ _ v.val r (@direction K _ _ r v.val (Rankin.Chamber.pad (l v).val))).prod

lemma fixed_others {v : Good S} (hx : Fixed X v.val x)
    (l : Exponents S d) (s : List (Good S)) (hs : v ∉ s) :
    Fixed X v.val ((functions X).action (adelic n l s) x) := by
  induction s with
  | nil => simpa [adelic] using hx
  | cons w s ih =>
    have hw : v ≠ w := fun e ↦ hs (List.mem_cons.mpr (Or.inl e))
    have he := ih (fun h ↦ hs (List.mem_cons_of_mem _ h))
    intro k
    let g : LocalGL n w.val := direction (n:=n) w.val (pad (l w).val)
    let y := (functions X).action (adelic n l s) x
    have hc := (slot_commute v.val w.val (fun h ↦ hw (Subtype.ext h)) k.val g).map
      (functions X).action
    have h' : (functions X).action (onePlace v.val n k.val) y = y := he k
    change (functions X).action (onePlace v.val n k.val)
        ((functions X).action (onePlace w.val n g * adelic n l s) x) =
      (functions X).action (onePlace w.val n g * adelic n l s) x
    rw [map_mul,Module.End.mul_apply,←Module.End.mul_apply,hc.eq,Module.End.mul_apply]
    exact congrArg _ h'

structure Seed (X : ClassicalSpace K n) (S : Set (Place K)) where
  test : Functional X
  vector : X.V
  primitive : ∀ v : Good S, Primitive X v.val test
  fixed : ∀ v : Good S, Fixed X v.val vector
  nonzero : test vector ≠ 0

namespace Seed
variable (A : Seed X S)

def table (v : Good S) := values X v.val A.test A.vector

def localPeriod (l : Exponents S d) (v : Good S) :=
  period X v.val A.test A.vector (direction (n:=n) v.val (pad (l v).val))

lemma multiply (hX : Admissibility X.discrete.toMinimal)
    (hz : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hd : d ≤ n) (l : Exponents S d) (s : List (Good S)) (hs : s.Nodup) :
    evaluate A.test ((functions X).action (adelic n l s) A.vector) =
      (s.map (A.localPeriod l)).prod * evaluate A.test A.vector := by
  induction s with
  | nil => simp [adelic]
  | cons v s ih =>
    obtain ⟨h,hs⟩ := List.nodup_cons.mp hs
    obtain ⟨a,ha⟩ := hz v
    have hm := (A.primitive v).ratio hX ha (A.fixed v) A.nonzero
      (fixed_others (A.fixed v) l s h) ((pad_antitone hd).mpr (l v).property)
    rw [ih hs] at hm
    have he : adelic n l (v::s) =
        onePlace v.val n (direction (n:=n) v.val (pad (l v).val)) * adelic n l s := rfl
    rw [he,map_mul,Module.End.mul_apply,List.map_cons,List.prod_cons,mul_assoc]
    exact hm

end Seed
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 260000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Rankin.Chamber
variable {m d : ℕ} {Y : ClassicalSpace K m} {S : Set (Place K)}

def delta (n : ℕ) (l : Exponents S d) : ℂ :=
  ∏ v ∈ l.support, Minuscule.scale (sqrtNorm v.val)
    (Minuscule.up.{u} (pad (l v).val : Grid (Fin n)))

namespace Seed
variable (A : Seed X S)

def coefficient (l : Exponents S d) : ℂ :=
  (evaluate A.test ((functions X).action (adelic n l l.support.toList) A.vector) /
    evaluate A.test A.vector) / delta n l

lemma coefficient_eq (hX : Admissibility X.discrete.toMinimal)
    (hz : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hd : d ≤ n) (l : Exponents S d) :
    A.coefficient l = l.prod fun v r ↦ A.table v (pad r.val) := by
  rw [coefficient,A.multiply hX hz hd _ _ l.support.nodup_toList,
    mul_div_cancel_right₀ _ (evaluate_ne A.nonzero),
    ←List.prod_toFinset _ l.support.nodup_toList,Finset.toList_toFinset,
    delta,←Finset.prod_div_distrib]
  rfl

end Seed
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 450000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Rankin.Chamber
variable {m d : ℕ} {Y : ClassicalSpace K m} {S : Set (Place K)}

def height (l : Exponents S d) : ℝ :=
  ∑ v ∈ l.support, Rankin.Euler.lengths S v * (degree (l v).val : ℝ)

def summand (A : Seed X S) (B : Seed Y S) (s : ℝ) (l : Exponents S (min n m)) : ℂ :=
  A.coefficient l * B.coefficient l * Complex.exp ((height l : ℂ) * (↑(-s):ℂ))

lemma summand_eq (A : Seed X S) (B : Seed Y S)
    (hX : Admissibility X.discrete.toMinimal) (hY : Admissibility Y.discrete.toMinimal)
    (hz : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hu : ∀ v : Good S, ∃ a, (functions Y).hecke v.val a)
    (s : ℝ) : summand A B s = terms A.table B.table s := by
  funext l
  rw [summand,A.coefficient_eq hX hz (min_le_left _ _),
    B.coefficient_eq hY hu (min_le_right _ _),height,
    Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,terms]
  simp only [Finsupp.prod,localValue,Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [Rankin.Euler.point,←Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring

/-- A global Whittaker unfolding with test vectors incorporated in A and D.
The determinant parameter is real. The sum uses direct period values, so
no Eulerian or multiplicity-one assertion on global periods is assumed. -/
def Mellin (X : ClassicalSpace K n) (Y : ClassicalSpace K m) (S : Set (Place K)) (diag : Prop) : Prop :=
  ∀ x : ℝ, 0 < x → ∃ (A : Seed X S) (D : Seed Y S) (B J : Tests.Density.{u}) (c : ℂ),
    (¬ diag → c = 0) ∧ J.transform (-x) ≠ 0 ∧ ∀ᶠ s : ℝ in atTop,
    ∃ y, HasSum (summand A D s) y ∧
      B.transform (-s) + c / ((s:ℂ)-1) = y * J.transform (-s)

theorem Mellin.torus {X : IntegralSpace K n} {Y : IntegralSpace K m}
    {diag : Prop} (h : Mellin (Estimate.normalize X) (Estimate.normalize Y).dual S diag)
    (hX : Admissibility (Estimate.normalize X).discrete.toMinimal)
    (hY : Admissibility (Estimate.normalize Y).dual.discrete.toMinimal)
    (ha : prepared X S) (hb : prepared Y S) : Torus X Y S diag := by
  intro x hx
  obtain ⟨A,D,B,J,c,hc,hj,hs⟩ := h x hx
  refine ⟨A.table,D.table,B,J,c,fun v ↦ (A.primitive v).table hX (A.fixed v) A.nonzero,
    fun v ↦ (D.primitive v).table hY (D.fixed v) D.nonzero,hc,hj,?_⟩
  choose a ha using ha
  choose b hb using hb
  filter_upwards [hs] with s h
  simpa only [summand_eq A D hX hY (fun v ↦ ⟨_,Estimate.norm_hecke X S a ha v⟩)
    (fun v ↦ ⟨_,Mirror.dual_hecke _ _ _ (Estimate.norm_hecke Y S b hb v)⟩)] using h


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMTracePrimitive
section



/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 320000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace.Induction.IdeleOrder

lemma dual_integral (K : Type u) [Field K] [NumberField K] :
    ∀ᶠ v : Place K in cofinite, ∀ x : K,
    (∀ y : K, adele K y ∈ CuspidalModel.integral K →
        Algebra.trace ℚ K (x*y) ∈ (algebraMap ℤ ℚ).range) →
      atPlace v (adele K x) ∈ (panel v).O := by
  let b := NumberField.integralBasis K
  let B := Algebra.traceForm ℚ K
  have hn : B.Nondegenerate := traceForm_nondegenerate ℚ K
  let d := B.dualBasis hn b
  have h : ∀ᶠ v : Place K in cofinite, ∀ i, atPlace v (adele K (d i)) ∈ (panel v).O :=
    eventually_all.mpr fun i ↦ almost (adele K (d i))
  filter_upwards [h] with v hv
  intro x hx
  have hh : x ∈ B.dualSubmodule (Submodule.span ℤ (Set.range b)) := by
    intro y hy
    rw [Submodule.mem_one]
    apply hx y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      rw [show b i = _ from NumberField.integralBasis_apply K i]
      exact AdditiveBox.integers _
    | zero => rw [map_zero];exact zero_mem _
    | add y z _ _ hy hz => rw [map_add];exact add_mem hy hz
    | smul c y _ hy => rw [map_zsmul];exact (CuspidalModel.integral K).zsmul_mem hy c
  rw [LinearMap.BilinForm.dualSubmodule_span_of_basis B hn] at hh
  clear hx
  induction hh using Submodule.span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact hv i
  | zero => rw [map_zero,map_zero];exact zero_mem _
  | add x y _ _ hx hy => rw [map_add,map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_zsmul,map_zsmul]; exact (panel v).O.zsmul_mem hx c

lemma spike_trivial {x : (panel v).F} (h : x ∈ (panel v).O) : psi (spike v x) = 1 := by
  apply psi_integral
  intro w
  rcases eq_or_ne w v with rfl|hw
  · rw [spike_here];exact h
  rw [spike_away hw]; exact zero_mem _

lemma inv_not_integral (v : Place K) : (panel v).π⁻¹ ∉ (panel v).O := by
  change ((panel v).uniformizer⁻¹).val ∉ (panel v).O
  rw [(panelVal v).integral_iff]
  have he := (panelVal v).mul (panel v).uniformizer (panel v).uniformizer⁻¹
  rw [mul_inv_cancel,(panelVal v).toDiscrete.one,(panelVal v).uniformizer] at he
  omega

end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 300000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace.Induction.IdeleOrder

def PrimitiveAt (v : Place K) (c : (panel v).Fˣ) : Prop :=
  (∀ t ∈ (panel v).O, psi (spike v (c.val*t)) = 1) ∧
    ∃ t : (panel v).O, psi (spike v (c.val*(t.val*(panel v).π⁻¹))) ≠ 1

lemma primitive_almost (K : Type u) [Field K] [NumberField K] :
    ∀ᶠ v : Place K in cofinite, PrimitiveAt v 1 := by
  filter_upwards [dual_integral K] with v hv
  simp only [PrimitiveAt,Units.val_one,one_mul]
  refine ⟨fun _ ht ↦ spike_trivial ht,?_⟩
  by_contra! hn
  let r := (panel v).π⁻¹
  let Z := spike v r
  obtain ⟨x,hx⟩ := mod_integers Z
  have hs : atPlace v (adele K x) ∈ (panel v).O := by
    apply hv x
    intro y hy
    have h : Z * adele K y - adele K (x*y) ∈ CuspidalModel.integral K := by
      rw [map_mul,←sub_mul]
      exact AdditiveBox.integral_mul hx hy
    have e : Z * adele K y = spike v (atPlace v (adele K y) * r) := by
      apply determine
      intro w
      rw [map_mul]
      unfold Z
      rcases eq_or_ne w v with rfl|hw
      · rw [spike_here,spike_here,mul_comm]
      rw [spike_away hw,spike_away hw,zero_mul]
    rw [←phase_one,←psi_eq _ h,e]
    exact hn ⟨_,hy v⟩
  have he := hx v
  rw [map_sub,spike_here] at he
  exact inv_not_integral v (by simpa using (panel v).O.add_mem he hs)

def level (v : Place K) (d : ℕ) := ((panel v).uniformizer⁻¹)^d

lemma reaches (v : Place K) :
    ∃ d : ℕ, ∃ t : (panel v).O, psi (spike v ((level v d).val * t.val)) ≠ 1 := by
  by_contra! hn
  apply psiAt_nontrivial v
  apply MonoidHom.ext
  intro a
  change psi (spike v a.toAdd) = 1
  by_cases ha : a.toAdd = 0
  · rw [ha];exact spike_trivial (panel v).O.zero_mem
  let y := Units.mk0 a.toAdd ha
  let d : ℕ := (-(panelVal v).order y).toNat
  let t := (panel v).uniformizer ^ d * y
  have ht : t.val ∈ (panel v).O := by
    rw [(panelVal v).integral_iff]
    have hp (l : ℕ) : (panelVal v).order ((panel v).uniformizer ^ l) = (l:ℤ) := by
      induction l with
      | zero => rw [pow_zero,(panelVal v).toDiscrete.one, Nat.cast_zero]
      | succ l ih => rw [pow_succ,(panelVal v).mul,(panelVal v).uniformizer,ih,Nat.cast_succ]
    unfold t;rw [(panelVal v).mul,hp]
    unfold d;omega
  have he : (level v d).val * t.val = a.toAdd := by
    rw [←Units.val_mul,level,inv_pow]
    change (((panel v).uniformizer ^ d)⁻¹ * ((panel v).uniformizer ^ d * y)).val = _
    rw [inv_mul_cancel_left];rfl
  rw [←he];exact hn d ⟨_,ht⟩

end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 210000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace.Induction.IdeleOrder

lemma primitive_exists (v : Place K) : ∃ c, PrimitiveAt v c := by
  have h := reaches v
  have hn := Nat.find_spec h
  have hm (m : ℕ) := Nat.find_min h (m:=m)
  generalize Nat.find h = d at hn hm
  obtain ⟨t,ht⟩ := hn
  cases d with
  | zero =>
    have he : level v 0 = 1 := pow_zero _
    rw [he,Units.val_one,one_mul] at ht
    exact False.elim (ht (spike_trivial t.property))
  | succ d =>
    refine ⟨level v d,?_,t,?_⟩
    · intro y hy
      exact not_not.mp (fun hh ↦ hm d (Nat.lt_succ_self d) ⟨⟨y,hy⟩,hh⟩)
    · rw [level,pow_succ,Units.val_mul,Units.val_inv_eq_inv_val,mul_assoc,mul_comm
        (panel v).uniformizer.val⁻¹ t.val] at ht
      exact ht

theorem conductor_family (K : Type u) [Field K] [NumberField K] :
    ∃ (t : Finset (Place K)) (c : ∀ v : Place K, (panel v).Fˣ),
      (∀ v, PrimitiveAt v (c v)) ∧ ∀ v ∉ t, c v = 1 := by
  let H := eventually_cofinite.mp (primitive_almost K)
  refine ⟨H.toFinset,fun v ↦ if PrimitiveAt v 1 then 1 else (primitive_exists v).choose,?_,?_⟩
  · intro v
    dsimp only;split
    next h => exact h
    exact (primitive_exists v).choose_spec
  · intro v hv
    have he : PrimitiveAt v 1 := not_not.mp (fun hn ↦ hv (H.mem_toFinset.mpr hn))
    simp only [if_pos he]


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 185000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace.Induction.IdeleOrder
open FormTests
variable {P : Panel.Place.{u}}

def dilation (P : Panel.Place.{u}) (c : P.Fˣ) (n : ℕ) : GL (Ix.{u} n) P.F :=
  P.fullTorus _ fun i ↦ c ^ i.down.rev.val

def dilate (P : Panel.Place.{u}) (c : P.Fˣ) (g : GL (Ix.{u} n) P.F) :=
  dilation P c n * g * (dilation P c n)⁻¹

lemma dilate_coeff (P : Panel.Place.{u}) (c : P.Fˣ) (g : GL (Ix.{u} n) P.F)
    (i j : Ix.{u} n) :
    (dilate P c g).val i j = ((c ^ i.down.rev.val * (c ^ j.down.rev.val)⁻¹).val * g.val i j) := by
  rw [dilate,dilation,←map_inv,Units.val_mul,Units.val_mul,Panel.Place.torus_matrix,
    Panel.Place.torus_matrix,mul_diagonal,diagonal_mul,Pi.inv_apply,Units.val_mul]
  exact mul_right_comm _ _ _

lemma dilate_upper (c : P.Fˣ) {g : GL (Ix.{u} n) P.F} (h : UnitUpper g) :
    UnitUpper (dilate P c g) := by
  constructor
  · intro i j h'
    rw [dilate_coeff,h.below _ _ h',mul_zero]
  intro i
  rw [dilate_coeff,h.diagonal,mul_inv_cancel,Units.val_one,mul_one]

lemma dilate_phase (P : Panel.Place.{u}) (c : P.Fˣ) (g : GL (Ix.{u} n) P.F) :
    simpleSum (dilate P c g) = c.val * simpleSum g := by
  unfold simpleSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  next h =>
    have he : i.down.rev.val = j.down.rev.val+1 := by
      rw [Fin.val_rev,Fin.val_rev]; omega
    rw [dilate_coeff,he,pow_succ',mul_inv_cancel_right]
  rw [mul_zero]

end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 275000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace.Induction.IdeleOrder
open FormTests
variable {L : Functional X}

def LocalLaw (X : ClassicalSpace K n) (L : Functional X) (v : Place K) (c : (panel v).Fˣ) : Prop :=
  ∀ g : LocalGL n v, UnitUpper g → ∀ x,
    L ((functions X).localAt v g x) = (psi (spike v (c.val * simpleSum g))).val * L x

lemma from_period (X : ClassicalSpace K n) :
    ∃ L : Functional X, L ≠ 0 ∧ ∀ v, LocalLaw X L v 1 := by
  have hv : X.Vanishing := fun x ↦ X.ordinary.vanishing x.val x.property
  have H := X.whittaker (AdditiveBox.direct X hv).period
  obtain ⟨L,hL,e⟩ := H
  refine ⟨L,hL,fun v g h y ↦ ?_⟩
  let b := onePlace v n g
  have lo (i j) (hij : j < i) : b.val i j = 0 := by
    dsimp only [b]
    rw [after_off v g i j (ne_of_gt hij), h.below i j hij,map_zero]
  obtain ⟨x,hx⟩ := mod_integers (firstSuperdiagonal b.val)
  rw [Units.val_one,one_mul]
  change L (X.discrete.toMinimal.space.action b y) =
    (psi (insertEntry v (firstSuperdiagonal g.val))).val * L y
  rw [←after_super,e b lo (fun i ↦ after_diag v g i (h.diagonal i)) x hx,psi_eq _ hx]

lemma LocalLaw.primitive {c : (panel v).Fˣ} (h : LocalLaw X L v c)
    (hc : PrimitiveAt v c) : Primitive X v L := by
  obtain ⟨hi,t,ht⟩ := hc
  refine ⟨fun y ↦ complexLift.{u}.symm (psi (spike v (c.val*y))).val,?_,⟨t,?_⟩,?_⟩
  · intro y hy
    simp only [hi _ hy,Units.val_one,map_one]
  · intro he
    exact ht (Units.ext (complexLift.{u}.symm.injective (he.trans (map_one _).symm)))
  · intro g hg x
    rw [h g hg,map_mul]

def pull (X : ClassicalSpace K n) (v : Place K) (c : (panel v).Fˣ) (L : Functional X) :
    Functional X := L.comp ((functions X).localAt v (dilation (panel v) c n))

lemma pull_nonzero (v : Place K) (c : (panel v).Fˣ) (hn : L ≠ 0) :
    pull X v c L ≠ 0 := by
  intro he
  apply hn
  ext1 x
  let b := dilation (panel v) c n
  have h := DFunLike.congr_fun he ((functions X).localAt v b⁻¹ x)
  change L ((functions X).localAt v b ((functions X).localAt v b⁻¹ x)) = 0 at h
  rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at h
  exact h

lemma pull_here {v : Place K} (c : (panel v).Fˣ) (h : LocalLaw X L v 1) :
    LocalLaw X (pull X v c L) v c := by
  intro g hg y
  let b := dilation (panel v) c n
  have he := h _ (dilate_upper c hg) ((functions X).localAt v b y)
  rw [Units.val_one,one_mul,dilate_phase,←Module.End.mul_apply,←map_mul,
    dilate,mul_assoc,mul_assoc] at he
  simp only [show b = dilation (panel v) c n from rfl,inv_mul_cancel,mul_one,map_mul,Module.End.mul_apply] at he
  exact he

lemma pull_away {v w : Place K} (hvw : v ≠ w) (c : (panel v).Fˣ)
    {d : (panel w).Fˣ} (h : LocalLaw X L w d) : LocalLaw X (pull X v c L) w d := by
  intro g hg y
  have he := (slot_commute v w hvw (dilation (panel v) c n) g).map (functions X).action
  change L ((functions X).action _ ((functions X).action _ y)) = _
  rw [←Module.End.mul_apply,he.eq,Module.End.mul_apply]
  exact h g hg _

end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 250000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace.Induction.IdeleOrder

lemma adjust (X : ClassicalSpace K n) (c : ∀ v : Place K, (panel v).Fˣ) (t : Finset (Place K)) :
    ∃ L : Functional X, L ≠ 0 ∧ ∀ v, LocalLaw X L v (if v ∈ t then c v else 1) := by
  induction t using Finset.induction_on with
  | empty => simpa using from_period X
  | @insert v s hv ih =>
    obtain ⟨L,hL,h⟩ := ih
    refine ⟨pull X v (c v) L,pull_nonzero v (c v) hL,fun w ↦ ?_⟩
    by_cases hw : v = w
    · subst w
      rw [if_pos (Finset.mem_insert_self _ _)]
      exact pull_here _ (by simpa only [if_neg hv] using h v)
    simp only [Finset.mem_insert,or_iff_right (Ne.symm hw)]
    exact pull_away hw _ (h w)

/-- Every actual classical cuspidal space has a single linear functional
simultaneously primitive at all finite primes, even over the different. -/
theorem primitive_period (X : ClassicalSpace K n) :
    ∃ L : Functional X, L ≠ 0 ∧ ∀ v, Primitive X v L := by
  obtain ⟨t,c,hc,he⟩ := conductor_family K
  obtain ⟨L,hL,h⟩ := adjust X c t
  refine ⟨L,hL,fun v ↦ (h v).primitive ?_⟩
  split
  · exact hc v
  next hn => rw [←he v hn];exact hc v


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
