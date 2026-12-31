import CoreBatch19292


-- KMSlit
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier IntegralFamily
variable {p : Ix.{u} n} {S : Set (Place K)} {Y : ClassicalSpace K n} {a : Ambient K n}

lemma compact_ring (K : Type u) [Field K] [NumberField K] :
    IsCompact (CuspidalModel.integral K : Set (CuspidalModel.FiniteRing K)) := by
  have h : (CuspidalModel.integral K : Set (CuspidalModel.FiniteRing K)) =
      Set.range (FiniteUnits.inclusion K) := by
    apply Set.Subset.antisymm
    · exact fun x hx ↦ AdditiveBox.integral_range x hx
    rintro _ ⟨x,rfl⟩ v
    exact (integral_entry _ v).mpr (x v).prop
  rw [h]
  letI : ∀ v : Place K, CompactSpace (FiniteUnits.integers v) := fun v ↦ FiniteUnits.compact_ring v
  exact isCompact_range (FiniteUnits.inclusion_open K).continuous

lemma idele (hS : S.Finite) (t : Width K) :
    ∃ r : (CuspidalModel.FiniteRing K)ˣ, ∀ v, atPlace v r.val =
      if v ∈ S then (t v).val⁻¹ else 1 := by
  refine ⟨∏ w ∈ hS.toFinset, slot w ((t w)⁻¹),fun v ↦ ?_⟩
  change (atPlace v).toMonoidHom (Units.coeHom _ _) = _
  rw [map_prod,map_prod]
  change ∏ w ∈ hS.toFinset, atPlace v (slot w ((t w)⁻¹)).val = _
  by_cases hv : v ∈ S
  · rw [if_pos hv,Finset.prod_eq_single_of_mem v (hS.mem_toFinset.mpr hv)
      (fun w _ hw ↦ slot_away hw.symm _)]
    exact (Periodic.slot_here v _).trans (Units.val_inv_eq_inv_val _)
  rw [if_neg hv]
  exact Finset.prod_eq_one fun w hw ↦ slot_away
    (show v ≠ w from fun e ↦ hv (e.symm ▸ hS.mem_toFinset.mp hw)) _

def slit (p : Ix.{u} n) (r : (CuspidalModel.FiniteRing K)ˣ) (x : Ultr K n) : ℂ :=
  if ∀ i, r.val * (x i - rowOne _ p i) ∈ CuspidalModel.integral K then 1 else 0

lemma slit_stable (p : Ix.{u} n) (r : (CuspidalModel.FiniteRing K)ˣ) :
    ∀ᶠ y in 𝓝 (0 : Ultr K n), ∀ x, slit p r (x+y) = slit p r x := by
  have h : ∀ᶠ y in 𝓝 (0 : Ultr K n), ∀ i, r.val * y i ∈ CuspidalModel.integral K := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_const.mul (continuous_apply i)).tendsto
      (0 : Ultr K n)).eventually ((integral_open K).mem_nhds
        (by rw [Pi.zero_apply,mul_zero];exact AddSubgroup.zero_mem _))
  filter_upwards [h] with y hy x
  have he (i : Ix.{u} n) :
      r.val * ((x+y) i - rowOne _ p i) ∈ CuspidalModel.integral K ↔
        r.val * (x i - rowOne _ p i) ∈ CuspidalModel.integral K := by
    rw [Pi.add_apply,add_sub_right_comm,mul_add]
    exact AddSubgroup.add_mem_cancel_right _ (hy i)
  exact if_congr (forall_congr' he) rfl rfl

lemma slit_cont (p : Ix.{u} n) (r : (CuspidalModel.FiniteRing K)ˣ) :
    Continuous (slit p r) := by
  apply IsLocallyConstant.continuous
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  have h : Tendsto (fun y ↦ y-x) (𝓝 x) (𝓝 (0 : Ultr K n)) := by
    have hc : Continuous (fun y : Ultr K n ↦ y-x) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto x
  filter_upwards [h.eventually (slit_stable p r)] with y hy
  simpa using hy x

lemma slit_compact (p : Ix.{u} n) (r : (CuspidalModel.FiniteRing K)ˣ) :
    HasCompactSupport (slit p r) := by
  let f (x : Ultr K n) := fun i ↦ (r⁻¹).val * x i + rowOne _ p i
  have hc : Continuous f := continuous_pi fun i ↦
    (continuous_const.mul (continuous_apply i)).add continuous_const
  refine HasCompactSupport.intro
    ((isCompact_univ_pi (fun _ : Ix.{u} n ↦ compact_ring K)).image hc) ?_
  intro y hy
  apply if_neg
  intro h
  refine hy ⟨fun i ↦ r.val * (y i - rowOne _ p i),fun i _ ↦ h i,?_⟩
  funext i
  unfold f;rw [Units.inv_mul_cancel_left,sub_add_cancel]
end Shrink

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier
variable {p : Ix.{u} n} {S : Set (Place K)} {r : (CuspidalModel.FiniteRing K)ˣ} {t : Width K}
def Gate (S : Set (Place K)) (p : Ix.{u} n) (t : Width K) (g : Ambient K n) :=
  Road S p g ∧ ∀ v ∈ S, Close v p (t v) ((entry v n g).val p)

lemma slit_gate (hr : ∀ v : Place K, atPlace v r.val =
      if v ∈ S then (t v).val⁻¹ else 1) (p : Ix.{u} n) (g : Ambient K n) :
    slit p r (ultr (g.val p)) = if Gate S p t g then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  have he (i : Ix.{u} n) (v : Place K) :
      atPlace v (r.val * (ultr (g.val p) i - rowOne _ p i)) =
        (if v ∈ S then (t v).val⁻¹ else 1) * ((entry v n g).val p i - rowOne _ p i) := by
    rw [map_mul,hr,map_sub]
    congr 2
    by_cases hi : p = i
    · subst i;simp [rowOne]
    simp [rowOne,hi]
  have h₁ (v : Place K) (i : Ix.{u} n) : rowOne (panel v).F p i ∈ (panel v).O :=
    Panel.Place.hyp_entry ((panel v).hyp _).one_mem p i
  constructor
  · intro h
    constructor
    · intro w i
      have hw := h i w.val
      rw [he,if_neg w.property,one_mul] at hw
      simpa only [sub_add_cancel] using (panel w.val).O.add_mem hw (h₁ w.val i)
    intro v hv i
    have hw := h i v
    rw [he,if_pos hv,mul_comm,←div_eq_mul_inv] at hw
    exact hw
  intro h i v
  rw [he]
  by_cases hv : v ∈ S
  · rw [if_pos hv,mul_comm,←div_eq_mul_inv]
    exact h.2 v hv i
  rw [if_neg hv,one_mul]
  exact (panel v).O.sub_mem (h.1 ⟨v,hv⟩ i) (h₁ v i)

lemma gate_diag (p : Ix.{u} n) (t : Width K) (l : Exponents S n) {g : Ambient K n}
    (hg : Standard S g) : Gate S p t (diag n l*g) ↔ Gate S p t g := by
  have h1 : Road S p (diag n l * g) := by
    intro v i
    rw [map_mul,entry_diag,tor,Units.val_mul,Panel.Place.torus_matrix,diagonal_mul]
    apply (panel v.val).O.mul_mem _ ((hyp_iff.mp (hg v)).1 _ _)
    exact (panel v.val).O.pow_mem (panel v.val).integral _
  have h2 : Road S p g := fun v i ↦ (hyp_iff.mp (hg v)).1 _ _
  rw [Gate,Gate,and_iff_right h1,and_iff_right h2]
  refine forall_congr' fun v ↦ forall_congr' fun hv ↦ ?_
  have he : entry v n (diag n l) = 1 := factors_bad _ _ _ hv
  rw [map_mul,he,one_mul]
end Shrink

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier
open scoped ContDiff
variable {p : Ix.{u} n} {S : Set (Place K)}

lemma gate_one (S : Set (Place K)) (t : Width K) (p : Ix.{u} n) :
    Gate S p t 1 := by
  constructor
  · intro v i
    rw [map_one]
    exact Panel.Place.hyp_entry ((panel v.val).hyp _).one_mem _ _
  intro v _
  rw [map_one];exact Close.one _ _ _

theorem test_exists (hS : S.Finite) (t : Width K) (p : Ix.{u} n)
    (φ : Periodic.Arch K n → ℂ) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (h₀ : ∀ x, φ x = (‖φ x‖:ℂ))
    (h1 : φ (rowOne _ p) = 1) :
    ∃ T : Periodic.Test K n, Basic S p T ∧ Angular.Nonnegative T ∧
      T.eval ((1 : Ambient K n).val p) = 1 ∧
      ∀ g : Ambient K n, T.eval (g.val p) ≠ 0 → Gate S p t g := by
  obtain ⟨r,hr⟩ := idele hS t
  let T : Periodic.Test K n := ⟨φ,slit p r,hs,slit_cont _ _,slit_stable _ _,hc,slit_compact _ _⟩
  have he (g : Ambient K n) : T.eval (g.val p) =
      φ (Periodic.arch (g.val p)) * (if Gate S p t g then 1 else 0) :=
    congrArg (φ (Periodic.arch (g.val p)) * ·) (slit_gate hr p g)
  have ht (g : Ambient K n) : T.eval (g.val p) ≠ 0 → Gate S p t g :=
    fun ne ↦ by_contra fun hn ↦ ne (by rw [he,if_neg hn,mul_zero])
  refine ⟨T,⟨fun g h ↦ (ht g h).1,?_⟩,?_,?_,ht⟩
  · intro l g hg
    rw [he,he,Angular.arch_row,Angular.arch_row,map_mul,Prod.fst_mul,diag_arch,one_mul]
    exact congrArg (_ * ·) (if_congr (gate_diag p t l hg) rfl rfl)
  · intro x
    change φ (Periodic.arch x) * slit p r (ultr x) = (‖φ (Periodic.arch x) * slit p r (ultr x)‖:ℂ)
    unfold slit
    split
    · rw [mul_one];exact h₀ _
    rw [mul_zero,norm_zero,Complex.ofReal_zero]
  rw [he,if_pos (gate_one _ _ _),mul_one]
  rw [Angular.arch_row,map_one];exact h1
end Shrink

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMArchShear
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

open CyclicForms.Journal.PrimeEval.Terminal FormTests
variable {p j : Ix.{u} n} {a : Ambient K n}

lemma split_arch (q : Factor K n) : split K n (archPart K n q) = (q,1) :=
  (split K n).apply_symm_apply _

lemma arch_pure (q : Factor K n) : Pure (archPart K n q) := by rw [CyclicForms.Journal.PrimeEval.Terminal.Pure,split_arch]

lemma arch_upper {q : Factor K n} (hq : UnitUpper q) : UnitUpper (archPart K n q) := by
  constructor
  · exact fun i j hij ↦ Prod.ext (hq.below _ _ hij) (Matrix.one_apply_ne hij.ne')
  exact fun i ↦ Prod.ext (hq.diagonal i) (Matrix.one_apply_eq _)

lemma arch_phase (q : Factor K n) :
    (datum K).phase (archPart K n q) = (traceCharacter K).ρ (simpleSum q) := by
  have h₁ : GeneralLinearGroup.map (RingHom.fst _ _) (archPart K n q) = q := Units.ext rfl
  have h₂ : GeneralLinearGroup.map (RingHom.snd _ _) (archPart K n q) = 1 := Units.ext rfl
  have h : simpleSum (archPart K n q) = (simpleSum q,0) :=
    Prod.ext ((simpleSum_map _ _).symm.trans (congrArg simpleSum h₁))
      ((simpleSum_map _ _).symm.trans ((congrArg simpleSum h₂).trans simpleSum_one))
  have h0 := (traceCharacter K).diagonal_one 0
  rw [map_zero,map_zero,(traceCharacter K).zeroR,one_mul] at h0
  change (traceCharacter K).phase (simpleSum _) = _
  rw [h,SplitPhase.phase,h0,mul_one]

lemma arch_commute (ha : (split K n a).1 = 1) (q : Factor K n) : Commute a (archPart K n q) := by
  apply (split K n).injective
  rw [map_mul,map_mul,split_arch]
  exact Prod.ext (by simp [ha]) (by simp)

def shearAt (j : Ix.{u} n) (t : Variables K n) :=
  archPart K n (C j (-frequency K n t))

lemma shear_signal (ha : (split K n a).1 = 1) (hp : idx p+1 = idx j)
    (q : Factor K n) (hq : Active (idx j) q)
    (t : Variables K n) (g : Ambient K n) (y : Y.V) :
    wh y (a*archPart K n q*(shearAt j t * g)) =
      modulate (frame K n (q.val p)) t * wh y (a*archPart K n q*g) := by
  let u := C j (q.val *ᵥ (-frequency K n t))
  have hu : UnitUpper u := upper_col _ _ _
  have e : a*archPart K n q * (shearAt j t*g) =
      archPart K n u * (a*archPart K n q*g) := by
    rw [shearAt,←mul_assoc,mul_assoc a,←map_mul,C_exchange _ hq,
      map_mul,←mul_assoc a,(arch_commute ha _).eq]
    simp only [mul_assoc,u]
  have hw : (datum K).phase (archPart K n u) = modulate (frame K n (q.val p)) t := by
    rw [arch_phase,show simpleSum u = _ from Shrink.signal_C hp _, trace_wave,
      Matrix.mulVec_neg,Pi.neg_apply,map_neg (traceR (K:=K)),neg_neg,Matrix.mulVec,dotProduct,frequency_pair]
    unfold modulate
    rw [real_inner_comm]
  rw [e,wh_left _ (arch_upper hu),hw]

def colLinear (K : Type u) [Field K] [NumberField K] (j : Ix.{u} n) :
    Arch K n →L[ℝ] Mat K n :=
  LinearMap.toContinuousLinearMap {
    toFun x := Matrix.of fun a b ↦
      if idx a < idx j ∧ idx a < idx j ∧ b=j then x a else 0
    map_add' x y := by
      apply Matrix.ext; intro a b
      simp only [Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
      split <;> simp
    map_smul' r x := by
      apply Matrix.ext; intro a b
      simp only [Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,RingHom.id_apply]
      split; · rfl
      change (0 : realRing K) = r • (0 : realRing K)
      exact (smul_zero (A:=realRing K) r).symm }

lemma shear_growth (K : Type u) [Field K] [NumberField K] (j : Ix.{u} n) :
    Bound 1 radius (fun t : Variables K n ↦ scale (shearAt j t)) := by
  let L := (colLinear K j).comp (frequency K n)
  let M := ‖(1 : Mat K n)‖
  refine ⟨1+M+M+2*‖L‖,1,by unfold M;positivity,fun t ↦ ?_⟩
  have hc (x : Arch K n) : (C j x).val = 1 + colLinear K j x := by
    ext i k;rw [Ascent.C,col_entry];rfl
  have hn : (C j (-frequency K n t))⁻¹ = C j (frequency K n t) := by
    apply inv_eq_of_mul_eq_one_right;rw [←C_add,neg_add_cancel,C_zero]
  dsimp only
  rw [scale,shearAt,split_arch,hn,hc,hc,map_neg,Pi.one_apply,mul_one,radius,pow_one]
  change 1+‖(1:Mat K n) + -L t‖ + ‖(1:Mat K n) + L t‖ ≤ _
  apply (add_le_add (add_le_add le_rfl (norm_add_le _ _)) (norm_add_le _ _)).trans
  rw [norm_neg]
  unfold M
  nlinarith [L.le_opNorm t,norm_nonneg (1:Mat K n),norm_nonneg t,norm_nonneg L]


end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

open CyclicForms.Journal.PrimeEval.Terminal
variable {p j : Ix.{u} n}

def mark (K : Type u) [Field K] [NumberField K] (p : Ix.{u} n) : Variables K n :=
  frame K n (Shrink.rowOne _ p)

def rowLinear (K : Type u) [Field K] [NumberField K] (p : Ix.{u} n) :
    Arch K n →L[ℝ] Mat K n :=
  LinearMap.toContinuousLinearMap {
    toFun x := Matrix.updateRow 0 p x
    map_add' x y := by
      apply Matrix.ext;intro i j
      by_cases h : i = p
      · subst i;simp
      simp [Matrix.updateRow_ne h]
    map_smul' r x := by
      apply Matrix.ext;intro i j
      by_cases h : i = p
      · subst i;simp
      simp [Matrix.updateRow_ne h]; exact (smul_zero (A:=realRing K) r).symm }

lemma rowLinear_eq (p : Ix.{u} n) (x : Arch K n) :
    1 + rowLinear K p (x - Shrink.rowOne _ p) = Matrix.updateRow 1 p x := by
  apply Matrix.ext;intro i j
  change (1 + Matrix.updateRow (0 : Mat K n) p (x - Shrink.rowOne _ p)) i j = _
  by_cases h : i = p
  · subst i
    rw [Matrix.add_apply,Matrix.updateRow_self,Matrix.updateRow_self,Pi.sub_apply,
      Shrink.rowOne,add_sub_cancel]
  simp [Matrix.updateRow_ne h]

lemma row_route (K : Type u) [Field K] [NumberField K] (p : Ix.{u} n) :
    ∃ R : Route K n (Variables K n), R.k (mark K p) = 1 ∧
      ∀ᶠ x in 𝓝 (mark K p),
        ((R.k x)⁻¹).val = Matrix.updateRow 1 p ((frame K n).symm x) := by
  let L := (rowLinear K p).comp (frame K n).symm.toContinuousLinearMap
  have h : ∀ᶠ x in 𝓝 (0 : Variables K n), IsUnit (1 + L x) := by
    exact ((continuous_const.add L.continuous).tendsto _).eventually
      (Units.isOpen.mem_nhds (by rw [map_zero,add_zero]; exact isUnit_one))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
  let P : ContDiffBump (mark K p) := ⟨r/2,r,by linarith,by linarith⟩
  let E (x : Variables K n) := 1 + L (P x • (x - mark K p))
  have hu (x : Variables K n) : IsUnit (E x) := by
    refine hr' (a:=P x • (x - mark K p)) ?_
    by_cases hx : dist x (mark K p) < r
    · rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg P.nonneg,←dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg P.le_one).trans_lt hx
    rw [P.zero_of_le_dist (le_of_not_gt hx),zero_smul]
    exact Metric.mem_ball_self hr
  let q (x) := (hu x).unit
  have he : ContDiff ℝ ∞ E := by
    have hd : ContDiff ℝ ∞ (fun x : Variables K n ↦ P x • (x - mark K p)) :=
      P.contDiff.smul (contDiff_id.sub contDiff_const)
    have hl : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Variables K n) (F:=Mat K n) L
    exact contDiff_const.add (hl.comp hd)
  let R : Route K n (Variables K n) := {
    k := fun x ↦ (q x)⁻¹
    front := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      have e : (fun y ↦ ((q y)⁻¹).val) = Ring.inverse ∘ E :=
        funext fun y ↦ (Ring.inverse_unit (q y)).symm
      rw [e]
      exact (contDiffAt_ringInverse ℝ (q x)).comp x he.contDiffAt
    back := by simp only [inv_inv];exact he }
  refine ⟨R,?_,?_⟩
  · change (q _)⁻¹ = 1
    apply inv_eq_one.mpr
    apply Units.ext
    change E _ = 1
    unfold E
    rw [sub_self,smul_zero (A:=Variables K n),map_zero,add_zero]
  filter_upwards [Metric.ball_mem_nhds (mark K p) P.rIn_pos] with x hx
  change (((q x)⁻¹)⁻¹).val = _
  rw [inv_inv]
  change E x = _
  unfold E
  rw [P.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),one_smul ℝ]
  change 1+rowLinear K p ((frame K n).symm (x-mark K p)) = _
  rw [map_sub,mark,ContinuousLinearEquiv.symm_apply_apply,rowLinear_eq]

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

open CyclicForms.Journal.PrimeEval.Terminal
variable {p j : Ix.{u} n} {a : Ambient K n}

lemma open_window (x : V) {U : Set V} (hU : U ∈ 𝓝 x) :
    ∃ P : Window V, P.f x = 1 ∧ (∀ y, P.f y = (‖P.f y‖:ℂ)) ∧
      ∀ y, P.f y ≠ 0 → y ∈ U := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hU
  let D : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
  let P : Window V := {
    f := Complex.ofRealCLM ∘ D
    smooth := Complex.ofRealCLM.contDiff.comp D.contDiff
    compact := D.hasCompactSupport.comp_left (map_zero _) }
  have h (y : V) : P.f y = (D y:ℂ) := rfl
  refine ⟨P,?_,?_,?_⟩
  · rw [h,D.one_of_mem_closedBall (Metric.mem_closedBall_self D.rIn_pos.le),Complex.ofReal_one]
  · intro y
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg D.nonneg]
  intro y hy
  by_contra h'
  have he' : r ≤ dist y x := le_of_not_gt fun e ↦ h' (he e)
  exact hy (by rw [h,D.zero_of_le_dist he',Complex.ofReal_zero])

structure Patch (p : Ix.{u} n) (U : Set (Ambient K n)) (R : Route K n (Variables K n))
    (P : Window (Variables K n)) : Prop where
  base : R.k (mark K p) = 1
  normal : P.f (mark K p) = 1
  positive : ∀ x, P.f x = (‖P.f x‖:ℂ)
  back : ∀ x, P.f x ≠ 0 → ((R.k x)⁻¹).val = Matrix.updateRow 1 p ((frame K n).symm x)
  small : ∀ x, P.f x ≠ 0 → (archPart K n (R.k x))⁻¹ ∈ U

lemma patch_exists (p : Ix.{u} n) {U : Set (Ambient K n)} (hU : U ∈ 𝓝 1) :
    ∃ R P, Patch p U R P := by
  obtain ⟨R,he,h⟩ := row_route K p
  have ht : Tendsto (fun x ↦ (archPart K n (R.k x))⁻¹) (𝓝 (mark K p)) (𝓝 1) := by
    simpa only [he,map_one,inv_one] using (route R).inv.tendsto (mark K p)
  obtain ⟨P,h₁,h₂,h₃⟩ := open_window (mark K p) (inter_mem h (ht hU))
  exact ⟨R,P,he,h₁,h₂,fun x hx ↦ (h₃ x hx).1,fun x hx ↦ (h₃ x hx).2⟩

lemma smooth_arch (K : Type u) [Field K] [NumberField K] (p : Ix.{u} n) :
    ∃ φ : Arch K n → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, φ x = (‖φ x‖:ℂ)) ∧ φ (Shrink.rowOne _ p) = 1 := by
  obtain ⟨P,h,h₀,_⟩ := open_window (mark K p) (Filter.univ_mem)
  have he : ContDiff ℝ ∞ (frame K n) := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Arch K n) (F:=Variables K n) (frame K n).toContinuousLinearMap
  exact ⟨P.f ∘ frame K n,P.smooth.comp he,
    P.compact.comp_homeomorph (frame K n).toHomeomorph,fun x ↦ h₀ _,h⟩

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

open CyclicForms.Journal.PrimeEval.Terminal FormTests
variable {p j : Ix.{u} n} {a : Ambient K n}

def finalArc (R : Route K n (Variables K n)) : Arc K n (Variables K n) where
  R := R
  C := fun _ ↦ 1
  cont := continuous_const
  growth := Bound.const _ (scale_pos 1).le

def innerArc (j : Ix.{u} n) (R : Route K n (Variables K n)) : Arc K n (Variables K n) where
  R := R
  C := shearAt j
  cont := (split K n).symm.continuous.comp
    (((col_cont j (idx j)).comp (frequency K n).continuous.neg).prodMk continuous_const)
  growth := shear_growth K j

lemma inner_stable (j : Ix.{u} n) (R : Route K n (Variables K n)) (t : Variables K n) :
    (split K n ((innerArc j R).C t)).2 = 1 ∧ level ((innerArc j R).C t) = 0 := by
  exact ⟨arch_pure _,level_upper (arch_upper (upper_col _ _ _))⟩

lemma final_stable (R : Route K n (Variables K n)) (t : Variables K n) :
    (split K n ((finalArc R).C t)).2 = 1 ∧ level ((finalArc R).C t) = 0 :=
  ⟨by simp [finalArc],level_one⟩

lemma inner_signal (ha : (split K n a).1 = 1) (hp : idx p+1 = idx j)
    (R : Route K n (Variables K n)) {q : Factor K n} (hq : Active (idx j) q) (y : Y.V) :
    Signal (innerArc j R) wh y (a * archPart K n q) 0 (frame K n (q.val p)) := by
  intro t g
  have e : modulate 0 t = 1 := by simp [modulate]
  rw [e,one_mul]
  exact shear_signal ha hp q hq t g y

lemma final_signal (R : Route K n (Variables K n)) (q : Factor K n) (p : Ix.{u} n) (y : Y.V) :
    Signal (finalArc R) wh y (a * archPart K n q)
      (frame K n (q.val p)) (frame K n (q.val p)) := by
  intro t g
  change _ * wh y (_ * (1*g)) = _
  rw [one_mul]

lemma response_upper {m : ℕ} (B : Fin m → Arc K n V) (P : Fin m → Window V)
    (y : Y.V) (d g : Ambient K n) {u : Ambient K n} (hu : UnitUpper u) :
    response B P d wh y (u*g) = (datum K).phase u * response B P d wh y g := by
  simp only [response,spread,blend,mul_assoc u,wh_left _ hu,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only;ring)

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMCaps
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

open CyclicForms.Journal.PrimeEval.Terminal FormTests
variable {p j : Ix.{u} n} {a : Ambient K n} {m : ℕ}

abbrev Track (K : Type u) [Field K] [NumberField K] (n : ℕ) := Arc K n (Variables K n)
abbrev Film (K : Type u) [Field K] [NumberField K] (n : ℕ) := Window (Variables K n)

def CappedPair (x : X.V) (y : Y.V) (a d : Ambient K n) (U : Set (Ambient K n))
    (q : Factor K n) (z : ℂ) :=
  ∃ r : ℝ, 0 ≤ r ∧ ∃ c ∈ U, (r ≠ 0 → level (archPart K n q) = level c) ∧
    ∀ b, wh x (a * archPart K n q * b) * conj z =
      (r:ℂ) * (wh x (a*(c*b)) * conj (wh y (a*d)))

variable {x : X.V} {y : Y.V} {d : Ambient K n} {U W : Set (Ambient K n)}
    {B : Fin m → Track K n} {P : Fin m → Film K n}

def Fitted (x : X.V) (y : Y.V) (a d : Ambient K n) (U : Set (Ambient K n))
    (B : Fin m → Track K n) (P : Fin m → Film K n) :=
  response B P d wh y a = wh y (a*d) ∧
    ∀ q : Factor K n, Active m q →
      CappedPair x y a d U q (response B P d wh y (a * archPart K n q))

lemma fits_zero (hU : U ∈ 𝓝 1) (x : X.V) (y : Y.V) (a d : Ambient K n) (q : Factor K n) :
    CappedPair x y a d U q 0 :=
  ⟨0,le_rfl,1,mem_of_mem_nhds hU,fun h ↦ (h rfl).elim,fun _ ↦ by simp⟩

lemma move_pair (ha : (split K n a).1 = 1) (x : X.V) (y : Y.V) (d b : Ambient K n)
    (B : Fin m → Track K n) (P : Fin m → Film K n)
    (q k : Factor K n) {u : Factor K n} (hu : UnitUpper u) :
    wh x (a * archPart K n (u*(q*k)) * ((archPart K n k)⁻¹ * b)) *
      conj (response B P d wh y (a * archPart K n (u*(q*k)))) =
    wh x (a * archPart K n q * b) *
      conj (response B P d wh y (a * archPart K n q * archPart K n k)) := by
  let t := archPart K n u
  let s := a * archPart K n q
  let r := archPart K n k
  have e : a * archPart K n (u*(q*k)) = t * (s*r) := by
    unfold t s r
    rw [map_mul,map_mul,←mul_assoc a,(arch_commute ha _).eq]
    simp only [mul_assoc]
  have h : UnitUpper t := arch_upper hu
  have hn : (datum K).phase t * conj ((datum K).phase t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      show ‖(datum K).phase t‖ = 1 from (datum K).unit _];simp
  rw [e]
  change wh x (t*(s*r)*(r⁻¹*b))*_ = _
  rw [mul_assoc t,mul_assoc s,mul_inv_cancel_left,wh_left _ h,response_upper _ _ _ _ _ h,
    map_mul,mul_mul_mul_comm,hn,one_mul]

lemma fits_step (ha : (split K n a).1 = 1) (hU : U ∈ 𝓝 1)
    (hW : W*W ⊆ U) (h : Fitted x y a d W B P) (he : idx p = m)
    {R : Route K n (Variables K n)} {D : Film K n} (hd : Patch p W R D)
    (q : Factor K n) (hq : Active (m+1) q) :
    let w := frame K n (q.val p)
    CappedPair x y a d U q (D.f w * response B P d wh y
      (a * archPart K n q * archPart K n (R.k w))) := by
  intro w
  by_cases hz : D.f w = 0
  · rw [hz,zero_mul]; exact fits_zero hU _ _ _ _ _
  let k := R.k w
  have hk : (k⁻¹).val = Matrix.updateRow 1 p (q.val p) := by
    have e := hd.back _ hz
    simpa only [w,ContinuousLinearEquiv.symm_apply_apply] using e
  obtain ⟨u,hu,hu'⟩ := Shrink.correct (by rw [he];exact hq) hk
  rw [inv_inv,he] at hu'
  obtain ⟨r,hr,c,hc,hl,hf⟩ := h.2 _ hu'
  let l := archPart K n k
  refine ⟨‖D.f w‖ * r,mul_nonneg (norm_nonneg _) hr,
    c*l⁻¹,hW (Set.mul_mem_mul hc (hd.small _ hz)),?_,?_⟩
  · intro hn
    have h' := hl (right_ne_zero_of_mul hn)
    rw [map_mul,map_mul,level_add,level_upper (arch_upper hu),zero_add,level_add] at h'
    have h0 : level l + level l⁻¹ = 0 := by rw [←level_add,mul_inv_cancel,level_one]
    change level (archPart K n q) + level l = level c at h'
    rw [level_add,←h',add_assoc,h0,add_zero]
  intro b
  have h' := hf (l⁻¹*b)
  rw [move_pair ha _ _ _ _ _ _ q k hu,←mul_assoc c] at h'
  have hdw : conj (D.f w) = (‖D.f w‖ : ℂ) := (congrArg conj (hd.positive w)).trans (Complex.conj_ofReal _)
  rw [map_mul,hdw,Complex.ofReal_mul]
  change wh x _ * (_ * conj (response B P d wh y (a * archPart K n q * l))) = _
  rw [mul_left_comm,mul_assoc (‖D.f w‖:ℂ),h']


end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

open CyclicForms.Journal.PrimeEval.Terminal FormTests
variable {p j : Ix.{u} n} {a : Ambient K n} {m : ℕ}
    {x : X.V} {y : Y.V} {d : Ambient K n} {U W : Set (Ambient K n)}
    {B : Fin m → Track K n} {P : Fin m → Film K n}

lemma snoc_finite (hB : ConstantFinite B) (b : Track K n)
    (hb : ∀ t, (split K n (b.C t)).2 = 1 ∧ level (b.C t) = 0) :
    ConstantFinite (Fin.snoc B b) := by
  intro i
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last];exact hb
  | cast i => rw [Fin.snoc_castSucc];exact hB i

def ready (p : Ix.{u} n) (R : Route K n (Variables K n)) (D : Film K n)
    (B : Fin m → Track K n) (P : Fin m → Film K n) (a d : Ambient K n) (y : Y.V)
    (q : Factor K n) :=
  let w := frame K n (q.val p)
  D.f w * response B P d wh y (a * archPart K n q * archPart K n (R.k w))

lemma ready_one (h : Fitted x y a d W B P)
    {R : Route K n (Variables K n)} {D : Film K n} (hd : Patch p W R D) :
    ready p R D B P a d y 1 = wh y (a*d) := by
  change D.f (mark K p) * response B P d wh y
    (a * archPart K n 1 * archPart K n (R.k (mark K p))) = _
  rw [hd.normal,hd.base,map_one,mul_one,mul_one,one_mul,h.1]

lemma ready_inner (ha : (split K n a).1 = 1) (hy : OnUnitarySpectrum Y)
    (hp : idx p + 1 = idx j) (hj : idx j = m+1)
    (R : Route K n (Variables K n)) (D : Film K n)
    (B : Fin m → Track K n) (P : Fin m → Film K n) (d : Ambient K n) (y : Y.V)
    (q : Factor K n) (hq : Active (m+1) q) :
    response (Fin.snoc B (innerArc j R)) (Fin.snoc P D) d wh y (a*archPart K n q) =
    ready p R D B P a d y q := by
  rw [(carrier_wh (V:=Variables K n) hy).invert_raw _ _ _ _ _
    (frame K n (q.val p)) (by rw [Fin.snoc_last];exact inner_signal ha hp _ (by rw [hj];exact hq) _)]
  rw [Fin.snoc_last,Fin.snoc_comp_castSucc,Fin.snoc_comp_castSucc,Fin.snoc_last]
  rfl

lemma ready_final (hy : OnUnitarySpectrum Y) (p : Ix.{u} n)
    (R : Route K n (Variables K n)) (D : Film K n)
    (B : Fin m → Track K n) (P : Fin m → Film K n) (a d : Ambient K n) (y : Y.V)
    (q : Factor K n) :
    cut (Fin.snoc B (finalArc R)) (Fin.snoc P D) d wh y (a*archPart K n q)
      (frame K n (q.val p)) = ready p R D B P a d y q := by
  rw [(carrier_wh (V:=Variables K n) hy).invert _ _ _ _ _ _
    (frame K n (q.val p)) (by rw [Fin.snoc_last];exact final_signal _ _ _ _)]
  rw [Fin.snoc_last,Fin.snoc_comp_castSucc,Fin.snoc_comp_castSucc,Fin.snoc_last]
  rfl

theorem lower_patch (ha : (split K n a).1 = 1) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) (d : Ambient K n) {U : Set (Ambient K n)} (hU : U ∈ 𝓝 1)
    (m : ℕ) (hm : m < n) :
    ∃ (B : Fin m → Track K n) (P : Fin m → Film K n),
      ConstantFinite B ∧ Fitted x y a d U B P := by
  induction m generalizing U with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,fun i ↦ Fin.elim0 i,response_zero _ _ _ _ _,fun q hq ↦ ?_⟩
    have eq : q = 1 := Units.ext (Matrix.ext fun i j ↦ hq i j (.inl (Nat.zero_le _)))
    rw [eq,map_one,mul_one,response_zero]
    exact ⟨1,zero_le_one,1,mem_of_mem_nhds hU,fun _ ↦ by rw [map_one],
      fun _ ↦ by rw [map_one,mul_one,one_mul,Complex.ofReal_one,one_mul]⟩
  | succ m ih =>
    obtain ⟨W,ho,hw,he⟩ := exists_open_nhds_one_mul_subset hU
    obtain ⟨B,P,hB,hf⟩ := ih (ho.mem_nhds hw) (by omega)
    let p : Ix.{u} n := ⟨⟨m,by omega⟩⟩
    let j : Ix.{u} n := ⟨⟨m+1,hm⟩⟩
    obtain ⟨R,D,hd⟩ := patch_exists p (ho.mem_nhds hw)
    refine ⟨Fin.snoc B (innerArc j R),Fin.snoc P D,
      snoc_finite hB _ (inner_stable _ _),?_,?_⟩
    · have e := ready_inner (p:=p) (j:=j) ha hy rfl rfl R D B P d y 1 (fun _ _ _ ↦ rfl)
      rw [map_one,mul_one,ready_one hf hd] at e
      exact e
    intro q hq
    rw [ready_inner (p:=p) ha hy rfl rfl _ _ _ _ _ _ q hq]
    exact fits_step ha hU he hf rfl hd q hq

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

open CyclicForms.Journal.PrimeEval.Terminal
variable {p : Ix.{u} n} {a : Ambient K n} {m : ℕ} {U : Set (Ambient K n)}

theorem up_to_last (ha : (split K n a).1 = 1) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) (d : Ambient K n) (hU : U ∈ 𝓝 1) (hp : idx p+1 = n) :
    ∃ (B : Fin (idx p+1) → Track K n) (P : Fin (idx p+1) → Film K n),
      ConstantFinite B ∧ cut B P d wh y a (mark K p) = wh y (a*d) ∧
      ∀ q : Factor K n,
        CappedPair x y a d U q (cut B P d wh y (a * archPart K n q) (frame K n (q.val p))) := by
  obtain ⟨W,ho,hw,he⟩ := exists_open_nhds_one_mul_subset hU
  obtain ⟨B,P,hB,hf⟩ := lower_patch ha hy x y d (ho.mem_nhds hw) (idx p) (by omega)
  obtain ⟨R,D,hd⟩ := patch_exists p (ho.mem_nhds hw)
  refine ⟨Fin.snoc B (finalArc R),Fin.snoc P D,snoc_finite hB _ (final_stable _),?_,?_⟩
  · have e := ready_final hy p R D B P a d y 1
    rw [map_one,mul_one,ready_one hf hd] at e
    exact e
  intro q
  rw [ready_final hy]
  refine fits_step ha hU he hf rfl hd q ?_
  rw [hp]
  intro i j h
  have hi : idx i < n := i.down.isLt
  have hj : idx j < n := j.down.isLt
  omega

variable {S : Set (Place K)}

def combined (x : X.V) (y : Y.V) (b d : Ambient K n)
    (B : Fin (m+1) → Arc K n V) (P : Fin (m+1) → Window V) (g : Ambient K n) (w : V) :=
  wh x (g*b) * conj (cut B P d wh y g w)

structure Shaped (p : Ix.{u} n) (A : Anchor X S a) (D : Anchor Y S a)
    (B : Fin (m+1) → Track K n) (P : Fin (m+1) → Film K n) : Prop where
  stable : ConstantFinite B
  exact_at_one : combined A.x D.x A.b D.b B P a (mark K p) = 1
  small : ∀ q : Factor K n,
    let z := combined A.x D.x A.b D.b B P (a * archPart K n q) (frame K n (q.val p))
    0 ≤ z.re ∧ (z ≠ 0 → level (archPart K n q) ∈ Set.Icc (-1:ℝ) 1)

theorem shape (ha : (split K n a).1 = 1) (hy : OnUnitarySpectrum Y)
    (A : Anchor X S a) (D : Anchor Y S a)
    (hA : wh A.x (a*A.b) = 1) (hD : wh D.x (a*D.b) = 1) (hp : idx p+1 = n) :
    ∃ (B : Fin (idx p+1) → Track K n) (P : Fin (idx p+1) → Film K n),
      Shaped p A D B P := by
  let U := {g : Ambient K n | 0 < (wh A.x (a*(g*A.b))).re ∧ level g ∈ Set.Icc (-1:ℝ) 1}
  have hU : U ∈ 𝓝 1 := by
    have h : Continuous (fun g ↦ (wh A.x (a*(g*A.b))).re) :=
      Complex.continuous_re.comp ((wh_stage A.x).cont.comp
        (continuous_const.mul (continuous_id.mul continuous_const)))
    exact inter_mem ((h.tendsto _).eventually
      (lt_mem_nhds (show 0 < (wh A.x (a*(1*A.b))).re by rw [one_mul,hA];exact zero_lt_one)))
      ((level_cont.tendsto _).eventually (Icc_mem_nhds
        (by rw [level_one];norm_num) (by rw [level_one];norm_num)))
  obtain ⟨B,P,hB,he,hf⟩ := up_to_last ha hy A.x D.x D.b hU hp
  refine ⟨B,P,hB,?_,fun q ↦ ?_⟩
  · rw [combined,hA,he,hD,map_one,mul_one]
  obtain ⟨r,hr,c,hc,hl,H⟩ := hf q
  have e := H A.b
  rw [hD,map_one,mul_one] at e
  dsimp only [combined]
  rw [e]
  refine ⟨?_,fun hz ↦ ?_⟩
  · rw [Complex.re_ofReal_mul]
    exact mul_nonneg hr hc.1.le
  rw [hl (fun hr ↦ hz (by rw [hr,Complex.ofReal_zero,zero_mul]))]
  exact hc.2

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMTransport
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Angular Shrink
universe q
variable {V : Type q} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ} {S : Set (Place K)} {a b c : Ambient K n} {p : Ix.{u} n}
    {Y : ClassicalSpace K n} {T : Periodic.Test K n} (W : Periodic.Window)
    {R : Fin (m+1) → Angular.Arc K n V} (P : Fin (m+1) → Angular.Window V)
    {x : X.V} {y z : Y.V} {g h : Ambient K n}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma run_pure (hc : Pure c) (hR : ConstantFinite R)
    (t u : Fin (m+1) → V) : Pure (run R c t u) := by
  have H (k : ℕ) : Pure (Angular.chain R c t u k) := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      rw [Angular.chain]
      split
      · rw [Pure,map_mul,Prod.snd_mul,show (Periodic.split K n _).2 = 1 from ih,mul_one,
          Angular.Arc.atPoint,map_mul,Prod.snd_mul,(hR _ _).1,one_mul]
        exact congrArg Prod.snd ((Periodic.split K n).apply_symm_apply (_,1))
      exact ih
  exact H _

lemma combined_expand (b c : Ambient K n) (R : Fin (m+1) → Angular.Arc K n V)
    (g : Ambient K n) (w : V) :
    combined x y b c R P g w = ∫ t : Fin (m+1) → V,
      conj (modulate w (t (Fin.last m))) * (∫ u : Fin (m+1) → V,
        conj (tensor P t u) * Shrink.Pair x y g b (run R c t u)) := by
  simp only [combined,Angular.cut,Angular.spread,Angular.blend,←integral_conj,map_mul,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Shrink.Pair]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only;ring)

lemma combined_compare (he : Compare x y z g h)
    (hb : Pure b) (hc : Pure c) (hR : ConstantFinite R) (w : V) :
    combined x y b c R P g w = 0 ∨ (Periodic.level g = Periodic.level h ∧
      combined x y b c R P g w = combined x z b c R P h w) := by
  rcases he with h₀|⟨hl,H⟩
  · left
    rw [combined_expand]
    have e (t u : Fin (m+1) → V) := h₀ b (run R c t u) hb (run_pure hc hR t u)
    simp only [e,mul_zero,integral_zero]
  right
  refine ⟨hl,?_⟩
  rw [combined_expand,combined_expand]
  have e (t u : Fin (m+1) → V) := H b (run R c t u) hb (run_pure hc hR t u)
  simp only [e]

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Angular Shrink AdditiveBox Rankin.Stages BUFM.Fourier
variable {m : ℕ} {S : Set (Place K)} {a b c : Ambient K n} {p : Ix.{u} n}
    {Y : ClassicalSpace K n} {T : Periodic.Test K n} (W : Periodic.Window)
    {R : Fin (m+1) → Track K n} {P : Fin (m+1) → Film K n}
    {A : Anchor X S a} {B D : Anchor Y S a} {t : Width K}

abbrev linearFrame (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  (Angular.frame K n).toContinuousLinearMap

def profile (T : Periodic.Test K n) (p : Ix.{u} n)
    (A : Anchor X S a) (D : Anchor Y S a)
    (R : Fin (m+1) → Track K n) (P : Fin (m+1) → Film K n)
    (g : Ambient K n) :=
  T.eval (g.val p) * combined A.x D.x A.b D.b R P (a*g)
    (center (linearFrame K n) p g)

lemma folded_profile (T : Periodic.Test K n) (p : Ix.{u} n)
    (A : Anchor X S a) (D : Anchor Y S a)
    (R : Fin (m+1) → Track K n) (P : Fin (m+1) → Film K n)
    (s : ℝ) (g : Ambient K n) :
    folded T W (linearFrame K n) R P D.b p a A.b A.x D.x s g =
      W.lifted (Periodic.level a + Periodic.level g - s) * profile T p A D R P g := by
  rw [folded_formula,profile,combined,mul_assoc a g A.b]
  simp only [mul_assoc]

lemma profile_range (h : Shaped p A B R P) (e : D.b = B.b)
    (hD : Adapted p t A B D) (hn : Angular.Nonnegative T)
    (ht : ∀ g : Ambient K n, T.eval (g.val p) ≠ 0 → Gate S p t g)
    (g : Ambient K n) (hg : Standard S g) :
    0 ≤ (profile T p A D R P g).re ∧
      (profile T p A D R P g ≠ 0 → Periodic.level g ∈ Set.Icc (-1:ℝ) 1) := by
  rw [profile,e]
  by_cases hz : T.eval (g.val p) = 0
  · simp [hz]
  have H := combined_compare P (hD g hg (ht g hz).2) A.pure B.pure h.stable
    (center (linearFrame K n) p g)
  rcases H with H|⟨hl,H⟩
  · simp [H]
  have he : center (linearFrame K n) p g = Angular.frame K n ((Periodic.split K n g).1.val p) := by
    rw [center,arch_row];rfl
  rw [H,he,hn _,Complex.re_ofReal_mul]
  have hh := h.small (Periodic.split K n g).1
  refine ⟨mul_nonneg (norm_nonneg _) hh.1,fun h₀ ↦ ?_⟩
  rw [level_add,level_add] at hl
  rw [add_left_cancel hl]
  exact hh.2 (right_ne_zero_of_mul h₀)

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Angular Shrink AdditiveBox Rankin.Stages BUFM.Fourier
variable {m : ℕ} {S : Set (Place K)} {a : Ambient K n} {p : Ix.{u} n}
    {Y : ClassicalSpace K n} {T : Periodic.Test K n} (W : Periodic.Window)
    {R : Fin (m+1) → Track K n} {P : Fin (m+1) → Film K n}
    {A : Anchor X S a} {B D : Anchor Y S a} {t : Width K}

lemma adapted_at_one (h : Shaped p A B R P) (e : D.b = B.b)
    (hD : Adapted p t A B D) (hT : T.eval ((1:Ambient K n).val p) = 1) :
    profile T p A D R P 1 = 1 := by
  have ht := hD 1 (Standard.pure (by simp [Pure])) (gate_one _ _ _).2
  have hz : Shrink.inf (1 : Ambient K n) = 1 := by
    unfold Shrink.inf;rw [map_one]; exact map_one _
  rw [hz,mul_one] at ht
  rcases ht with h₀ | ⟨_,ht⟩
  · exact False.elim (mul_ne_zero A.nonzero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr D.nonzero)
      (h₀ A.b D.b A.pure D.pure))
  rw [profile,hT,mul_one,one_mul,e]
  have hc : center (linearFrame K n) p 1 = mark K p := by
    rw [center,arch_row,map_one];rfl
  rw [hc,←h.exact_at_one,combined_expand,combined_expand]
  have hh (s u : Fin (m+1) → Variables K n) :=
    ht A.b _ A.pure (run_pure B.pure h.stable s u)
  simp only [hh]

theorem folded_localized (hy : OnUnitarySpectrum Y)
    (h : Shaped p A B R P) (e : D.b = B.b) (hD : Adapted p t A B D)
    (hn : Angular.Nonnegative T) (hT : T.eval ((1:Ambient K n).val p) = 1)
    (ht : ∀ g : Ambient K n, T.eval (g.val p) ≠ 0 → Gate S p t g) :
    Localized S (folded T W (linearFrame K n) R P D.b p a A.b A.x D.x) W (Periodic.level a) := by
  refine ⟨folded_cont _ _ _ _ _ _ _ _ _ hy _ _,?_,?_⟩
  · refine ⟨Set.Icc (Periodic.level a-1) (Periodic.level a+1),isCompact_Icc,fun g hg ↦ ?_⟩
    have hh := profile_range h e hD hn ht g hg
    refine ⟨profile T p A D R P g,hh.1,fun h₀ ↦ ?_,fun s ↦ folded_profile _ _ _ _ _ _ _ _ _⟩
    obtain ⟨hl,hu⟩ := hh.2 h₀
    constructor <;> linarith
  rw [folded_profile,adapted_at_one h e hD hT,mul_one,level_one,add_zero,sub_self]
  exact W.positive

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Angular Shrink AdditiveBox Rankin.Stages BUFM.Fourier

/-- Equal-rank smoothed Rankin–Selberg estimate obtained entirely from
cuspidal periods and the Fourier localization at the identity. -/
theorem equal_packet (X Y : IntegralSpace K n) (hg : growth X = growth Y)
    (S : Set (Place K)) (hS : S.Finite) (hz : prepared X S) (hw : prepared Y S) :
    Packet (Estimate.normalize X) (Estimate.normalize Y).dual S
      (Isomorphic (K:=K) ⟨n,X⟩ ⟨n,Y⟩) := by
  have hx := Estimate.norm_unitary X
  have hy := Estimate.norm_unitary Y
  have hd := norm_dual Y
  have hX := unitary_admissible _ hx
  have hY := unitary_admissible _ hy
  have hL := unitary_admissible _ hd
  have hn : 0 < n := (Estimate.normalize X).positive
  let p := Ascent.Cell.last.{u} hn le_rfl
  have hp : idx p + 1 = n := Ascent.Cell.last_spec.{u} hn le_rfl
  obtain ⟨a,ha⟩ := aligned_exists S p hp
  obtain ⟨A₀⟩ := anchor ha.tuned hx hX hz.center
  obtain ⟨B₀⟩ := anchor ha.tuned hy hY hw.center
  obtain ⟨L⟩ := anchor ha.tuned hd hL hw.center.dual
  obtain ⟨A,hA⟩ := Shrink.normalize A₀
  obtain ⟨B,hB⟩ := Shrink.normalize B₀
  obtain ⟨t,D,e,_,ht⟩ := adapt hS ha A B
  obtain ⟨R,P,h⟩ := Angular.shape ha.arch hy A B hA hB hp
  obtain ⟨φ,hφ,hc,hφ₀,he⟩ := smooth_arch K p
  obtain ⟨T,hT,h₀,hT₁,hg'⟩ := test_exists hS t p φ hφ hc hφ₀ he
  let F := Ascent.fund K n
  let U : Rankin.Stages.Window (F.Q 1) := by
    rw [←F.J_final]
    exact F.cutJ 1 zero_lt_one hn
  let W := Periodic.standardWindow
  have hl := folded_localized W hy h e ht h₀ hT₁ hg'
  have hf := folded_fiber W (linearFrame K n) P F U (A.seed ha.tuned) (D.seed ha.tuned)
    (L.seed ha.tuned) ha hT (Standard.pure A.pure) (Standard.pure D.pure)
    hX hY hL h.stable h₀ hx hy hz.center hw.center
  obtain ⟨ψ,c,hψ,hh,hh'⟩ := folded_estimate F U T W (linearFrame K n)
    R P D.b hp ha.keeps h.stable h₀ A.balanced X Y hg A.x D.x
  exact Localized.packet F U hl hf le_rfl hψ hh hh'

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end
