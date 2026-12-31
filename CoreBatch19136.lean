import CoreBatch19133
import CoreBatch19124


-- KMSpherical
section


/-! # Operator norm estimates on bounded automorphic functions -/

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1300000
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

namespace Estimate
open Isobaric.Chamber CompactFamily

theorem translate {P A : Type*} [Nonempty P] [Fintype A] (f : P → ℂ) (s : P → A → P)
    {c : ℂ} (hb : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) (hn : ∃ x, f x ≠ 0)
    (he : ∀ x, (∑ i, f (s x i)) = c * f x) :
    ‖c‖ ≤ Fintype.card A := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨B,hB⟩ := hb
  have hd : BddAbove (Set.range fun y ↦ ‖f y‖) := ⟨B,by rintro _ ⟨y,rfl⟩;exact hB y⟩
  let M := ⨆ y, ‖f y‖
  have hu (y) : ‖f y‖ ≤ M := le_ciSup hd y
  have hm : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hx) (hu x)
  apply le_of_mul_le_mul_right _ hm
  unfold M
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  refine ciSup_le fun y ↦ ?_
  rw [← norm_mul,← he]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i ↦ ‖f (s y i)‖) M (fun i _ ↦ hu _)

lemma op (X : ClassicalSpace K n) (hb : X.UniformBounds) (v : Place K)
    {x : X.V} (h : x ≠ 0) {A : Type u} [Fintype A]
    (s : A → LocalGL n v) {c : Coefficient.{u}}
    (he : (∑ i, (functions X).localAt v (s i)) x = c • x) :
    ‖complexLift.symm c‖ ≤ Fintype.card A := by
  let f (g : Point K n) := complexLift.symm (atAdele X g x)
  refine translate f (fun g i ↦ (g.1,g.2 * onePlace v n (s i))) (hb x) ?_ ?_
  · by_contra! he'
    exact h (atAdele_separates X x fun g ↦ complexLift.symm.injective
      ((he' g).trans (map_zero _).symm))
  intro g
  have hk := congrArg (atAdele X g) he
  rw [LinearMap.sum_apply,map_sum,map_smul,smul_eq_mul] at hk
  have hh := congrArg complexLift.symm hk
  rw [map_sum,map_mul] at hh
  exact hh
end Estimate
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # Polynomial size of all spherical roots for bounded functions -/

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1300000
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

namespace Estimate
open Isobaric.Chamber

lemma eigen_bound (X : ClassicalSpace K n) (hb : X.UniformBounds) (v : Place K)
    (a : Ix.{u} n → ℂ) (h : (functions X).hecke v a)
    (j : ℕ) (hj : 0 < j) (hn : j ≤ Fintype.card (Ix.{u} n)) :
    ‖(Finset.univ.val.map a).esymm j‖ ≤ (Primes.norm v : ℝ) ^ (n+n^2) := by
  obtain ⟨x,hx,_,hs⟩ := h
  obtain ⟨D,A,_,R,he⟩ := hs j hj hn
  have ha := op X hb v hx R.line he
  have hq : 2 ≤ Fintype.card (panel v).K := by
    rw [PlaceRing.size]
    exact Completions.positive_norm v
  have hA : Fintype.card A ≤ Primes.norm v ^ (n+n^2) := by
    rw [Fintype.card_congr (enumeration R)]
    simpa only [PlaceRing.size,Ix,Fintype.card_ulift,Fintype.card_fin] using
      Rankin.Size.chart (ι:=Ix.{u} n) hq j
  let w := ComplexRoots.root complexLift.{u}.toRingHom v
  have hw : 1 ≤ ‖complexLift.symm w.val‖ := by
    change 1 ≤ ‖((Real.sqrt (Primes.norm v:ℝ)) : ℂ)‖
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.one_le_sqrt]
    exact_mod_cast (Completions.positive_norm v).le
  simp only [Isobaric.sphericalValues,map_mul,map_pow,Finset.esymm_map_val,map_sum,map_prod,
    RingEquiv.symm_apply_apply,norm_mul,norm_pow] at ha
  rw [Finset.esymm_map_val]
  exact (le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hw)) ha).trans
    (by exact_mod_cast hA)

theorem roots (X : ClassicalSpace K n) (hb : X.UniformBounds) (v : Place K)
    (a : Ix.{u} n → ℂ) (h : (functions X).hecke v a) (i : Ix.{u} n) :
    ‖a i‖ ≤ (Primes.norm v : ℝ) ^ (n+(n+n^2)) := by
  have hq : 2 ≤ Primes.norm v := Completions.positive_norm v
  rcases le_total ‖a i‖ 1 with h'|h'
  · exact h'.trans (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Primes.norm v)))
  have hc : (Finset.univ.val.map a).card = n := by simp [Ix]
  have hh := Rankin.Size.cauchy (M:=(Primes.norm v : ℝ) ^ (n+n^2)) _
    (by positivity) (fun j hj hn ↦ eigen_bound X hb v a h j hj (by simpa using hn))
    (Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩) h'
  rw [hc] at hh
  rw [pow_add]
  apply hh.trans
  gcongr
  exact_mod_cast ((Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_left hq n))
end Estimate
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMRadius
section

/-! # Vanishing of the central radius detected at a single archimedean point -/

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1300000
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

namespace Estimate
open Modulus
lemma radial_mul (y z : InfinitePlace K → ℝ) :
    Modulus.ray (y+z) = Modulus.ray y * Modulus.ray z := by
  apply Subtype.ext
  funext s
  apply Units.ext
  change Complex.exp ((↑(y (Modulus.place s) + z (Modulus.place s))) : ℂ) = _ * _
  rw [Complex.ofReal_add,Complex.exp_add]
  rfl

def radiusLog (C : ClassChar K) : (InfinitePlace K → ℝ) →+ ℝ where
  toFun y := Real.log ‖(C.inf (Modulus.ray y)).val‖
  map_zero' := by
    have h : Modulus.ray (0 : InfinitePlace K → ℝ) = 1 := by
      apply Subtype.ext
      funext s
      apply Units.ext
      exact Complex.exp_zero
    rw [h,map_one,Units.val_one,norm_one,Real.log_one]
  map_add' y z := by
    rw [radial_mul,map_mul,Units.val_mul,norm_mul]
    exact Real.log_mul (norm_ne_zero_iff.mpr (Units.ne_zero _))
      (norm_ne_zero_iff.mpr (Units.ne_zero _))

lemma cont_radial : Continuous (Modulus.ray (K:=K)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro s
  apply Units.continuous_iff.mpr
  have h : Continuous (fun y : InfinitePlace K → ℝ ↦
      ((Modulus.ray y).val s).val) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_apply _))
  refine ⟨h,?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact h.inv₀ fun y ↦ (Units.ne_zero _)

def linearRadius (C : ClassChar K) : (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ :=
  (AddMonoidHom.toRealLinearMap (radiusLog C)
    ((Units.continuous_val.comp (C.arch.comp cont_radial)).norm.log
      (fun _ ↦ norm_ne_zero_iff.mpr (Units.ne_zero _)))).toLinearMap

lemma at_two (C : ClassChar K) :
    Real.log ‖(C.full (archTwo K)).val‖ = Real.log 2 * linearRadius C 1 := by
  have h : (archTwo K).2 = Modulus.ray (Real.log 2 • (1 : InfinitePlace K → ℝ)) := by
    apply Subtype.ext
    funext s
    apply Units.ext
    change s 2 = Complex.exp (((Real.log 2 * 1 : ℝ) : ℂ))
    rw [map_ofNat,mul_one,← Complex.ofReal_exp,Real.exp_log (by norm_num)]
    norm_num
  change Real.log ‖(C.fin 1 * C.inf (archTwo K).2).val‖ = _
  rw [map_one,one_mul,h]
  exact (linearRadius C).map_smul (Real.log 2) 1

lemma unitary (C : ClassChar K) (hz : Real.log ‖(C.full (archTwo K)).val‖ = 0) :
    IsUnitary C := by
  rw [at_two] at hz
  have h := (mul_eq_zero.mp hz).resolve_left (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hu (x : (𝓞 K)ˣ) :
      linearRadius C (fun w ↦ Real.log (w (algebraMap (𝓞 K) K x.val))) = 0 := by
    rw [← log_diagonal]
    change Real.log ‖(C.inf (Modulus.ray _)).val‖ = 0
    rw [← Modulus.positive_norm,← inv_eq_of_mul_eq_one_right (C.principal _),Units.val_inv_eq_inv_val,
      norm_inv,unit_norm C.smooth,inv_one,Real.log_one]
  have he (x : Infinity.components K) : ‖(C.inf x).val‖ = 1 := by
    have hl : Real.log ‖(C.inf (Modulus.ray (logarithms x))).val‖ = 0 :=
      vanish _ h hu _
    rw [← Modulus.positive_norm] at hl
    exact Real.log_injOn_pos (norm_pos_iff.mpr (Units.ne_zero _)) (show (0:ℝ)<1 by norm_num)
      (hl.trans Real.log_one.symm)
  rintro ⟨t,x⟩
  change ‖(C.fin t * C.inf x).val‖ = _
  rw [Units.val_mul,norm_mul,finite_part C he,he,one_mul]
end Estimate
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
/-! # Bounds for both Satake roots and their inverses after the central real twist -/

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1300000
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

namespace Estimate
open Rankin.Euler

theorem bounded (X : ClassicalSpace K n) (h : growth X.ordinary = 0) : OnUnitarySpectrum X := by
  obtain ⟨ω,hω⟩ := ClassicalSpace.central X
  refine ⟨ω,hω,?_⟩
  let C := hω.split X.discrete
  have e : C.full = ω := by
    ext1 a
    change ω (a.1,1) * ω (1,a.2) = ω _
    rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]
  rw [Mirror.growth_central hω] at h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast X.positive.ne'
  rw [div_eq_zero_iff,neg_eq_zero] at h
  rw [← e]
  exact unitary C (by rw [e];exact h.resolve_right hn)

def normalize (X : IntegralSpace K n) := X.read.twist (Modulus.power K (Incomplete.rate X))

theorem norm_unitary (X : IntegralSpace K n) : OnUnitarySpectrum (normalize X) := by
  apply bounded
  rw [normalize,Mirror.growth_twist,Incomplete.rate]
  have hK : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change growth X - _ = 0
  rw [div_mul_cancel₀ _ (by positivity),sub_self]

lemma norm_hecke (X : IntegralSpace K n) (S : Set (Place K))
    (a : (Sᶜ : Set (Place K)) → Ix.{u} n → ℂ)
    (ha : ∀ v, (functions X.read).hecke v.val (a v)) (v : (Sᶜ : Set (Place K))) :
    (functions (normalize X)).hecke v.val (centered a (lengths S) (Incomplete.rate X) v) := by
  have h := Mirror.twist_hecke X.read _ v.val (units_power _ (Incomplete.rate X)) (a v) (ha v)
  rw [prime_power] at h
  let r := Incomplete.rate X
  let q := (Primes.norm v.val:ℝ)
  have hq : 0 < q := by
    unfold q
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (PrimeSums.two_le v.val))
  have he : centered a (lengths S) r v =
      (fun i => (normPower v.val r).val * a v i) := by
    funext i
    change a v i * Complex.exp _ = ((q ^ (-r) : ℝ) : ℂ) * a v i
    rw [mul_comm,Real.rpow_def_of_pos hq,Complex.ofReal_exp,Complex.ofReal_mul]
    rfl
  rw [he]
  exact h

theorem bounds (X : IntegralSpace K n) (S : Set (Place K))
    (a : (Sᶜ : Set (Place K)) → Ix.{u} n → ℂ)
    (ha : ∀ v, (functions X.read).hecke v.val (a v)) (v : (Sᶜ : Set (Place K))) (i : Ix.{u} n) :
    let b := centered a (lengths S) (Incomplete.rate X) v i
    ‖b‖ ≤ (Primes.norm v.val : ℝ) ^ (n+(n+n^2)) ∧
      ‖b⁻¹‖ ≤ (Primes.norm v.val : ℝ) ^ (n+(n+n^2)) := by
  obtain ⟨ω,hω,hu⟩ := norm_unitary X
  have hv := norm_hecke X S a ha v
  have hi (z) : ‖(ω⁻¹ z).val‖ = 1 := by
    rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val,norm_inv,hu,inv_one]
  exact ⟨roots _ (ClassicalSpace.bounded_of_unitary _ hω hu) _ _ hv _,
    roots _ (ClassicalSpace.bounded_of_unitary _ (Mirror.dual_central hω) hi) _ _
      (Mirror.dual_hecke _ _ _ hv) _⟩
end Estimate
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMConvergence
section

/-! # Absolute convergence for the double sequence of prime powers -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 880000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Size
open Euler Laplace
open scoped Classical
universe u v t
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
  {I : Type v} [Fintype I] {J : Type t} [Fintype J]

lemma decay {q : ℝ} (hq : 2 ≤ q) {x y : ℂ} {m n : ℕ} (hx : ‖x‖ ≤ q ^ m)
    (hy : ‖y⁻¹‖ ≤ q ^ n) {z : ℂ} (hz : z.re < - ((m+n:ℕ):ℝ) - 2) :
    ‖x/y * Complex.exp (Real.log q * z)‖ ≤ q ^ (-(2:ℝ)) := by
  have hp : 0 < q := by linarith
  rw [div_eq_mul_inv,norm_mul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,← Real.rpow_def_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hx hy (norm_nonneg _) (pow_nonneg hp.le _))
    (Real.rpow_nonneg hp.le _)).trans ?_
  rw [← pow_add,← Real.rpow_natCast,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

lemma power_decay {q : ℝ} (hq : 2 ≤ q) {x : ℂ} (hx : ‖x‖ ≤ q ^ (-(2:ℝ))) (a : ℕ) :
    ‖x ^ a / (a:ℂ)‖ ≤ q ^ (-(2:ℝ)) * ((1:ℝ)/2) ^ (a-1) := by
  have hp : 0 < q := by linarith
  have hq' : q ^ (-(2:ℝ)) ≤ (1:ℝ)/2 := by
    rw [Real.rpow_neg hp.le,Real.rpow_two]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  cases a with
  | zero => simp; positivity
  | succ a =>
    rw [norm_div,norm_pow,pow_succ',Complex.norm_natCast,Nat.succ_sub_one]
    exact (div_le_self (by positivity) (by push_cast; linarith)).trans
      (mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) (hx.trans hq') _)
        (by positivity) (by positivity))

lemma whole {a : ↥(Sᶜ : Set (Place K)) → I → ℂ} {b : ↥(Sᶜ : Set (Place K)) → J → ℂ}
    {m n : ℕ} (ha : ∀ w i, ‖a w i‖ ≤ (Primes.norm w.val : ℝ) ^ m)
    (hb : ∀ w j, ‖(b w j)⁻¹‖ ≤ (Primes.norm w.val : ℝ) ^ n)
    {z : ℂ} (hz : z.re < - ((m+n:ℕ):ℝ) - 2) :
    Summable (term (coeff a b) (weight (lengths S)) z) := by
  let g (k : ℕ) := ((1:ℝ)/2) ^ (k-1)
  have h : Summable g := by
    apply (summable_nat_add_iff 1).mp
    simpa [g] using summable_geometric_of_lt_one (r:=(1:ℝ)/2) (by norm_num) (by norm_num)
  have hf := (PrimeSums.summable_absNorm_rpow_neg (K:=K) (show (1:ℝ)<2 by norm_num)).subtype Sᶜ
  have hg := hf.mul_of_nonneg h (fun _ ↦ by dsimp; positivity)
    (fun _ ↦ by unfold g; positivity)
  refine Summable.of_norm_bounded _ ((hg.mul_left (Fintype.card J:ℝ)).mul_left
    (Fintype.card I:ℝ)) ?_
  rintro ⟨w,k⟩
  have hq : 2 ≤ (Primes.norm w.val : ℝ) := by exact_mod_cast PrimeSums.two_le w.val
  rw [term_coeff]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  intro i _
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  intro j _
  exact power_decay hq (decay hq (ha w i) (hb w j) hz) k

end BUFM.PositiveBG.Rankin.Size
end
/-! # Initial absolute convergence for Rankin pairs of equal growth -/

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1300000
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

namespace Estimate
open Rankin.Euler Rankin.Laplace
open Rankin
variable {m : ℕ}

def leftEnd (n m : ℕ) : ℝ := - ((n + (n+n^2) + (m+(m+m^2)):ℕ) : ℝ) - 2

theorem converges (X : IntegralSpace K n) (Y : IntegralSpace K m)
    (he : growth X = growth Y) (S : Set (Place K))
    (a : ↥(Sᶜ : Set (Place K)) → Ix.{u} n → ℂ) (b : ↥(Sᶜ : Set (Place K)) → Ix.{u} m → ℂ)
    (ha : ∀ v, (functions X.read).hecke v.val (a v))
    (hb : ∀ v, (functions Y.read).hecke v.val (b v))
    {z : ℂ} (hz : z.re < leftEnd n m) :
    Summable (term (coeff a b) (Euler.weight (lengths S)) z) := by
  rw [← coeff_center a b (lengths S) (Incomplete.rate X)]
  apply Size.whole (m:=n + (n+n^2)) (n:=m+(m+m^2)) _ _ hz
  · exact fun v i ↦ (bounds X S a ha v i).1
  rw [Incomplete.rate_eq he]
  exact fun v i ↦ (bounds Y S b hb v i).2

end Estimate
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMUnfold
section


/-! # Recovering analytic continuation from local tests on the initial real ray -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Tests
open Laplace Filter Topology Set
open scoped Classical
variable {a b : ℝ} {f g : ℂ → ℂ}

lemma half_connected (b : ℝ) : IsPreconnected (half b) := by
  apply Convex.isPreconnected
  intro x hx y hy r s hr hs e
  change x.re < b at hx
  change y.re < b at hy
  change (r • x + s • y).re < b
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [zero_add] at e
    subst s
    simpa using hy
  nlinarith [mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hs,
    congrArg (· * b) e]

lemma real_unique (hf : AnalyticOnNhd ℂ f (half b)) (hg : AnalyticOnNhd ℂ g (half b))
    (e : ∀ᶠ t : ℝ in atBot, f t = g t) : EqOn f g (half b) := by
  obtain ⟨s,hs⟩ := eventually_atBot.1 e
  obtain ⟨r,hr⟩ := exists_lt (min s b)
  have h : Tendsto Complex.ofReal (𝓝[<] r) (𝓝[≠] (r:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e ↦ (show x < r from hx).ne (Complex.ofReal_injective e)
  apply hf.eqOn_of_preconnected_of_frequently_eq hg (half_connected b)
    (half_mem (lt_of_lt_of_le hr (min_le_right _ _)))
  apply h.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hs x ((show x < r from hx).le.trans (hr.le.trans (min_le_left _ _)))

structure Test (f : ℂ → ℂ) where
  num : ℂ → ℂ
  den : ℂ → ℂ
  num_analytic : AnalyticOnNhd ℂ num (half 0)
  den_analytic : AnalyticOnNhd ℂ den (half 0)
  anchor : ∀ᶠ t : ℝ in atBot, num t = f t * den t

namespace Test

lemma agree (A B : Test f) {z : ℂ} (hz : z ∈ half 0) :
    A.num z * B.den z = B.num z * A.den z := by
  refine real_unique (f:=A.num * B.den) (g:=B.num * A.den)
    (A.num_analytic.mul B.den_analytic) (B.num_analytic.mul A.den_analytic) ?_ hz
  filter_upwards [A.anchor,B.anchor] with t ha hb
  simp only [Pi.mul_apply,ha,hb]
  ring

lemma near (A : Test f) (hf : AnalyticOnNhd ℂ f (half b)) (hb : b < 0)
    {z : ℂ} (hz : z ∈ half b) : A.num z = f z * A.den z := by
  have h : half b ⊆ half 0 := fun _ e ↦ lt_trans e hb
  exact real_unique (g:=f*A.den) (A.num_analytic.mono h) (hf.mul (A.den_analytic.mono h))
    A.anchor hz

def extend (f : ℂ → ℂ) (z : ℂ) :=
  if h : ∃ A : Test f, A.den z ≠ 0 then h.choose.num z / h.choose.den z else f z

lemma initial (hf : AnalyticOnNhd ℂ f (half b)) (hb : b < 0)
    {z : ℂ} (hz : z ∈ half b) : extend f z = f z := by
  unfold extend
  split
  next h => exact (div_eq_iff h.choose_spec).mpr (near _ hf hb hz)
  rfl

theorem along (h : ∀ x : ℝ, x < 0 → ∃ A : Test f, A.den x ≠ 0) : Along (extend f) 0 := by
  intro x hx
  obtain ⟨A,ha⟩ := h x hx
  have hh := half_mem hx
  have hd := A.den_analytic _ hh
  refine ((A.num_analytic _ hh).div hd ha).congr ?_
  filter_upwards [(half_open _).mem_nhds hh,hd.continuousAt.eventually_ne ha] with z hz hn
  have he : ∃ B : Test f, B.den z ≠ 0 := ⟨A,hn⟩
  rw [extend,dif_pos he]
  exact (div_eq_div_iff hn he.choose_spec).mpr (agree _ _ hz)

end Test
end BUFM.PositiveBG.Rankin.Tests
end
/-! # Recovering analytic continuation from local tests on the initial real ray -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Tests
open Laplace Filter Topology Set
universe u
variable {I : Type u} {a : I → ℂ} {w : I → ℝ} {y : ℝ}

def product (a : I → ℂ) (w : I → ℝ) (z : ℂ) := Complex.exp (series a w z)

def Products (f : ℂ → ℂ) : Prop := ∀ x : ℝ, x < 0 → ∃ A : Test f, A.den x ≠ 0

theorem regular (hw : 0 ≤ w) (hy : y < 0) (ha : Summable (term a w y))
    (h : Products (product a w)) : Regular a w := by
  refine ⟨_,Test.along h,y,fun z hz ↦ ⟨summable hw ha hz,?_⟩⟩
  exact Test.initial (f:=product a w) (fun _ e ↦ (analytic hw ha e).cexp) hy hz

theorem atMost (hw : 0 ≤ w) (hy : y < -1) (ha : Summable (term a w y))
    (h : Products (divisor * product a w)) : AtMost a w := by
  refine ⟨_,Test.along h,y,fun z hz ↦ ⟨summable hw ha hz,?_⟩⟩
  have he : AnalyticOnNhd ℂ (divisor * product a w) (half y) :=
    fun _ e ↦ (divisor_analytic _).mul (analytic hw ha e).cexp
  rw [Pi.div_apply, Test.initial he (hy.trans (by norm_num)) hz, Pi.mul_apply,
    mul_div_cancel_left₀ _ (divisor_ne (lt_trans hz hy))]
  rfl

end BUFM.PositiveBG.Rankin.Tests
end
/-! # Mellin transforms of measurable densities -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Tests
open Laplace Filter Topology Set
universe u
open MeasureTheory
open scoped Classical

lemma exp_bound {a t h r : ℝ} (ht : |t-a| < r) :
    Real.exp (t*h) * |h| * r ≤ Real.exp ((a+2*r)*h) + Real.exp ((a-2*r)*h) := by
  have H : Real.exp (t*h) * |h| * r ≤ Real.exp (t*h + |h| *r) := by
    rw [Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (|h| * r)])
      (Real.exp_pos _).le
  have hh := abs_lt.mp ht
  rcases le_total 0 h with h₀|h₀
  · refine le_trans H <| le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    rw [abs_of_nonneg h₀]
    nlinarith [mul_le_mul_of_nonneg_right hh.2.le h₀]
  refine le_trans H <| le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
  rw [abs_of_nonpos h₀]
  nlinarith [mul_le_mul_of_nonpos_right hh.1.le h₀]

structure Density where
  Ω : Type u
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  height : Ω → ℝ
  value : Ω → ℂ
  height_meas : Measurable height
  value_meas : Measurable value
  bound : ∀ t : ℝ, t < 0 →
    Integrable (fun x ↦ ‖value x‖ * Real.exp (t * height x)) μ

namespace Density
attribute [instance] meas
variable (A : Density.{u})

def kernel (z : ℂ) (x : A.Ω) := A.value x * Complex.exp (z * (A.height x : ℂ))
def transform (z : ℂ) := ∫ x, A.kernel z x ∂A.μ

lemma kernel_norm (z : ℂ) (x : A.Ω) :
    ‖A.kernel z x‖ = ‖A.value x‖ * Real.exp (z.re * A.height x) := by
  simp [kernel, norm_mul, Complex.norm_exp, Complex.mul_re]

lemma measurable (z : ℂ) : Measurable (A.kernel z) :=
  A.value_meas.mul (measurable_const.mul (Complex.measurable_ofReal.comp A.height_meas)).cexp

lemma integrable {z : ℂ} (hz : z ∈ half 0) : Integrable (A.kernel z) A.μ :=
  (A.bound z.re hz).mono' (A.measurable z).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (A.kernel_norm z x).le)

lemma diff {z : ℂ} (hz : z ∈ half 0) : DifferentiableAt ℂ A.transform z := by
  let r := -z.re / 3
  change z.re < 0 at hz
  have hr : 0 < r := by unfold r; linarith
  have hu : z.re + 2*r < 0 := by unfold r; linarith
  have hl : z.re - 2*r < 0 := by linarith
  let G := fun w x ↦ A.kernel w x * (A.height x : ℂ)
  have hm : AEStronglyMeasurable (G z) A.μ :=
    ((A.measurable z).mul (Complex.measurable_ofReal.comp A.height_meas)).aestronglyMeasurable
  have B := ((A.bound _ hu).add (A.bound _ hl)).div_const r
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=A.kernel) (F':=G) hr (Eventually.of_forall fun w ↦
      (A.measurable w).aestronglyMeasurable) (A.integrable hz) hm ?_ B ?_).2.differentiableAt
  · refine Eventually.of_forall fun x w hw ↦ ?_
    have ht : |w.re - z.re| < r := by
      rw [← Complex.sub_re]
      apply lt_of_le_of_lt (Complex.abs_re_le_norm _)
      rwa [← dist_eq_norm,← Metric.mem_ball]
    rw [le_div_iff₀ hr]
    dsimp only [G, Pi.add_apply]
    rw [norm_mul, A.kernel_norm, Complex.norm_real, Real.norm_eq_abs, ← mul_add,
      mul_assoc, mul_assoc, ← mul_assoc (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (exp_bound ht) (norm_nonneg _)
  refine Eventually.of_forall fun x w _ ↦ ?_
  have H := ((((hasDerivAt_id' w).mul_const (A.height x:ℂ)).cexp).const_mul (A.value x))
  simpa only [G,kernel,one_mul,mul_assoc] using H

theorem analytic : AnalyticOnNhd ℂ A.transform (half 0) := by
  have h : DifferentiableOn ℂ A.transform (half 0) :=
    fun _ hz ↦ (A.diff hz).differentiableWithinAt
  exact fun _ hz ↦ h.analyticAt ((half_open _).mem_nhds hz)

end Density
end BUFM.PositiveBG.Rankin.Tests
end
/-! # Unfolding on the real axis -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Tests
open Laplace Filter Topology Set
universe u
universe v w t
open Euler

/-- Real-variable integral identities. Here x is an arbitrary positive real and
the local choices may depend on x. B has the x=1 residue term removed. -/
def Unfolds {V : Type v} (F : ℝ → V → ℂ) (diag : Prop) : Prop :=
  ∀ x : ℝ, 0 < x → ∃ (B J : Density.{u}) (c : ℂ), (¬ diag → c = 0) ∧
    J.transform (-x) ≠ 0 ∧ ∀ᶠ s : ℝ in atTop,
      B.transform (-s) + c / ((s:ℂ)-1) = (∏' v, F s v) * J.transform (-s)

variable {V : Type v} {I : Type w} {J : Type t} [Fintype I] [Fintype J]
    {a : V → I → ℂ} {b : V → J → ℂ} {p : V → ℝ} {y : ℝ}

lemma far (hp : ∀ v, 0 < p v) (ha : Converges a b p y) :
    ∀ᶠ t : ℝ in atBot, ∏' v, family a b p (-t) v = Tests.product (coeff a b) (weight p) t := by
  filter_upwards [eventually_lt_atBot y] with t ht
  simpa only [family,neg_neg] using (Euler.product hp ha ht).tprod_eq

theorem from_cross (hp : ∀ v, 0 < p v) (hy : y < 0) (ha : Converges a b p y)
    (h : Unfolds.{u} (family a b p) False) : Regular (coeff a b) (weight p) := by
  obtain ⟨z,hz⟩ := exists_lt y
  refine regular (weight_nonneg hp) (hz.trans hy) (ha z hz) ?_
  intro x hx
  obtain ⟨B,J,c,hc,hx',ht⟩ := h (-x) (neg_pos.mpr hx)
  simp only [Complex.ofReal_neg,neg_neg,hc id,zero_div,add_zero] at hx' ht
  refine ⟨⟨_,_,B.analytic,J.analytic,?_⟩,hx'⟩
  filter_upwards [far hp ha, tendsto_neg_atBot_atTop.eventually ht] with t ht h
  simpa only [Complex.ofReal_neg,neg_neg,ht] using h

theorem from_self (hp : ∀ v, 0 < p v) (hy : y < -1) (ha : Converges a a p y)
    (h : Unfolds.{u} (family a a p) True) : AtMost (coeff a a) (weight p) := by
  obtain ⟨z,hz⟩ := exists_lt y
  refine atMost (weight_nonneg hp) (hz.trans hy) (ha z hz) ?_
  intro x hx
  obtain ⟨B,J,c,_,hx',ht⟩ := h (-x) (neg_pos.mpr hx)
  rw [Complex.ofReal_neg,neg_neg] at hx'
  refine ⟨⟨fun z ↦ divisor z * B.transform z - c, J.transform,
    fun z h ↦ ((divisor_analytic z).mul (B.analytic z h)).sub analyticAt_const,
    J.analytic,?_⟩,hx'⟩
  filter_upwards [far hp ha,tendsto_neg_atBot_atTop.eventually ht,
    eventually_lt_atBot (-1:ℝ)] with t ht h hl
  have hd := divisor_ne (z:=(t:ℂ)) hl
  simp only [neg_neg, Complex.ofReal_neg,ht] at h
  have e : -(t:ℂ) - 1 = - divisor t := by unfold divisor; ring
  rw [e,div_neg,← sub_eq_add_neg] at h
  rw [Pi.mul_apply,mul_assoc,← h,mul_sub,mul_div_cancel₀ _ hd]

end BUFM.PositiveBG.Rankin.Tests
end

/-! # Reduction to real identities for unramified L-functions -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000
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


open Rankin
open Rankin.Euler

/-- Test-vector integral identities only on a real ray where the Euler factors
are absolutely convergent. Archimedean choices and every omitted prime
are included in the Mellin factor J of Tests.Unfolds. -/
structure RealIdentities.{a} : Prop where
  self : ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ} (X : IntegralSpace F r),
    Admissibility X.minimal →
    ∀ S : Set (Place F), S.Finite →
    ∀ α : (Sᶜ : Set (Place F)) → Ix.{a} r → ℂ,
    (∀ v, (functions X.read).hecke v.val (α v)) →
    Tests.Unfolds.{a} (rankinFactor α α) True
  cross : ∀ {F : Type a} [Field F] [NumberField F] {r t : ℕ}
    (X : IntegralSpace F r) (Y : IntegralSpace F t),
    Admissibility X.minimal → Admissibility Y.minimal →
    ¬ Isomorphic (K:=F) ⟨r,X⟩ ⟨t,Y⟩ → growth X = growth Y →
    ∀ S : Set (Place F), S.Finite →
    ∀ (α : (Sᶜ : Set (Place F)) → Ix.{a} r → ℂ)
      (β : (Sᶜ : Set (Place F)) → Ix.{a} t → ℂ),
    (∀ v, (functions X.read).hecke v.val (α v)) →
    (∀ v, (functions Y.read).hecke v.val (β v)) →
    Tests.Unfolds.{a} (rankinFactor α β) False

lemma Estimate.leftEnd_lt (r t : ℕ) : Estimate.leftEnd r t < -1 := by
  unfold leftEnd
  have hh : (0:ℝ) ≤ ((r + (r+r^2) + (t+(t+t^2)):ℕ) : ℝ) := by positivity
  linarith

theorem RealIdentities.continuation (R : RealIdentities.{u}) : RankinContinuation.{u} where
  self X hX S hs a ha := by
    apply Tests.from_self (lengths_pos S) (Estimate.leftEnd_lt _ _)
    · exact fun _ hz ↦ Estimate.converges X X rfl S a a ha ha hz
    rw [← Incomplete.rankin_eq]
    exact R.self X hX S hs a ha
  cross X Y hX hY hn he S hs a b ha hb := by
    apply Tests.from_cross (lengths_pos S) ((Estimate.leftEnd_lt _ _).trans (by norm_num))
    · exact fun _ hz ↦ Estimate.converges X Y he S a b ha hb hz
    rw [← Incomplete.rankin_eq]
    exact R.cross X Y hX hY hn he S hs a b ha hb

theorem RealIdentities.full (R : RealIdentities.{u}) : RankinSelberg.{u} :=
  R.continuation.full


end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMChamber
section



/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 400000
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
open Rankin Rankin.Chamber
open Rankin.Euler
variable {m : ℕ} {S : Set (Place K)}

structure Table (X : ClassicalSpace K n) (v : Place K) (W : Rankin.Chamber.V (Fin n)) : Prop where
  base : W 0 = 1
  action : ∀ a : Ix.{u} n → ℂ, (functions X).hecke v a → Pieri (fun i ↦ a ⟨i⟩) W

lemma root_product (a : Ix.{u} n → ℂ) (b : Ix.{u} m → ℂ) (z : ℂ) :
    Rankin.factor a b z =
      euler (fun i ↦ a ⟨i⟩) (fun j ↦ (b ⟨j⟩)⁻¹) z := by
  rw [Rankin.factor,Rankin.Chamber.euler,←Equiv.prod_comp (Equiv.ulift.{u} (α:=Fin n)).symm]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Equiv.prod_comp (Equiv.ulift.{u} (α:=Fin m)).symm]
  simp [div_eq_mul_inv];rfl

def abscissa (n : ℕ) : ℝ := ((n + (n+n^2) : ℕ) : ℝ) * 2 + 2

lemma disk {x y : ℂ} {s : ℝ} (v : ↥(Sᶜ : Set (Place K)))
    (hs : abscissa n < s) (hx : ‖x‖ ≤ (Primes.norm v.val : ℝ) ^ (n + (n+n^2)))
    (hy : ‖y‖ ≤ (Primes.norm v.val : ℝ) ^ (n + (n+n^2))) :
    ‖x‖ * ‖y‖ * ‖point (lengths S) (↑(-s)) v‖ < 1 := by
  have hq : 2 ≤ (Primes.norm v.val : ℝ) := by exact_mod_cast Completions.positive_norm v.val
  have he := Size.decay (z:=↑(-s)) hq hx (y:=y⁻¹) (n:=n + (n+n^2)) (by rwa [inv_inv]) (by
    rw [Complex.ofReal_re,Nat.cast_add]
    unfold abscissa at hs
    linarith)
  rw [div_inv_eq_mul,norm_mul,norm_mul] at he
  exact he.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))

lemma localSum (X : IntegralSpace K n) (Y : IntegralSpace K m)
    (he : growth X = growth Y)
    (a : ↥(Sᶜ : Set (Place K)) → Ix.{u} n → ℂ) (b : ↥(Sᶜ : Set (Place K)) → Ix.{u} m → ℂ)
    (ha : ∀ v, (functions X.read).hecke v.val (a v))
    (hb : ∀ v, (functions Y.read).hecke v.val (b v))
    (v : ↥(Sᶜ : Set (Place K))) {W : Rankin.Chamber.V (Fin n)} {U : Rankin.Chamber.V (Fin m)}
    (hW : Table (Estimate.normalize X) v.val W)
    (hU : Table ((Estimate.normalize Y).dual) v.val U)
    {s : ℝ} (hs : max (abscissa n) (abscissa m) < s) :
    HasSum (localValue W U (point (lengths S) (↑(-s)) v)) (rankinFactor a b s v) := by
  rw [Incomplete.rankin_eq,Rankin.Euler.same a b (lengths S) (Incomplete.rate X)]
  let A := centered a (lengths S) (Incomplete.rate X)
  let B := centered b (lengths S) (Incomplete.rate Y)
  have eh : centered b (lengths S) (Incomplete.rate X) = B := by
    rw [Incomplete.rate_eq he]
  rw [eh,Rankin.Euler.family,root_product]
  have hX := hW.action (A v) (Estimate.norm_hecke X S a ha v)
  have hY := hU.action _ (Mirror.dual_hecke _ _ (B v) (Estimate.norm_hecke Y S b hb v))
  exact hX.localValue_sum hY hW.base hU.base
    (fun i j ↦ disk v (lt_of_le_of_lt (le_max_left _ _) hs)
      (Estimate.bounds X S a ha v ⟨i⟩).1 (Estimate.bounds X S a ha v ⟨j⟩).1)
    (fun i j ↦ disk v (lt_of_le_of_lt (le_max_right _ _) hs)
      (Estimate.bounds Y S b hb v ⟨i⟩).2 (Estimate.bounds Y S b hb v ⟨j⟩).2)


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
set_option maxHeartbeats 540000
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
open Rankin Rankin.Chamber
open Rankin.Euler
variable {m : ℕ} {S : Set (Place K)}

def prepared (X : IntegralSpace K n) (S : Set (Place K)) : Prop :=
  ∀ v : ↥(Sᶜ : Set (Place K)), ∃ a, (functions X.read).hecke v.val a

def terms (W : ↥(Sᶜ : Set (Place K)) → Rankin.Chamber.V (Fin n))
    (U : ↥(Sᶜ : Set (Place K)) → Rankin.Chamber.V (Fin m))
    (s : ℝ) (l : ↥(Sᶜ : Set (Place K)) →₀ Shape (min n m)) : ℂ :=
  l.prod fun v ↦ localValue (W v) (U v) (point (lengths S) (↑(-s)) v)

/-- Unfolding on the real ray into a sum over effective dominant cocharacters
at the good primes. No Satake roots, Euler product, L-values, or continuation
statement occurs in the summation identity. -/
def Torus (X : IntegralSpace K n) (Y : IntegralSpace K m) (S : Set (Place K)) (diag : Prop) : Prop :=
  ∀ x : ℝ, 0 < x →
    ∃ (W : ↥(Sᶜ : Set (Place K)) → Rankin.Chamber.V (Fin n))
      (U : ↥(Sᶜ : Set (Place K)) → Rankin.Chamber.V (Fin m))
      (B J : Tests.Density.{u}) (c : ℂ),
    (∀ v, Table (Estimate.normalize X) v.val (W v)) ∧
    (∀ v, Table ((Estimate.normalize Y).dual) v.val (U v)) ∧
    (¬ diag → c = 0) ∧ J.transform (-x) ≠ 0 ∧ ∀ᶠ s : ℝ in atTop,
    ∃ y, HasSum (terms W U s) y ∧
      B.transform (-s) + c / ((s:ℂ)-1) = y * J.transform (-s)

theorem Torus.unfolds {X : IntegralSpace K n} {Y : IntegralSpace K m}
    {diag : Prop} (H : Torus X Y S diag) (he : growth X = growth Y)
    (a : ↥(Sᶜ : Set (Place K)) → Ix.{u} n → ℂ)
    (b : ↥(Sᶜ : Set (Place K)) → Ix.{u} m → ℂ)
    (ha : ∀ v, (functions X.read).hecke v.val (a v))
    (hb : ∀ v, (functions Y.read).hecke v.val (b v)) :
    Tests.Unfolds.{u} (rankinFactor a b) diag := by
  intro x hx
  obtain ⟨W,U,B,J,c,hW,hU,hc,hj,hz⟩ := H x hx
  refine ⟨B,J,c,hc,hj,?_⟩
  filter_upwards [hz,eventually_gt_atTop (max (abscissa n) (abscissa m))] with s hy hs
  obtain ⟨y,ht,heq⟩ := hy
  have hp : HasProd (rankinFactor a b s) y :=
    Restricted.euler_product (fun v ↦ localValue_zero (hW v).base (hU v).base)
      (fun v ↦ localSum X Y he a b ha hb v (hW v) (hU v) hs) ht
  rw [hp.tprod_eq]
  exact heq

structure Unfolding.{a} : Prop where
  self : ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ} (X : IntegralSpace F r),
    Admissibility X.minimal → ∀ S : Set (Place F), S.Finite → prepared X S →
      Torus X X S True
  cross : ∀ {F : Type a} [Field F] [NumberField F] {r t : ℕ}
    (X : IntegralSpace F r) (Y : IntegralSpace F t),
    Admissibility X.minimal → Admissibility Y.minimal →
    ¬ Isomorphic (K:=F) ⟨r,X⟩ ⟨t,Y⟩ → growth X = growth Y →
    ∀ S : Set (Place F), S.Finite → prepared X S → prepared Y S → Torus X Y S False

theorem Unfolding.identities (H : Unfolding.{u}) : RealIdentities.{u} where
  self X hX S hs a ha := (H.self X hX S hs (fun v ↦ ⟨a v,ha v⟩)).unfolds rfl a a ha ha
  cross X Y hX hY hn he S hs a b ha hb :=
    (H.cross X Y hX hY hn he S hs (fun v ↦ ⟨a v,ha v⟩)
      (fun v ↦ ⟨b v,hb v⟩)).unfolds he a b ha hb

theorem Unfolding.full (H : Unfolding.{u}) : RankinSelberg.{u} := H.identities.full


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMMinuscule
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Minuscule
open scoped Classical
open Finset Matrix Control Isobaric Isobaric.Chamber
open Chamber (Grid V Pieri inc es)
universe u
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
  {w : ℂˣ} {z : ι → ℂ} {j : ℕ} {l : Grid ι}
  {f : GL ι P.F → ℂ} {D : Places ι j}

def tor (P : Panel.Place.{u}) (l : Grid ι) : GL ι P.F :=
  P.fullTorus ι fun i ↦ P.uniformizer ^ l i

lemma tor_zero (P : Panel.Place.{u}) : tor P (0 : Grid ι) = 1 := by
  rw [tor,←map_one (P.fullTorus ι)]
  congr 1;ext i;simp

lemma tor_mul (P : Panel.Place.{u}) (l : Grid ι) (J : Finset ι) :
    tor P l * step P J = tor P (l + inc J) := by
  rw [tor,step,tor,←map_mul]
  congr 1
  ext i
  by_cases hi : i ∈ J <;> simp [vector,Chamber.inc_apply,hi,pow_add]

lemma tor_coeff (P : Panel.Place.{u}) (l : Grid ι) (u : GL ι P.F) (i k : ι) :
    (tor P l * u * (tor P l)⁻¹).val i k =
      P.π ^ l i * u.val i k * (P.π ^ l k)⁻¹ := by
  rw [tor,←map_inv,Units.val_mul,Units.val_mul,Panel.Place.torus_matrix,
    Panel.Place.torus_matrix,mul_diagonal,diagonal_mul,Pi.inv_apply,Units.val_inv_eq_inv_val]
  rfl

def IntegralUnit (P : Panel.Place.{u}) (u : GL ι P.F) : Prop :=
  (∀ i k, u.val i k ∈ P.O) ∧ (∀ i, u.val i i = 1) ∧ (∀ i k, k < i → u.val i k = 0)

lemma lift_neutral (P : Panel.Place.{u}) {J : Finset ι} (a : Digits P.K J) (hl : Antitone l) :
    IntegralUnit P (tor P l * (lifted P a).val * (tor P l)⁻¹) := by
  have low (i k : ι) (h : k ≤ i) : entry (liftDigits P a) i k = 0 := by
    by_contra hh
    exact (not_lt_of_ge h) (entry_of_nonzero hh).2
  have eq (i k : ι) (h : k < i) :
      (tor P l * (lifted P a).val * (tor P l)⁻¹).val i k = 0 := by
    rw [tor_coeff]
    change P.π ^ l i * (1 + entry (liftDigits P a)) i k * _ = 0
    rw [Matrix.add_apply,Matrix.one_apply_ne h.ne',low _ _ h.le];simp
  refine ⟨?_,?_,eq⟩
  · intro i k
    rcases le_or_gt i k with h | h
    · rw [tor_coeff,mul_right_comm]
      have he : P.π ^ l i * (P.π ^ l k)⁻¹ = P.π ^ (l i - l k) := by
        rw [pow_sub₀ _ P.nonzero (hl h)]
      rw [he]
      exact P.O.mul_mem (P.O.pow_mem P.integral _) (Panel.Place.hyp_entry (lifted P a).prop i k)
    rw [eq i k h];exact P.O.zero_mem
  intro i
  rw [tor_coeff]
  change P.π ^ l i * (1 + entry (liftDigits P a)) i i * _ = 1
  rw [Matrix.add_apply,Matrix.one_apply_eq,low _ _ le_rfl,add_zero,mul_one]
  exact mul_inv_cancel₀ (pow_ne_zero _ P.nonzero)

end BUFM.PositiveBG.Rankin.Minuscule
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Minuscule
open scoped Classical
open Finset Matrix Control Isobaric Isobaric.Chamber
open Chamber (Grid V Pieri inc es)
universe u
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
  {w : ℂˣ} {z : ι → ℂ} {j : ℕ} {l : Grid ι}
  {f : GL ι P.F → ℂ} {D : Places ι j}

def elementary (P : Panel.Place.{u}) {i k : ι} (h : i ≠ k) (x : P.F) : GL ι P.F :=
  ⟨transvection i k x,transvection i k (-x),
    by rw [transvection_mul_transvection_same _ _ h,add_neg_cancel,transvection_zero],
    by rw [transvection_mul_transvection_same _ _ h,neg_add_cancel,transvection_zero]⟩

lemma elementary_hyp (P : Panel.Place.{u}) {i k : ι} (h : i ≠ k)
    {x : P.F} (hx : x ∈ P.O) : elementary P h x ∈ P.hyp ι := by
  have ht (y : P.F) (hy : y ∈ P.O) (i' k' : ι) : transvection i k y i' k' ∈ P.O := by
    rw [transvection,Matrix.add_apply]
    apply P.O.add_mem (Panel.Place.hyp_entry ((P.hyp ι).one_mem) i' k')
    simp only [stdBasisMatrix,Matrix.of_apply]
    split
    · exact hy
    exact P.O.zero_mem
  exact hyp_iff.mpr ⟨ht _ hx,ht _ (P.O.neg_mem hx)⟩

lemma elementary_commute (P : Panel.Place.{u}) {i k : ι} (h : i ≠ k)
    {x : P.F} (h' : l i < l k) :
    elementary P h (x * P.π⁻¹) * tor P l =
      tor P l * elementary P h (x * P.π^(l k - (l i+1))) := by
  apply Units.ext
  ext r t
  rw [Units.val_mul,Units.val_mul,tor,Panel.Place.torus_matrix,mul_diagonal,diagonal_mul]
  change transvection i k (x * P.π⁻¹) r t * P.π ^ l t =
    P.π ^ l r * transvection i k (x * P.π^(l k - (l i+1))) r t
  simp only [transvection,Matrix.add_apply,stdBasisMatrix,Matrix.of_apply,Matrix.one_apply]
  split
  next e => subst t; simp [show ¬(i = r ∧ k = r) from fun e ↦ h (e.1.trans e.2.symm)]
  split
  next e =>
    obtain ⟨rfl,rfl⟩ := e
    rw [pow_sub₀ _ P.nonzero h',pow_succ]
    field_simp [P.nonzero]
    ring
  simp

structure Origin (P : Panel.Place.{u}) (f : GL ι P.F → ℂ) (b : ℂ) : Prop where
  unit : f 1 = b
  fixed : ∀ k : P.hyp ι, ∀ g, f (g * k.val) = f g
  neutral : ∀ u, IntegralUnit P u → ∀ g, f (u*g) = f g
  simple : ∀ i k : ι, ∀ h : i ⋖ k, ∃ (x : P.O) (c : ℂ), c ≠ 1 ∧
    ∀ g, f (elementary P h.lt.ne (x.val * P.π⁻¹) * g) = c * f g

abbrev Generic (P : Panel.Place.{u}) (f : GL ι P.F → ℂ) := Origin P f 1

lemma Origin.active {b : ℂ} (h : Origin P f b) (hn : f (tor P l) ≠ 0) : Antitone l := by
  letI : LocallyFiniteOrder ι := Fintype.toLocallyFiniteOrder
  apply (antitone_iff_forall_covBy l).mpr
  intro i k hi
  by_contra! hh
  obtain ⟨x,c,hc,he⟩ := h.simple i k hi
  specialize he (tor P l)
  rw [elementary_commute P _ hh] at he
  have hm := elementary_hyp P hi.lt.ne (P.O.mul_mem x.property (P.O.pow_mem P.integral (l k-(l i+1))))
  rw [h.fixed ⟨_,hm⟩] at he
  exact hc (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))

end BUFM.PositiveBG.Rankin.Minuscule
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Minuscule
open scoped Classical
open Finset Matrix Control Isobaric Isobaric.Chamber
open Chamber (Grid V Pieri inc es)
universe u
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
  {w : ℂˣ} {z : ι → ℂ} {j : ℕ} {l : Grid ι}
  {f : GL ι P.F → ℂ} {D : Places ι j}

def scale (w : ℂˣ) (l : Grid ι) : ℂ := w.val ^ orderSum (fun i ↦ (l i:ℤ))

lemma scale_zero (w : ℂˣ) : scale w (0 : Grid ι) = 1 := by
  simp [scale,orderSum]

lemma scale_ne (w : ℂˣ) (l : Grid ι) : scale w l ≠ 0 := zpow_ne_zero _ w.ne_zero

lemma scale_add (w : ℂˣ) (l : Grid ι) (J : Finset ι) :
    scale w (l + inc J) = scale w l * w.val ^ exponent J := by
  have he : (fun i ↦ ((l + inc J) i : ℤ)) = (fun i ↦ (l i:ℤ)) + mask J := by
    ext i
    by_cases hi : i ∈ J <;> simp [Chamber.inc_apply,mask,hi]
  rw [scale,he,additive,count_oriented,zpow_add₀ w.ne_zero];rfl

def reduced (P : Panel.Place.{u}) (w : ℂˣ) (f : GL ι P.F → ℂ) (l : Grid ι) : ℂ :=
  f (tor P l) / scale w l

lemma Origin.base {b : ℂ} (h : Origin P f b) (w : ℂˣ) : reduced P w f 0 = b := by
  rw [reduced,tor_zero,h.unit,scale_zero,div_one]

lemma Origin.diagonal {b : ℂ} (h : Origin P f b) (w : ℂˣ) (l : Grid ι) :
    f (tor P l) = scale w l * (if Antitone l then reduced P w f l else 0) := by
  split
  · rw [reduced,mul_div_cancel₀ _ (scale_ne _ _)]
  next hh => rw [mul_zero];exact not_not.mp (mt h.active hh)

lemma Origin.chart {b : ℂ} (h : Origin P f b) (hl : Antitone l) (a : Chart ι P.K j) :
    f (tor P l * (matrix P a).val) = f (tor P (l + inc a.1.val)) := by
  have H := h.neutral _ (lift_neutral P a.2 hl)
    (tor P l * step P a.1.val)
  rw [mul_assoc ((tor P l) * _),inv_mul_cancel_left,tor_mul, mul_assoc] at H
  exact H

lemma Origin.step_sum {X : Type u} [Fintype X] {b : ℂ} (h : Origin P f b)
    (hq : w.val ^ 2 = (Fintype.card P.K : ℂ)) (hl : Antitone l)
    (R : OrdinaryReps (P.hyp ι) (step P D.val) X) :
    ∑ x, f (tor P l * R.line x) =
      (scale w l * w.val ^ (j*(Fintype.card ι-j))) *
        ∑ J ∈ powersetCard j univ,
          if Antitone (l + inc J) then reduced P w f (l + inc J) else 0 := by
  calc
    _ = ∑ a : Chart ι P.K j, f (tor P (l + inc a.1.val)) := by
      refine Fintype.sum_equiv (enumeration R) _ _ fun x ↦ ?_
      obtain ⟨k,hk⟩ := choose_matrix R x
      rw [hk,←mul_assoc,h.fixed,h.chart hl]
    _ = _ := by
      rw [Fintype.sum_sigma,Finset.sum_subtype _ (p:=fun J ↦ J ∈ (univ : Finset ι).powersetCard j)
        (fun _ ↦ Iff.rfl),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      dsimp only
      rw [sum_const,card_univ,nsmul_eq_mul,h.diagonal w,scale_add,
        ←mul_assoc,mul_left_comm,Isobaric.Chamber.cancel hq D]

end BUFM.PositiveBG.Rankin.Minuscule
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Minuscule
open scoped Classical
open Finset Matrix Control Isobaric Isobaric.Chamber
open Chamber (Grid V Pieri inc es)
universe u
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
  {w : ℂˣ} {z : ι → ℂ} {j : ℕ} {l : Grid ι}
  {f : GL ι P.F → ℂ} {D : Places ι j}

def Rule (z : ι → ℂ) (W : V ι) : Prop :=
  ∀ l, Antitone l → ∀ k,
    (∑ s ∈ powersetCard k univ, if Antitone (l + inc s) then W (l + inc s) else 0) =
      es z k * W l

def Equations (P : Panel.Place.{u}) (w : ℂˣ) (z : ι → ℂ) (f : GL ι P.F → ℂ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι →
    ∃ (D : Places ι j) (X : Type u) (_ : Fintype X) (R : OrdinaryReps (P.hyp ι) (step P D.val) X),
      ∀ g, (∑ x, f (g * R.line x)) = sphericalValues w z j * f g

lemma Origin.rule {b : ℂ} (h : Origin P f b) (hq : w.val ^ 2 = (Fintype.card P.K : ℂ))
    (he : Equations P w z f) : Rule z (reduced P w f) := by
  intro l hl k
  by_cases hk : k = 0
  · simp [hk,es,Chamber.inc,hl]
  by_cases H : k ≤ Fintype.card ι
  · obtain ⟨D,X,t,R,e⟩ := he k (Nat.pos_of_ne_zero hk) H
    have h' := e (tor P l)
    rw [h.step_sum hq hl, h.diagonal w,if_pos hl,sphericalValues,esymm_map_val] at h'
    apply mul_left_cancel₀ (mul_ne_zero (scale_ne w l)
      (pow_ne_zero (k*(Fintype.card ι-k)) w.ne_zero))
    rw [h',es]
    ring
  have hh : powersetCard k (univ : Finset ι) = ∅ := powersetCard_eq_empty.mpr (by
    rw [card_univ];exact Nat.lt_of_not_ge H)
  simp [es,hh]

variable {n : ℕ}
def up (l : Grid (Fin n)) : Grid (ULift.{u} (Fin n)) := fun i ↦ l i.down

lemma up_anti {l : Grid (Fin n)} : Antitone (up.{u} l) ↔ Antitone l :=
  ⟨fun H i j h ↦ H (a:=⟨i⟩) (b:=⟨j⟩) h,fun H _ _ h ↦ H h⟩

lemma sum_up {R : Type*} [AddCommMonoid R] (k : ℕ) (f : Finset (ULift.{u} (Fin n)) → R) :
    (∑ s ∈ powersetCard k univ, f s) =
    ∑ s ∈ powersetCard k univ, f (s.map Equiv.ulift.symm.toEmbedding) := by
  symm
  refine sum_bij' (fun s _ ↦ s.map Equiv.ulift.symm.toEmbedding)
    (fun s _ ↦ s.map Equiv.ulift.toEmbedding) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · simp [mem_powersetCard]
  · simp [mem_powersetCard]
  · simp [Finset.map_map]
  · simp [Finset.map_map]

lemma Rule.pieri {z : ULift.{u} (Fin n) → ℂ} {W : V (ULift.{u} (Fin n))}
    (h : Rule z W) : Pieri (fun i ↦ z ⟨i⟩) (W ∘ up) := by
  intro l hl k
  letI : DecidableEq (ULift.{u} (Fin n)) := LinearOrder.toDecidableEq
  have e := h (up l) (up_anti.mpr hl) k
  rw [sum_up,es,sum_up (f:=fun s ↦ ∏ i ∈ s, z i)] at e
  have he (s : Finset (Fin n)) :
      up.{u} l + inc (s.map Equiv.ulift.symm.toEmbedding) = up (l + inc s) := by
    ext i
    simp [up,Chamber.inc_apply,mem_map]
  simp only [prod_map] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro s hs
  have E := he s
  dsimp only [Function.comp_apply]
  erw [E]
  simp only [up_anti]

end BUFM.PositiveBG.Rankin.Minuscule
end

end
