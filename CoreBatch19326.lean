import CoreBatch19308


-- KMExcess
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

open Rankin.Chamber BUFM.Fourier Ascent.Nest
variable {S : Set (Place K)} {m : ℕ}

def times (x : Grid (Fin n)) (i : Ix.{u} m) : ℤ := ((pad x : Grid (Fin m)) i.down:ℕ)

lemma times_here (h : n ≤ m) (x : Grid (Fin n)) (i : Ix.{u} n) :
    times x (put h i) = x i.down := by
  rw [times,pad,dif_pos (put_lt h i)];rfl

lemma times_away (x : Grid (Fin n)) (i : Ix.{u} m) (hi : n ≤ idx i) :
    times x i = 0 := by
  rw [times,pad,dif_neg (not_lt.mpr hi),Int.ofNat_zero]

lemma order_inner (h : n ≤ m) (x : Grid (Fin n)) (i : Ix.{u} n) :
    (∑ j : Ix.{u} m, if put h i < j then times x j - times x (put h i) else 0) =
      (∑ j : Ix.{u} n, if i < j then (x j.down:ℤ) - x i.down else 0) -
        ((m:ℤ)-n) * x i.down := by
  have he : (∑ j : Ix.{u} n, ((if i < j then (x j.down:ℤ) - x i.down else 0) + (x i.down:ℤ))) =
      (∑ j : Ix.{u} m, ((if put h i < j then times x j - times x (put h i) else 0) + (x i.down:ℤ))) := by
    refine Fintype.sum_of_injective _ (put_inj h) _ _ ?_ ?_
    · intro j hj
      have e := outside h hj
      have lt : put h i < j := (show idx (put h i) < idx j from (put_lt h i).trans_le e)
      rw [if_pos lt,times_away _ _ e,times_here,sub_add_cancel]
    intro j
    rw [times_here,times_here]
    rfl
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_ulift,
    Fintype.card_fin,nsmul_eq_mul] at he
  linarith only [he]

lemma order_pad (h : n ≤ m) (x : Grid (Fin n)) :
    orderSum (times.{u} (m:=m) x) =
      orderSum (fun i : Ix.{u} n ↦ (x i.down:ℤ)) - ((m:ℤ)-n)*Rankin.Chamber.degree x := by
  have hd : (Rankin.Chamber.degree x:ℤ) = ∑ i : Ix.{u} n, (x i.down:ℤ) := by
    rw [Rankin.Chamber.degree,Nat.cast_sum]
    exact (Fintype.sum_equiv Equiv.ulift _ _ fun i ↦ rfl).symm
  rw [orderSum,orderSum,hd,Finset.mul_sum,←Finset.sum_sub_distrib]
  symm
  refine Fintype.sum_of_injective _ (put_inj h) _ _ ?_ ?_
  · intro i hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have he := outside h hi
    by_cases e : i<j
    · rw [if_pos e,times_away _ _ he,times_away _ _ (he.trans (le_of_lt e)),sub_self]
    rw [if_neg e]
  exact fun i ↦ (order_inner h x i).symm

def excess (n m : ℕ) := ((m:ℝ) - n) / 2

lemma shift_real (v : Place K) (x : Grid (Fin n)) (h : n ≤ m) :
    (Real.exp (excess n m * (Real.log (Primes.norm v) * Rankin.Chamber.degree x)) : ℂ) *
      Minuscule.scale (sqrtNorm v) (Minuscule.up.{u} (pad x : Grid (Fin m))) =
      Minuscule.scale (sqrtNorm v) (Minuscule.up.{u} (pad x : Grid (Fin n))) := by
  let q : ℝ := Primes.norm v
  have hq : 0 < q := by unfold q;rw [←PlaceRing.size];exact_mod_cast Fintype.card_pos
  let a := ((m:ℤ)-n)*Rankin.Chamber.degree x
  have he : (Real.exp (excess n m * (Real.log (Primes.norm v) * Rankin.Chamber.degree x)) : ℂ) =
      (sqrtNorm v).val ^ a := by
    change (Real.exp _ : ℂ) = (Real.sqrt q : ℂ) ^ a
    rw [←Complex.ofReal_zpow,←Real.exp_log (zpow_pos (Real.sqrt_pos.mpr hq) a),
      Real.log_zpow,Real.log_sqrt hq.le]
    unfold a q excess
    apply congrArg Complex.ofReal;apply congrArg Real.exp;push_cast;ring
  rw [he]
  change _ * ((sqrtNorm v).val ^ orderSum (times.{u} (m:=m) x)) =
    (sqrtNorm v).val ^ orderSum (times.{u} (m:=n) x)
  rw [order_pad.{u} h x,order_pad.{u} le_rfl x,←zpow_add₀ (sqrtNorm v).ne_zero]
  unfold a;congr 1;ring

lemma shift_delta (h : n ≤ m) (l : Exponents S n) :
    (Real.exp (excess n m * height l) : ℂ) * delta m l = delta n l := by
  rw [height,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod,delta,delta,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦ shift_real _ _ h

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

open Rankin.Chamber BUFM.Fourier Ascent.Nest
variable {S : Set (Place K)} {m : ℕ} {P : Panel.Place.{u}}

lemma grow_entry (h : n ≤ m) (v : Place K) (a : Ambient K n) :
    entry v m (grow h a) = grow h (entry v n a) := by
  change projection v m (Periodic.split K m (grow h a)).2 = _
  rw [grow_split]
  exact grow_map h (atPlace v) (Periodic.split K n a).2

lemma grow_integral (h : n ≤ m) {g : GL (Ix.{u} n) P.F} (hg : Isobaric.Chamber.integral P g) :
    Isobaric.Chamber.integral P (grow h g) := by
  intro i j
  rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|e
  · rw [Nest.inside];exact hg _ _
  rw [Nest.active _ _ _ _ e,Matrix.one_apply]
  split
  · exact P.O.one_mem
  exact P.O.zero_mem

lemma grow_hyp (h : n ≤ m) {g : GL (Ix.{u} n) P.F} (hg : g ∈ P.hyp _) :
    grow h g ∈ P.hyp _ := by
  rw [hyp_iff,←map_inv]
  exact ⟨grow_integral h (hyp_iff.mp hg).1,grow_integral h (hyp_iff.mp hg).2⟩

lemma grow_standard (h : n ≤ m) {g : Ambient K n} (hg : Standard S g) :
    Standard S (grow h g) := by
  intro v
  rw [IntegralAt,grow_entry];exact grow_hyp h (hg v)

def push (_h : n ≤ m) (t : Ix.{u} n → P.Fˣ) (i : Ix.{u} m) : P.Fˣ :=
  if e : idx i < n then t (Nest.take i e) else 1

lemma push_here (h : n ≤ m) (t : Ix.{u} n → P.Fˣ) (i : Ix.{u} n) :
    push h t (put h i) = t i := dif_pos (put_lt h i)

lemma grow_torus (h : n ≤ m) (t : Ix.{u} n → P.Fˣ) :
    grow h (P.fullTorus _ t) = P.fullTorus _ (push h t) := by
  apply Units.ext;apply Matrix.ext;intro i j
  rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|e
  · rw [Nest.inside,Panel.Place.torus_matrix,Panel.Place.torus_matrix]
    simp only [Matrix.diagonal_apply,push_here,(put_inj h).eq_iff]
  rw [Nest.active _ _ _ _ e,Panel.Place.torus_matrix]
  by_cases he : i=j
  · subst j;simp [push,dif_neg (show ¬idx i < n by omega)]
  simp [Matrix.one_apply,he]

lemma grow_direction (h : n ≤ m) (v : Place K) (x : Grid (Fin n)) :
    grow h (direction v (pad x)) = direction v (pad x) := by
  rw [direction,tor,grow_torus,direction,tor]
  congr 1
  funext i
  rcases Nest.cases h i with ⟨a,rfl⟩|e
  · rw [push_here]
    change _ ^ (pad x (n:=n) a.down) = _ ^ (pad x (n:=m) (put h a).down)
    rw [pad,pad,dif_pos a.down.isLt,dif_pos (put_lt h a)]
    rfl
  change push h _ i = _ ^ (pad x (n:=m) i.down)
  rw [push,pad,dif_neg (not_lt.mpr e),dif_neg (not_lt.mpr e),pow_zero]

lemma joint {a b : Ambient K n} (ha : (Periodic.split K n a).1 = (Periodic.split K n b).1)
    (he : ∀ v, entry v n a = entry v n b) : a = b := by
  apply (Periodic.split K n).injective
  refine Prod.ext ha (Units.ext (matrix_by_place fun v ↦ ?_))
  exact congrArg Units.val (he v)

lemma grow_diag (h : n ≤ m) (l : Exponents S n) : grow h (diag n l) = diag m l := by
  apply joint
  · rw [grow_split,diag_arch,diag_arch];exact map_one _
  intro v;rw [grow_entry]
  by_cases hv : v ∈ S
  · rw [diag,diag,factors_bad _ _ _ hv,factors_bad _ _ _ hv,map_one]
  rw [diag_here n l ⟨v,hv⟩,diag_here m l ⟨v,hv⟩,grow_direction]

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

open Rankin.Chamber BUFM.Fourier Ascent.Nest
variable {S : Set (Place K)} {m : ℕ} {P : Panel.Place.{u}}
  {Y : ClassicalSpace K m} {a b : Ambient K m}

def widenVal (_h : n ≤ m) (x : Ix.{u} n → ℤ) (i : Ix.{u} m) : ℤ :=
  if e : idx i < n then x (Nest.take i e) else 0

lemma widenVal_put (h : n ≤ m) (x : Ix.{u} n → ℤ) (i : Ix.{u} n) :
    widenVal h x (put h i) = x i := dif_pos (put_lt h i)

lemma Valued.extend (h : n ≤ m) {D : P.Valuation} {q : GL (Ix.{u} n) P.F}
    {α : Ix.{u} n → ℤ} (hq : Valued D q α) :
    Valued D (grow h q) (widenVal h α) := by
  obtain ⟨u,t,k,hu,rfl,ht⟩ := hq
  refine ⟨grow h u,push h t,⟨_,grow_hyp h k.property⟩,(Nest.upper_iff h _).mpr hu,?_,?_⟩
  · rw [map_mul,map_mul,grow_torus]
  intro i
  rcases Nest.cases h i with ⟨r,rfl⟩|e
  · rw [push_here,ht,widenVal_put]
  rw [push,widenVal,dif_neg (not_lt.mpr e),dif_neg (not_lt.mpr e),D.toDiscrete.one]

lemma small_dominant (h : n ≤ m) (hm : n < m) {α : Ix.{u} n → ℤ}
    (ha : Antitone (widenVal h α)) : Antitone α ∧ ∀ i, 0 ≤ α i := by
  constructor
  · intro i j hij
    rw [←widenVal_put h α i,←widenVal_put h α j]
    exact ha (show put h i ≤ put h j from hij)
  intro i
  let j : Ix.{u} m := ⟨⟨n,hm⟩⟩
  have ht : widenVal h α j = 0 := dif_neg (lt_irrefl n)
  rw [←widenVal_put h α i,←ht]
  exact ha (show idx (put h i) ≤ idx j from (put_lt h i).le)

lemma large_wh (h : n ≤ m) (hm : n < m) (B : Seed Y S) (ha : Tuned S a) (hb : Standard S b)
    {g : Ambient K n} (hne : wh B.vector (a*(grow h g*b)) ≠ 0) :
    ∃ l : Exponents S n, g ∈ Sector l := by
  choose r hr using fun v : Good S ↦ valued_exists (panelVal v.val) (entry v.val n g)
  have ht (v : Good S) : Valued (panelVal v.val) (entry v.val m (grow h g*b)) (widenVal h (r v)) := by
    rw [map_mul,grow_entry]
    exact ((hr v).extend h).right (hb v)
  have hi (v : Good S) := small_dominant h hm (wh_dominant B ha v (ht v) hne)
  let f : Good S → Shape n := fun v ↦ ⟨fun i ↦ (r v ⟨i⟩).toNat,
    fun i j hij ↦ Int.toNat_le_toNat ((hi v).1 (show (⟨i⟩ : Ix.{u} n) ≤ ⟨j⟩ from hij))⟩
  have hf : (Function.support f).Finite := by
    apply ((eventually_cofinite.mp (integral_often g)).preimage
      (f:=fun v : Good S ↦ v.val) Subtype.val_injective.injOn).subset
    intro v hv
    change ¬IntegralAt v.val g
    intro hv'
    have he := (hr v).unique (valued_hyp _ hv')
    apply hv
    ext i
    change (r v ⟨i⟩).toNat = _
    rw [he];rfl
  refine ⟨Finsupp.ofSupportFinite f hf,fun v ↦ ?_⟩
  have eq : (fun i : Ix.{u} n ↦ ((f v).val i.down : ℤ)) = r v :=
    funext fun i ↦ Int.toNat_of_nonneg ((hi v).2 i)
  exact eq.symm ▸ hr v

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


-- KMCoupled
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

open Rankin.Chamber BUFM.Fourier Ascent.Nest
variable {S : Set (Place K)} {m : ℕ} {P : Panel.Place.{u}}

lemma torus_commute (h : n ≤ m) (t : Ix.{u} m → P.Fˣ) (c : P.Fˣ)
    (ht : ∀ i : Ix.{u} n, t (put h i) = c) (g : GL (Ix.{u} n) P.F) :
    Commute (P.fullTorus _ t) (grow h g) := by
  apply Units.ext;apply Matrix.ext;intro i j
  rw [Units.val_mul,Units.val_mul,Panel.Place.torus_matrix,diagonal_mul,mul_diagonal]
  rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|e
  · rw [ht,ht,mul_comm]
  rw [Nest.active _ _ _ _ e,Matrix.one_apply]
  split
  next h => subst j;simp
  simp

lemma dilation_commute (h : n ≤ m) (c : P.Fˣ) (g : GL (Ix.{u} n) P.F) :
    Commute ((grow h (dilation P c n))⁻¹ * dilation P c m) (grow h g) := by
  rw [dilation,dilation,grow_torus,←map_inv,←map_mul]
  refine torus_commute h _ (c^(m-n)) (fun i ↦ ?_) g
  rw [Pi.mul_apply,Pi.inv_apply,push_here]
  have he : (put h i).down.rev.val = i.down.rev.val + (m-n) := by
    simp only [Fin.val_rev]
    change m - (i.down.val+1) = _
    have := i.down.isLt
    omega
  rw [he,pow_add,inv_mul_cancel_left]

structure Coupled (S : Set (Place K)) (h : n ≤ m) (p : Ix.{u} n)
    (a : Ambient K n) (b : Ambient K m) : Prop where
  small : Aligned S p a
  large : Tuned S b
  arch : (Periodic.split K m b).1 = 1
  bad : ∀ v ∈ S, entry v m b = 1
  paired : ∀ g : Ambient K n, Commute ((grow h a)⁻¹ * b) (grow h g)

theorem coupling (S : Set (Place K)) (h : n ≤ m) (p : Ix.{u} n) (hp : idx p+1=n) :
    ∃ (a : Ambient K n) (b : Ambient K m), Coupled S h p a b := by
  obtain ⟨s,c,hc,hs⟩ := conductor_family K
  let f (d : ℕ) := fun v ↦ if v ∈ S then (1:LocalGL d v) else dilation (panel v) (c v) d
  have he (d : ℕ) (v : Place K) (hv : v ∉ s) : f d v = 1 := by
    have hd : (fun i : Ix.{u} d ↦ (c v)^i.down.rev.val) = 1 := funext fun i ↦ by rw [hs v hv,one_pow];rfl
    simp only [f,dilation,hd,map_one,ite_self]
  obtain ⟨a,hk,ha,hv⟩ := assemble_kept p (f n) s (he n) (fun v ↦ by
    unfold f;split
    · rw [map_one]; exact Keeps.one _ _
    exact keeps_dilation v p hp _)
  obtain ⟨b,hb,hw⟩ := assemble m (f m) s (he m)
  refine ⟨a,b,⟨hp,fun v ↦ ⟨_,hc v.val,(hv v.val).trans (if_neg v.property)⟩,hk,ha,
    fun v e ↦ (hv v).trans (if_pos e)⟩,fun v ↦ ⟨_,hc v.val,(hw v.val).trans (if_neg v.property)⟩,
    hb,fun v e ↦ (hw v).trans (if_pos e),fun g ↦ ?_⟩
  apply joint
  · simp only [map_mul,map_inv,Prod.fst_mul,Prod.fst_inv,grow_split,ha,hb,map_one,inv_one,mul_one,one_mul]
  intro v
  simp only [map_mul,map_inv,grow_entry,hv,hw]
  by_cases e : v ∈ S
  · simp [f,e]
  simp only [f,if_neg e]
  exact (dilation_commute h (c v) _).eq

variable {h : n ≤ m} {p : Ix.{u} n} {a : Ambient K n} {b : Ambient K m}

def offset (h : n ≤ m) (a : Ambient K n) (b : Ambient K m) := (grow h a)⁻¹*b

lemma Coupled.offset_arch (hc : Coupled S h p a b) : (Periodic.split K m (offset h a b)).1 = 1 := by
  simp only [offset,map_mul,map_inv,Prod.fst_mul,Prod.fst_inv,grow_split,hc.small.arch,hc.arch,map_one,
    inv_one,one_mul]

lemma Coupled.align (hc : Coupled S h p a b) (g : Ambient K n) :
    grow h (a*g) * offset h a b = b * grow h g := by
  rw [map_mul,offset,mul_assoc,←(hc.paired g).eq,←mul_assoc, mul_inv_cancel_left]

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

open Rankin.Chamber BUFM.Fourier Ascent.Nest Angular Rankin.Tests.Line
variable {S : Set (Place K)} {m r : ℕ} {h : n ≤ m} {p : Ix.{u} n} {j : Ix.{u} m}
  {a c : Ambient K n} {b d : Ambient K m} {Y : ClassicalSpace K m}
  {B : Fin (r+1) → Track K m} (P : Fin (r+1) → Film K m) (W : Periodic.Window)

lemma run_offset (hc : Coupled S h p a b) (hB : ConstantFinite B)
    (t u : Fin (r+1) → Variables K m) :
    run B (offset h a b*d) t u = offset h a b * run B d t u := by
  have H (k : ℕ) : Angular.chain B (offset h a b*d) t u k =
      offset h a b * Angular.chain B d t u k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Angular.chain]
      split
      next hk =>
        have hm (i : Fin (r+1)) : Commute ((B i).atPoint (t i) (u i)) (offset h a b) := by
          apply (Periodic.split K m).injective
          have he : Pure ((B i).atPoint (t i) (u i)) := by
            rw [Pure,Angular.Arc.atPoint,map_mul,Prod.snd_mul,(hB _ _).1,one_mul]
            exact congrArg Prod.snd ((Periodic.split K m).apply_symm_apply (_,1))
          apply Prod.ext
          · simp only [map_mul,Prod.fst_mul,hc.offset_arch,one_mul,mul_one]
          unfold Pure at he
          simp only [map_mul,Prod.snd_mul,he,one_mul,mul_one]
        rw [ih,←mul_assoc,(hm _).eq,mul_assoc]
      exact ih
  exact H _

def tilted (h : n ≤ m) (W : Periodic.Window) (a : Ambient K n) (b : Ambient K m)
    (c : Ambient K n) (d : Ambient K m) (B : Fin (r+1) → Track K m)
    (P : Fin (r+1) → Film K m) (x : X.V) (y : Y.V) (t : ℝ) (g : Ambient K n) :=
  incline W.lifted (excess n m) t (Periodic.level a + Periodic.level g) *
    wh x (a*(g*c)) * conj (response B P d wh y (b * grow h g))

lemma shifted_bare (hc : Coupled S h p a b) (hB : ConstantFinite B)
    (x : X.V) (y : Y.V) (t : ℝ) (g : Ambient K n) :
    bare h (incline W.lifted (excess n m) t) x c (response B P (offset h a b*d) wh y) (a*g) =
    tilted h W a b c d B P x y t g := by
  simp only [bare,tilted,level_add,mul_assoc a g c,response,spread,blend,
    run_offset hc hB,←mul_assoc (grow h (a*g)),hc.align]

lemma inv_bare (h : n ≤ m) (w : ℝ → ℂ) (x : X.V) (y : Y.V) :
    Invariant (bare h w x c (response B P d wh y)) := by
  intro u hu g
  have hq : (AdditiveBox.datum K).phase u * conj ((AdditiveBox.datum K).phase u) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖(AdditiveBox.datum K).phase u‖ = 1 from (AdditiveBox.datum K).unit _];simp
  rw [bare,bare,level_add,level_upper hu,zero_add,mul_assoc u,wh_left x hu,map_mul,
    response_upper _ _ _ _ _ ((Nest.upper_iff h _).mpr hu),grow_phase,map_mul]
  conv_rhs => rw [←one_mul (_ * _ * _),←hq]
  ring

lemma inv_tilted (hc : Coupled S h p a b) (hB : ConstantFinite B)
    (x : X.V) (y : Y.V) (t : ℝ) : Invariant (tilted h W a b c d B P x y t) := by
  intro u hu g
  rw [←shifted_bare P W hc hB,←shifted_bare P W hc hB,
    show a*(u*g) = a*u*a⁻¹*(a*g) by rw [mul_assoc (a*u),inv_mul_cancel_left,mul_assoc],
    inv_bare P h _ x y _ (hc.small.keeps.1.upper hu)]

lemma cont_bare (h : n ≤ m) {w : ℝ → ℂ} (hw : Continuous w) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) : Continuous (bare h w x c (response B P d wh y)) :=
  ((hw.comp level_cont).mul ((wh_stage x).cont.comp (continuous_id.mul continuous_const))).mul
    (Complex.continuous_conj.comp (((carrier_wh (V:=Variables K m) hy).response_cont B P d y).comp
    (continuous_grow h)))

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

open Rankin.Chamber BUFM.Fourier Ascent.Nest Angular Rankin.Tests.Line
variable {S : Set (Place K)} {m r : ℕ} {h : n ≤ m} {p : Ix.{u} n} {j : Ix.{u} m}
  {a c : Ambient K n} {b d : Ambient K m} {Y : ClassicalSpace K m}
  {B : Fin (r+1) → Track K m} (P : Fin (r+1) → Film K m) (W : Periodic.Window)

lemma cont_tilted (h : n ≤ m) (hy : OnUnitarySpectrum Y) (x : X.V) (y : Y.V) (t : ℝ) :
    Continuous (tilted h W a b c d B P x y t) :=
  (((incline_weight W.weight (excess n m) t).1.comp (continuous_const.add level_cont)).mul
    ((wh_stage x).cont.comp (continuous_const.mul (continuous_id.mul continuous_const)))).mul
    (Complex.continuous_conj.comp (((carrier_wh (V:=Variables K m) hy).response_cont B P d y).comp
    (continuous_const.mul (continuous_grow h))))

theorem tilted_estimate (F : Ascent.Cell K n) (U : Rankin.Stages.Window (F.Q 1))
    (hc : Coupled S h p a b) (hj : idx j = n) (hB : ConstantFinite B)
    (hR : ∃ R, B (Fin.last r) = innerArc j R)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (he : Periodic.level c = 0)
    (x : X.V) (y : Y.V) (d : Ambient K m) :
    (∀ t : ℝ, Integrable (tilted h W a b c d B P x y t) (U.base (Periodic.haar K n))) ∧
    Oscillatory (fun t ↦ ∫ g, tilted h W a b c d B P x y t g
      ∂U.base (Periodic.haar K n)) 0 (fun _ ↦ 1) := by
  obtain ⟨f,hf⟩ := Nest.sheet (V:=Variables K m) hy (Nat.succ_pos _) (show idx j+1 ≤ m from j.down.isLt)
  have ht := sheet_cut h hj hc.small.last hf hB hR P (offset h a b*d) y
  have hs := mixed_integral P _ h hj hc.small.last hx hy hf hB W.weight (excess n m) he x y ht F U
  obtain ⟨z,hz⟩ := hc.small.keeps.1.rescale F
  have hm (t : ℝ) := (cont_bare (c:=c) (B:=B) (d:=offset h a b*d) P h
    (incline_weight W.weight (excess n m) t).1 hy x y).measurable
  have hq (t : ℝ) := (inv_bare P h _ x y).stable F (hm t)
  have hi (t : ℝ) := (U.orbit_integrable 1 (F.Q_laws 1).1.symmetric hz (hm t) (hq t)).mp (hs.1 t)
  have hl (t : ℝ) := U.orbit_integral (μ:=Periodic.haar K n) 1 (F.Q_laws 1).1.symmetric hz (hm t) (hq t)
  simp only [mul_one,shifted_bare P W hc hB] at hi hl
  refine ⟨hi,fun s hpos ↦ ?_⟩
  obtain ⟨C,hC⟩ := hs.2 s hpos
  refine ⟨C/Real.exp z, fun t ht ↦ ?_⟩
  specialize hC t ht
  simp only [hl,zero_mul,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hC
  simp only [zero_mul,sub_zero,div_mul_eq_mul_div]
  rw [le_div_iff₀ (Real.exp_pos z),mul_comm]
  exact hC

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
