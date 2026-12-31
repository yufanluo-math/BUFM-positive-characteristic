import CoreBatch19191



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

open Rankin.Chamber
variable {S : Set (Place K)} {d : ℕ} {a g : Ambient K n}

def IntegralAt (v : Place K) (g : Ambient K n) := entry v n g ∈ (panel v).hyp (Ix.{u} n)

def Standard (S : Set (Place K)) (g : Ambient K n) := ∀ v : Good S, IntegralAt v.val g

lemma Standard.mul {g h : Ambient K n} (hg : Standard S g) (hh : Standard S h) :
    Standard S (g*h) := by
  intro v
  rw [IntegralAt,map_mul]
  exact Subgroup.mul_mem _ (hg v) (hh v)

lemma Standard.inv (hg : Standard S g) : Standard S g⁻¹ := by
  intro v
  rw [IntegralAt,map_inv]
  exact Subgroup.inv_mem _ (hg v)

lemma Standard.pure (hg : Pure g) : Standard S g := by
  intro v
  rw [IntegralAt,hg.entry_eq]
  exact Subgroup.one_mem _

lemma wh_slot (x : X.V) (a : Ambient K n) (d : LocalGL n v) :
    wh (X:=X) ((functions X).localAt v d x) a = wh x (a*placeIn v n d) :=
  wh_action x a _

lemma wh_fixed {x : X.V} (hx : PrimeEval.Fixed X v x) (a : Ambient K n) {k : LocalGL n v}
    (hk : k ∈ (panel v).hyp (Ix.{u} n)) : wh x (a*placeIn v n k) = wh x a := by
  rw [←wh_slot,hx ⟨k,hk⟩]

def part (v : Place K) (g : Ambient K n) := g * placeIn v n (entry v n g)⁻¹

lemma part_entry (v : Place K) (g : Ambient K n) : entry v n (part v g) = 1 := by
  rw [part,map_mul,entry_here,mul_inv_cancel]

lemma part_eq (v : Place K) (g : Ambient K n) : part v g * placeIn v n (entry v n g) = g := by
  rw [part,map_inv,inv_mul_cancel_right]

lemma part_eval {x : X.V} (hx : PrimeEval.Fixed X v x) (a : Ambient K n)
    (hg : IntegralAt v g) (d : LocalGL n v) :
    wh x (a * (placeIn v n d * g)) =
      evaluate (atPoint X (a*part v g)) ((functions X).localAt v d x) := by
  rw [atPoint_apply,wh_slot,mul_assoc,(comm v (part_entry v g) d).eq,←mul_assoc a,←mul_assoc a]
  rw [←wh_fixed hx (a * placeIn v n d * part v g) hg,mul_assoc _ (part v g),part_eq]

lemma part_primitive (X : ClassicalSpace K n) (ha : Tuned S a) (v : Good S) (g : Ambient K n) :
    Primitive X v.val (atPoint X (a*part v.val g)) := by
  obtain ⟨c,hc,he⟩ := ha v
  exact primitive_here X hc (by rw [map_mul,part_entry,mul_one,he])

lemma ratio {L L' : Functional X} (h : Primitive X v L) (h' : Primitive X v L')
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hz : (functions X).hecke v z)
    {x : X.V} (hx : PrimeEval.Fixed X v x) (he : L x ≠ 0)
    {l : Grid (Fin n)} (hl : Antitone l) :
    evaluate L' ((functions X).localAt v (direction v l) x) =
    period X v L x (direction v l) * evaluate L' x := by
  by_cases hn : L' x = 0
  · rw [evaluate,evaluate,direction,h'.on_torus hX hz hx hn,hn,map_zero,mul_zero]
  have ht : values X v L x l = values X v L' x l :=
    ((h.table hX hx he).action _ hz).unique ((h'.table hX hx hn).action _ hz)
      ((h.table hX hx he).base.trans (h'.table hX hx hn).base.symm) hl
  have hr : period X v L x (direction v l) = period X v L' x (direction v l) :=
    (div_left_inj' (scale_ne (sqrtNorm v) (Minuscule.up.{u} l))).mp ht
  rw [hr]
  exact h'.ratio hX hz hx hn hx hl

lemma local_formula (A : Seed X S) (ha : Tuned S a)
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hz : Spherical X S)
    (v : Good S) (hg : IntegralAt v.val g) {l : Grid (Fin n)} (hl : Antitone l) :
    wh A.vector (a * (placeIn v.val n (direction v.val l) * g)) =
      period X v.val A.test A.vector (direction v.val l) * wh A.vector (a*g) := by
  obtain ⟨z,hz⟩ := hz v
  rw [part_eval (A.fixed v) a hg,ratio (A.primitive v) (part_primitive X ha v g)
    hX hz (A.fixed v) A.nonzero hl,atPoint_apply,
    ←wh_fixed (A.fixed v) (a*part v.val g) hg,mul_assoc a (part _ _),part_eq]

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

open Rankin.Chamber
variable {S : Set (Place K)} {d : ℕ} {a g : Ambient K n}

def factors (n : ℕ) (l : Exponents S d) (s : List (Good S)) :=
  Periodic.finitePart K n (adelic n l s)

def diag (n : ℕ) (l : Exponents S d) := factors n l l.support.toList

lemma factors_empty (n : ℕ) (l : Exponents S d) : factors n l [] = 1 := by
  simp [factors,adelic]

lemma factors_cons (n : ℕ) (l : Exponents S d) (v : Good S) (s : List (Good S)) :
    factors n l (v::s) = placeIn v.val n (direction v.val (pad (l v).val)) * factors n l s := by
  have he : adelic n l (v::s) =
      onePlace v.val n (direction (n:=n) v.val (pad (l v).val)) * adelic n l s := rfl
  rw [factors,he,map_mul]
  rfl

lemma factors_skip (n : ℕ) (l : Exponents S d) (s : List (Good S))
    (v : Good S) (hv : v ∉ s) : entry v.val n (factors n l s) = 1 := by
  induction s with
  | nil => rw [factors_empty,map_one]
  | cons w s ih =>
    have he : v.val ≠ w.val := fun h ↦ hv (List.mem_cons.mpr (Or.inl (Subtype.ext h)))
    rw [factors_cons,map_mul,entry_away he,one_mul,ih (fun h ↦ hv (List.mem_cons_of_mem _ h))]

lemma factors_here (n : ℕ) (l : Exponents S d) (s : List (Good S)) (hs : s.Nodup)
    (v : Good S) (hv : v ∈ s) :
    entry v.val n (factors n l s) = direction v.val (pad (l v).val) := by
  induction s with
  | nil => simp at hv
  | cons w s ih =>
    obtain ⟨h,hs⟩ := List.nodup_cons.mp hs
    rw [factors_cons,map_mul]
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [entry_here,factors_skip _ _ _ _ h,mul_one]
    have he : v.val ≠ w.val := fun e ↦ h (Subtype.ext e ▸ hv)
    rw [entry_away he,one_mul,ih hs hv]

lemma diag_here (n : ℕ) (l : Exponents S d) (v : Good S) :
    entry v.val n (diag n l) = direction v.val (pad (l v).val) := by
  unfold diag
  by_cases hv : v ∈ l.support.toList
  · exact factors_here n l _ l.support.nodup_toList v hv
  have he : l v = 0 := not_not.mp fun h ↦ hv (Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr h))
  rw [factors_skip _ _ _ _ hv,he,direction]
  have hz : (pad (0:Shape d).val : Grid (Fin n)) = 0 := by
    funext i;unfold pad;split <;> rfl
  rw [hz,show Minuscule.up.{u} (0:Grid (Fin n)) = 0 from rfl,tor_zero]

lemma factors_bad (n : ℕ) (l : Exponents S d) (s : List (Good S)) (hv : v ∈ S) :
    entry v n (factors n l s) = 1 := by
  induction s with
  | nil => rw [factors_empty,map_one]
  | cons w s ih =>
    have he : v ≠ w.val := fun e ↦ w.property (e ▸ hv)
    rw [factors_cons,map_mul,entry_away he,one_mul,ih]

lemma diag_arch (n : ℕ) (l : Exponents S d) : (Periodic.split K n (diag n l)).1 = 1 := by
  rw [diag,factors,split_finite]

lemma product (A : Seed X S) (ha : Tuned S a)
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hz : Spherical X S)
    (hg : Standard S g) (hd : d ≤ n) (l : Exponents S d) (s : List (Good S)) (hs : s.Nodup) :
    wh A.vector (a * (factors n l s*g)) =
      (s.map (A.localPeriod l)).prod * wh A.vector (a*g) := by
  induction s with
  | nil => simp only [factors_empty,one_mul,List.map_nil,List.prod_nil]
  | cons v s ih =>
    obtain ⟨h,hs⟩ := List.nodup_cons.mp hs
    have hv : IntegralAt v.val (factors n l s * g) := by
      rw [IntegralAt,map_mul,factors_skip _ _ _ _ h,one_mul];exact hg _
    rw [factors_cons,mul_assoc (placeIn _ _ _),local_formula A ha hX hz v hv
      ((pad_antitone hd).mpr (l v).property),ih hs,List.map_cons,List.prod_cons,mul_assoc]
    rfl

lemma extract (A : Seed X S) (ha : Tuned S a)
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hz : Spherical X S)
    (hg : Standard S g) (hd : d ≤ n) (l : Exponents S d) :
    wh A.vector (a * (diag n l*g)) =
      (A.coefficient l * delta n l) * wh A.vector (a*g) := by
  have hn : delta n l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ scale_ne _ _
  rw [diag,product A ha hX hz hg hd _ _ l.support.nodup_toList,
    Seed.coefficient,A.multiply hX hz hd _ _ l.support.nodup_toList,
    mul_div_cancel_right₀ _ (evaluate_ne A.nonzero),div_mul_cancel₀ _ hn]

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

