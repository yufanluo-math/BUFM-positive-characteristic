import JrAutoPinned


-- JrAutoRealWeil
section


/-! # The real Weil group and conjugation on restriction to the complex subgroup -/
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
local notation "barC" => LocalType.Logarithm.bar

/-- The two components of the real Weil group are written z and z j. -/
inductive RealWeil
| even (z : ℂˣ)
| odd (z : ℂˣ)

namespace RealWeil

def product : RealWeil → RealWeil → RealWeil
| even z, even w => even (z*w)
| even z, odd w => odd (z*w)
| odd z, even w => odd (z*barC w)
| odd z, odd w => even (z*barC w*(-1))

theorem minus : barC (-1) = -1 := Units.ext (by
  change conj (-1 : ℂ) = -1
  rw [map_neg,map_one])

def inverse : RealWeil → RealWeil
| even z => even z⁻¹
| odd z => odd ((barC z)⁻¹ * (-1))

instance : Group RealWeil where
  one := even 1
  mul := product
  inv := inverse
  one_mul x := by change product (even 1) x = x; cases x <;> simp [product]
  mul_one x := by change product x (even 1) = x; cases x <;> simp [product]
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    cases x <;> cases y <;> cases z <;>
      simp only [product,map_mul,twice_bar,minus] <;> congr 1 <;> ac_rfl
  inv_mul_cancel x := by
    cases x with
    | even z => change even (z⁻¹ * z) = even 1; rw [inv_mul_cancel]
    | odd z =>
      change even ((barC z)⁻¹ * (-1) * barC z * (-1)) = even 1
      rw [mul_right_comm (barC z)⁻¹ (-1) (barC z),inv_mul_cancel,one_mul,neg_mul_neg,one_mul]

def includeComplex : ℂˣ →* RealWeil := ⟨⟨even,rfl⟩,fun _ _ ↦ rfl⟩
def j := odd 1

theorem square : j*j = includeComplex (-1) := by
  change even (1 * barC 1 * (-1)) = even (-1)
  rw [map_one,one_mul,one_mul]

theorem conjugates (w : ℂˣ) : j * includeComplex w = includeComplex (barC w) * j := by
  change odd (1 * barC w) = odd (barC w * 1)
  rw [one_mul,mul_one]

def extendsToReal (r : ArchParameter n) : Prop :=
  ∃ φ : RealWeil →* Module.End ℂ (Columns n), φ.comp includeComplex = r.act

theorem extendsToReal.at_real {r : ArchParameter n} (h : extendsToReal r) : AtReal r := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ j,?_,fun w ↦ ?_⟩
  · rw [← map_mul,square,← hφ]
    rfl
  rw [← hφ,MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul,← map_mul,conjugates]

end RealWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.RealWeil.square
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.RealWeil.conjugates
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.RealWeil.extendsToReal.at_real

end


-- JrAutoAssembly
section


/-! # Assembly of conjugate archimedean matrix pairs -/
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
namespace Duality
abbrev ComplexPair.{v} (n : ℕ) := Pair (Ix.{v} n) ℂ
abbrev InfinitePair (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  Pair (Ix.{u} n) (realRing K)

def conjugation (p : ComplexPair.{u} n) := applyRing (starRingEnd ℂ) p

theorem bar_twice (p : ComplexPair.{u} n) : conjugation (conjugation p) = p := by
  apply Prod.ext
  · exact Units.ext (Matrix.ext fun _ _ ↦ starRingEnd_self_apply _)
  exact Units.ext (starRingEnd_self_apply _)

theorem bar_one : conjugation (1 : ComplexPair.{u} n) = 1 := by
  exact Prod.ext (map_one (GeneralLinearGroup.map _)) (map_one (Units.map _))

theorem bar_inv (p : ComplexPair.{u} n) : conjugation p⁻¹ = (conjugation p)⁻¹ :=
  Prod.ext (map_inv _ _) (map_inv _ _)

theorem bar_mul (p q : ComplexPair.{u} n) :
    conjugation (p*q) = conjugation p * conjugation q :=
  Prod.ext (map_mul _ _ _) (map_mul _ _ _)

theorem injective_family (p q : InfinitePair K n)
    (h : ∀ t : Emb K, applyRing (evalAt t) p = applyRing (evalAt t) q) : p = q := by
  apply Prod.ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    exact Subtype.ext (funext fun t ↦ congrArg (fun r ↦ r.1.val i j) (h t))
  exact Units.ext (Subtype.ext (funext fun t ↦ congrArg (fun r ↦ r.2.val) (h t)))

theorem matrix_ext (p q : Matrix (Ix.{u} n) (Ix.{u} n) (realRing K))
    (h : ∀ t : Emb K, (evalAt t).mapMatrix p = (evalAt t).mapMatrix q) : p = q :=
  Matrix.ext fun i j ↦ Subtype.ext (funext fun t ↦ congrArg (fun r ↦ r i j) (h t))

theorem assemble (y : Emb K → ComplexPair.{u} n)
    (hc : ∀ t, y (mate t) = conjugation (y t)) :
    ∃ q : InfinitePair K n, ∀ t : Emb K, applyRing (evalAt t) q = y t := by
  have mat (b : Emb K → ComplexPair.{u} n)
      (hb : ∀ t, b (mate t) = conjugation (b t)) :
      ∃ p : Matrix (Ix.{u} n) (Ix.{u} n) (realRing K),
        ∀ t : Emb K, (evalAt t).mapMatrix p = (b t).1.val :=
    ⟨Matrix.of fun i j ↦ ⟨fun t ↦ (b t).1.val i j,
      fun t ↦ congrArg (fun r ↦ r.1.val i j) (hb t)⟩,fun _ ↦ rfl⟩
  obtain ⟨a,ha⟩ := mat y hc
  obtain ⟨b,hb⟩ := mat (fun t ↦ (y t)⁻¹) (fun t ↦ (congrArg Inv.inv (hc t)).trans
    (bar_inv _).symm)
  let p : GL (Ix.{u} n) (realRing K) :=
    ⟨a,b,matrix_ext _ _ (fun t ↦ by rw [map_mul,ha,hb,map_one];exact (y t).1.val_inv),
         matrix_ext _ _ (fun t ↦ by rw [map_mul,hb,ha,map_one];exact (y t).1.inv_val)⟩
  let c : realRing K := ⟨fun t ↦ (y t).2.val,fun t ↦ congrArg (fun r ↦ r.2.val) (hc t)⟩
  let d : realRing K := ⟨fun t ↦ ((y t).2⁻¹).val,fun t ↦ congrArg (fun r ↦ (r.2⁻¹).val)
    (hc t)⟩
  let m : (realRing K)ˣ := ⟨c,d,Subtype.ext (funext fun t ↦ (y t).2.val_inv),
    Subtype.ext (funext fun t ↦ (y t).2.inv_val)⟩
  exact ⟨(p,m),fun t ↦ Prod.ext (Units.ext (ha t)) (Units.ext rfl)⟩

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.injective_family
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.assemble

end


-- JrAutoLocalPair
section


/-! # The local matrix pair embedded at a single infinite place -/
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
namespace Duality

def definedOver (s : Emb K) (q : ComplexPair.{u} n) : Prop :=
  mate s = s → conjugation q = q

def extend (s : Emb K) (q : ComplexPair.{u} n) (t : Emb K) :=
  if t = s then q else if t = mate s then conjugation q else 1

theorem extend_conj (s : Emb K) (q : ComplexPair.{u} n) (h : definedOver s q)
    (t : Emb K) : extend s q (mate t) = conjugation (extend s q t) := by
  by_cases he : t = s
  · subst t
    by_cases hs : mate s = s
    · simp [extend,hs,h hs]
    simp [extend,hs]
  by_cases hf : t = mate s
  · subst t
    simp [extend,he,Infinity.twice,bar_twice]
  have hm : mate t ≠ s := fun e ↦ hf (by rw [← e,Infinity.twice])
  have hn : mate t ≠ mate s := fun e ↦ he (by
    simpa only [Infinity.twice] using congrArg (Infinity.mate (K:=K)) e)
  simp [extend,hm,hn,he,hf,bar_one]

def insertAt (s : Emb K) (q : ComplexPair.{u} n) (h : definedOver s q) : InfinitePair K n :=
  (assemble _ (extend_conj s q h)).choose

theorem insert_at (s : Emb K) (q : ComplexPair.{u} n) (h : definedOver s q) (t : Emb K) :
    applyRing (evalAt t) (insertAt s q h) = extend s q t :=
  (assemble _ (extend_conj s q h)).choose_spec t

theorem insert_here (s : Emb K) (q : ComplexPair.{u} n) (h : definedOver s q) :
    applyRing (evalAt s) (insertAt s q h) = q := by rw [insert_at]; simp [extend]

theorem insert_mul (s : Emb K) (p q : ComplexPair.{u} n) (h : definedOver s p)
    (h' : definedOver s q) (hpq : definedOver s (p*q)) :
    insertAt s (p*q) hpq = insertAt s p h * insertAt s q h' := by
  apply injective_family
  intro t
  rw [show ∀ a b : InfinitePair K n, applyRing (evalAt t) (a*b) =
      applyRing (evalAt t) a * applyRing (evalAt t) b from
        fun a b ↦ Prod.ext (map_mul _ _ _) (map_mul _ _ _)]
  rw [insert_at,insert_at,insert_at]
  unfold extend
  split
  · rfl
  split
  · exact bar_mul p q
  rw [one_mul]

theorem over_operation (a : Operation) {s : Emb K} {q : ComplexPair.{u} n}
    (h : definedOver s q) : definedOver s (act a q) := by
  intro e
  exact (natural a (starRingEnd ℂ) q).symm.trans (congrArg (act a) (h e))

theorem insert_operation (a : Operation) (s : Emb K) (q : ComplexPair.{u} n)
    (h : definedOver s q) :
    insertAt s (act a q) (over_operation a h) = act a (insertAt s q h) := by
  apply injective_family
  intro t
  rw [insert_at,← natural,insert_at]
  unfold extend
  split
  · rfl
  split
  · exact (natural _ _ _).symm
  exact (map_one (automorphism a)).symm

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.insert_here
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.insert_mul
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.insert_operation

end


-- JrAutoPlace
section


/-! # Transport through a field isomorphism, including the opposite complex orientation -/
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
namespace Duality

theorem to_field_iff (f : K ≃ₐ[ℚ] L) (s : Emb K) (t : Emb L) :
    Adelic.toField f s = t ↔ s = t.comp f.toAlgHom := by
  constructor
  · rintro rfl
    apply AlgHom.ext
    intro x
    change s x = s (f.symm (f x))
    rw [f.symm_apply_apply]
  rintro rfl
  apply AlgHom.ext
  intro x
  change t (f (f.symm x)) = t x
  rw [f.apply_symm_apply]

theorem real_comp_iff (f : K ≃ₐ[ℚ] L) (s : Emb L) :
    mate (s.comp f.toAlgHom) = s.comp f.toAlgHom ↔ mate s = s := by
  rw [mate_comp]
  constructor
  · intro h
    apply AlgHom.ext
    intro x
    obtain ⟨y,rfl⟩ := f.surjective x
    exact DFunLike.congr_fun h y
  intro h
  rw [h]

theorem insert_reindex (f : K ≃ₐ[ℚ] L) (s : Emb L) (q : ComplexPair.{u} n)
    (h : definedOver s q) :
    applyRing (Adelic.restriction f) (insertAt s q h) =
      insertAt (s.comp f.toAlgHom) q (fun e ↦ h ((real_comp_iff f s).mp e)) := by
  apply injective_family
  intro t
  have he (p : InfinitePair L n) : applyRing (evalAt t) (applyRing (Adelic.restriction f) p) =
      applyRing (evalAt (Adelic.toField f t)) p := by
    exact Prod.ext (Units.ext (Matrix.ext fun _ _ ↦ rfl)) (Units.ext rfl)
  rw [he,insert_at,insert_at]
  simp only [extend,to_field_iff,mate_comp]

def switch (b : Bool) (p : ComplexPair.{u} n) :=
  if b then conjugation p else p

theorem switch_twice (b : Bool) (p : ComplexPair.{u} n) : switch b (switch b p) = p := by
  cases b <;> simp [switch,bar_twice]

theorem over_switch (b : Bool) {s : Emb K} {q : ComplexPair.{u} n}
    (h : definedOver s q) : definedOver s (switch b q) := by
  intro e
  cases b <;> simp [switch,h e]

def reversed (s : Emb K) : Bool := decide (base (site s) ≠ s)

theorem insert_based (s : Emb K) (q : ComplexPair.{u} n) (h : definedOver s q)
    (h' : definedOver (base (site s)) (switch (reversed s) q)) :
    insertAt (base (site s)) (switch (reversed s) q) h' = insertAt s q h := by
  apply injective_family
  intro t
  rw [insert_at,insert_at]
  by_cases e : base (site s) = s
  · simp [reversed,e,switch]
  have hc := (two s).resolve_left e
  have hn : mate s ≠ s := fun h ↦ e (hc.trans h)
  simp only [extend,reversed,decide_eq_true_eq.mpr hn,switch,if_true,hc,Infinity.twice,bar_twice]
  by_cases ht : t = s
  · subst t
    rw [if_neg (Ne.symm hn),if_pos rfl,if_pos rfl]
  rw [if_neg ht,if_neg ht]

theorem based_real (s : Emb K) : mate (base (site s)) = base (site s) ↔ mate s = s := by
  rcases two s with e|e
  · rw [e]
  rw [e,Infinity.twice]
  exact eq_comm

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.insert_reindex
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.insert_based
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.based_real

end


-- JrAutoSections
section


/-! # Comparing local coefficient functions by pullback on the product group -/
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
namespace Duality

def pull (a : Operation) (b : Bool) (q : ComplexPair.{u} n) := act a (switch b q)

theorem pull_twice (a : Operation) (b : Bool) (q : ComplexPair.{u} n) :
    pull a b (pull a b q) = q := by
  cases b
  · exact twice _ q
  change act a (applyRing (starRingEnd ℂ) (act a (conjugation q))) = q
  rw [← natural]
  exact (congrArg (act a) (congrArg (act a) (bar_twice q))).trans (twice _ _)

theorem pull_over (a : Operation) (b : Bool) (s : Emb K) (t : Emb L)
    (hs : mate s = s ↔ mate t = t) (q : ComplexPair.{u} n) :
    definedOver s (pull a b q) ↔ definedOver t q := by
  constructor
  · intro h
    have hh : definedOver t (pull a b (pull a b q)) :=
      over_operation _ (over_switch b (s:=t) (fun ht ↦ h (hs.mpr ht)))
    rwa [pull_twice] at hh
  intro h
  exact over_operation _ (over_switch b (s:=s) (fun ht ↦ h (hs.mp ht)))

/-- A function obtained by varying just one local argument of a form
in the outer tensor product by a one-dimensional character. -/
def localValue (x : Form K n) (g : Point K n) (χ : ClassChar K) (p : InfinitePair K n) : ℂ :=
  (value x (g * (p.1,1))).down * (χ.inf (coordinates p.2)).val

def sectionAt (x : Form K n) (g : Point K n) (χ : ClassChar K) (s : Emb K)
    (q : ComplexPair.{u} n) : ℂ :=
  if h : definedOver s q then localValue x g χ (insertAt s q h) else 0

def sectionsAt (X : IntegralSpace K n) (χ : ClassChar K) (s : Emb K) :
    Set (ComplexPair.{u} n → ℂ) :=
  {f | ∃ (x : X.V) (g : Point K n) (c : ℂ), f = fun p ↦ c * sectionAt x.val g χ s p}

def pulled (a : Operation) (b : Bool) (X : IntegralSpace K n) (χ : ClassChar K)
    (s : Emb K) (Y : IntegralSpace L n) (η : ClassChar L) (t : Emb L) : Prop :=
  (mate s = s ↔ mate t = t) ∧
    (fun f ↦ f ∘ pull a b) '' sectionsAt X χ s = sectionsAt Y η t

variable {X : IntegralSpace K n} {Y : IntegralSpace L n}

theorem pulled_of_values (a : Operation) (b : Bool) (χ : ClassChar K) (η : ClassChar L)
    (s : Emb K) (t : Emb L) (h : mate s = s ↔ mate t = t)
    (e : X.V ≃ Y.V) (d : Point L n ≃ Point K n) (c : Point L n → ℂˣ)
    (hv : ∀ (x : X.V) (g : Point L n) (q : ComplexPair.{u} n)
      (hq : definedOver t q) (hp : definedOver s (pull a b q)),
      localValue (e x).val g η (insertAt t q hq) =
        (c g).val * localValue x.val (d g) χ (insertAt s (pull a b q) hp)) :
    pulled a b X χ s Y η t := by
  have he (x : X.V) (g : Point L n) (q : ComplexPair.{u} n) :
      sectionAt (e x).val g η t q =
        (c g).val * sectionAt x.val (d g) χ s (pull a b q) := by
    unfold sectionAt
    by_cases hm : definedOver t q
    · rw [dif_pos hm,dif_pos ((pull_over a b s t h q).mpr hm)]
      exact hv _ _ _ _ _
    rw [dif_neg hm,dif_neg ((pull_over a b s t h q).not.mpr hm),mul_zero]
  refine ⟨h,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨x,g,C,rfl⟩,rfl⟩
    obtain ⟨g,rfl⟩ := d.surjective g
    refine ⟨e x,g,C / (c g).val,?_⟩
    funext q
    rw [he,← mul_assoc,div_mul_cancel₀ _ (c g).ne_zero]
    rfl
  rintro _ ⟨y,g,C,rfl⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  refine ⟨_,⟨x,d g,C * (c g).val,rfl⟩,?_⟩
  funext q
  rw [he,← mul_assoc]
  rfl

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.pull_twice
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.pulled_of_values

end


-- JrAutoTensorValue
section


/-! # The first involution on the actual cuspidal functions -/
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
namespace Duality

theorem inverse_unitary {χ : ClassChar K} (h : IsUnitary χ) : IsUnitary χ.inverse := by
  intro z
  change ‖((χ.fin z.1)⁻¹ * (χ.inf z.2)⁻¹).val‖ = 1
  rw [← mul_inv,Units.val_inv_eq_inv_val,norm_inv]
  exact (congrArg Inv.inv (h z)).trans inv_one

theorem tensor_value (χ : ClassChar K) (x : Form K n) (g : Point K n) (p : InfinitePair K n) :
    localValue ((Change.character χ).pullback x) g χ.inverse p =
      ((Change.character χ).multiplier g).val * localValue x g χ (act .tensor p) := by
  let c := Change.character (n:=n) χ
  have he : (c.factor (p.1,1)).val.down =
      (χ.inf (coordinates (GeneralLinearGroup.det p.1))).val := by
    change (χ.inf (coordinates (GeneralLinearGroup.det p.1)) *
      χ.fin (GeneralLinearGroup.det (1 : FiniteGL K n))).val = _
    rw [map_one,map_one,mul_one]
  change (value (c.pullback x) (g * (p.1,1))).down * ((χ.inf (coordinates p.2))⁻¹).val =
    (c.factor g).val.down * ((value x (g * (p.1,1))).down *
      (χ.inf (coordinates (GeneralLinearGroup.det p.1 / p.2))).val)
  rw [c.apply_value,map_mul,Units.val_mul,map_div,map_div,div_eq_mul_inv,Units.val_mul]
  change ((c.factor g).val.down * (c.factor (p.1,1)).val.down) *
    (value x (g * (p.1,1))).down * _ = _
  rw [he]
  ring

theorem tensor_pull (X : IntegralSpace K n) (χ : ClassChar K) (s : Emb K) :
    pulled .tensor false X χ s (twistSpace X χ) χ.inverse s := by
  apply pulled_of_values _ _ _ _ _ _ Iff.rfl (Unitarize.equiv X.read χ).toEquiv
    (Equiv.refl _) (Change.character χ).multiplier
  intro x g q hq hp
  change localValue ((Change.character χ).pullback x.val) g χ.inverse (insertAt s q hq) = _
  rw [tensor_value,← insert_operation]
  rfl

theorem trivial_unitary (K : Type u) [Field K] [NumberField K] :
    IsUnitary (trivialCharacter K) := by
  intro z
  change ‖((1 : ℂˣ)*1).val‖ = 1
  rw [one_mul,Units.val_one,norm_one]

theorem split_unitary (X : IntegralSpace K n) {ω : Idelic K →* ℂˣ}
    (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1) :
    IsUnitary (h.split X.read.discrete) := by
  intro z
  change ‖(ω (z.1,1) * ω (1,z.2)).val‖ = 1
  rw [←map_mul,hu]

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.tensor_value
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.tensor_pull
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.split_unitary

end


-- JrAutoOtherValues
section


/-! # Central characters and field transport on the local functions -/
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
namespace Duality

theorem trivial_value (x : Form K n) (g : Point K n) (p : InfinitePair K n) :
    localValue x g (trivialCharacter K) p = (value x (g * (p.1,1))).down := by
  change (value x (g * (p.1,1))).down * (1 : ℂˣ).val = _
  rw [Units.val_one,mul_one]

theorem central_value (X : IntegralSpace K n) {ω : Idelic K →* ℂˣ} (h : Central X.V ω)
    (x : X.V) (g : Point K n) (p : InfinitePair K n) :
    localValue x.val g (h.split X.read.discrete) p =
      localValue x.val g (trivialCharacter K) (act .central p) := by
  have he := h.action p.2 1 x (g * (p.1,1))
  have hk : (p.1,(1 : FiniteGL K n)) * (Adelic.scalar n p.2,1) =
      (Adelic.scalar n p.2 * p.1,1) :=
    Prod.ext (Adelic.scalar_central _ _) (one_mul _)
  rw [map_one,mul_assoc,hk] at he
  rw [trivial_value]
  change (value x.val (g * (p.1,1))).down * (ω (1,coordinates p.2)).val =
    (value x.val (g * (Adelic.scalar n p.2 * p.1,1))).down
  rw [he,mul_comm]
  rfl

theorem central_pull (X : IntegralSpace K n) {ω : Idelic K →* ℂˣ} (h : Central X.V ω)
    (s : Emb K) :
    pulled .central false X (trivialCharacter K) s X (h.split X.read.discrete) s := by
  apply pulled_of_values _ _ _ _ _ _ Iff.rfl (Equiv.refl _) (Equiv.refl _) (fun _ ↦ 1)
  intro x g q hq hp
  rw [Units.val_one,one_mul,central_value X h,← insert_operation]
  rfl

end Duality

namespace Duality

variable [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ y, f y = algebraMap K L y)
    (X : IntegralSpace K n)

abbrev along : IntegralSpace L n := ClassicalSpace.ordinary (X.read.transport f hf)

theorem along_value (x : Form K n) (g : Point L n) (p : InfinitePair L n) :
    localValue ((Change.isomorphism f hf).pullback x) g (trivialCharacter L) p =
      localValue x ((Change.isomorphism f hf).onGroup g) (trivialCharacter K)
        (applyRing (Adelic.restriction f) p) := by
  let c := Change.isomorphism (n:=n) f hf
  have he : c.onGroup (p.1,1) = ((applyRing (Adelic.restriction f) p).1,1) :=
    Prod.ext rfl (map_one c.fin)
  rw [trivial_value,trivial_value,c.apply_value,map_mul c.onGroup,he,show c.factor (g * (p.1,1)) = 1
    from rfl,Units.val_one]
  exact one_mul _

theorem along_pull (s : Emb L) :
    pulled .fixed (reversed (s.comp f.toAlgHom)) X (trivialCharacter K)
      (base (site (s.comp f.toAlgHom))) (along f hf X) (trivialCharacter L) s := by
  let c := Change.isomorphism (n:=n) f hf
  apply pulled_of_values _ _ _ _ _ _ ((based_real _).trans (real_comp_iff _ _))
    (c.pullback.submoduleMap X.V).toEquiv c.onGroup.toEquiv (fun _ ↦ 1)
  intro x g q hq hp
  change localValue (c.pullback x.val) g _ _ = _
  rw [Units.val_one,one_mul,along_value,insert_reindex]
  exact congrArg (localValue x.val (c.onGroup g) (trivialCharacter K))
    (insert_based _ _ _ hp).symm

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.central_pull
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.along_pull

end


-- JrAutoParameter
section


/-! # Parameters of the product and simultaneous matrix comparison -/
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
namespace Duality

def matrix (r : ArchParameter n) : ℂˣ →* GL (Fin n) ℂ where
  toFun z :=
    ⟨r.matrix z,r.matrix z⁻¹,by
      unfold ArchParameter.matrix
      rw [← LinearMap.toMatrix_mul,← map_mul,mul_inv_cancel,map_one,LinearMap.toMatrix_one],
      by
      unfold ArchParameter.matrix
      rw [← LinearMap.toMatrix_mul,← map_mul,inv_mul_cancel,map_one,LinearMap.toMatrix_one]⟩
  map_one' := by
    apply Units.ext
    change r.matrix 1 = 1
    rw [ArchParameter.matrix,map_one,LinearMap.toMatrix_one]
  map_mul' z w := by
    apply Units.ext
    change r.matrix (z*w) = r.matrix z * r.matrix w
    simp only [ArchParameter.matrix,map_mul,LinearMap.toMatrix_mul]

theorem trace_matrix (r : ArchParameter n) (z : ℂˣ) :
    (matrix r z).val.trace = r.trace z :=
  (LinearMap.trace_eq_matrix_trace ℂ r.b (r.act z)).symm

theorem det_matrix (r : ArchParameter n) (z : ℂˣ) :
    (GeneralLinearGroup.det (matrix r z)).val = LinearMap.det (r.act z) :=
  LinearMap.det_toMatrix r.b (r.act z)

def parameter (r : ArchParameter n) (χ : ClassChar K) (s : Emb K) :
    ℂˣ →* Pair (Fin n) ℂ :=
  (matrix r).prod (χ.inf.comp (infiniteFactor s))

def equivalent (P Q : ℂˣ → Pair (Fin n) ℂ) : Prop :=
  ∃ M : Pair (Fin n) ℂ, ∀ z, M * P z = Q z * M

theorem equivalent.second {P Q : ℂˣ → Pair (Fin n) ℂ} (h : equivalent P Q) (z : ℂˣ) :
    (P z).2 = (Q z).2 := by
  obtain ⟨M,hM⟩ := h
  have e : M.2 * (P z).2 = (Q z).2 * M.2 := congrArg Prod.snd (hM z)
  rw [mul_comm (Q z).2] at e
  exact mul_left_cancel e

theorem equivalent.first {P Q : ℂˣ → Pair (Fin n) ℂ} (h : equivalent P Q) (z : ℂˣ) :
    (P z).1.val.trace = (Q z).1.val.trace := by
  obtain ⟨M,hM⟩ := h
  have e : M.1 * (P z).1 = (Q z).1 * M.1 := congrArg Prod.fst (hM z)
  have e' : M.1.val * (P z).1.val = (Q z).1.val * M.1.val := congrArg Units.val e
  calc
    _ = (M.1.val * (P z).1.val * (M.1⁻¹).val).trace := by
      rw [Matrix.trace_mul_comm,← mul_assoc,Units.inv_mul,one_mul]
    _ = _ := by rw [e',mul_assoc,Units.mul_inv,mul_one]

theorem tensor_trace (p : Pair (Fin n) ℂ) :
    (act .central p).1.val.trace = p.2.val * p.1.val.trace := by
  change ((Matrix.scalar (Fin n) p.2.val) * p.1.val).trace = _
  rw [Matrix.scalar_apply,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.diagonal_mul,← Finset.mul_sum]
  rfl

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.trace_matrix
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.det_matrix
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.equivalent.first
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.tensor_trace

end


-- JrAutoCompact
section


/-! # Compact Cartan and restriction of scalars -/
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
namespace Duality

def compactCartan (p : ComplexPair.{u} n) := conjugation (cartan p)

theorem conjugate_cartan (p : ComplexPair.{u} n) :
    conjugation (cartan p) = cartan (conjugation p) := by
  exact Prod.ext (Units.ext (Matrix.ext fun _ _ ↦ rfl)) (Units.ext rfl)

theorem pull_compact (a : Operation) (b : Bool) (p : ComplexPair.{u} n) :
    pull a b (compactCartan p) = compactCartan (pull a b p) := by
  have h (q : ComplexPair.{u} n) : act a (conjugation q) = conjugation (act a q) :=
    natural _ _ _
  cases b
  · exact (h _).trans (congrArg conjugation (commutes_cartan a p))
  change act a (conjugation (conjugation (cartan p))) = conjugation (cartan (act a (conjugation p)))
  rw [bar_twice,commutes_cartan,h,← conjugate_cartan,bar_twice]

abbrev LatticePair (n : ℕ) := Lattice (Fin n) × Lattice (Fin n)

def both (a : Operation) (b : Bool) (x : LatticePair n) :=
  if b then (weight a x.2,weight a x.1) else (weight a x.1,weight a x.2)

def sumPairing (x y : LatticePair n) := pairing x.1 y.1 + pairing x.2 y.2

theorem both_transpose (a : Operation) (b : Bool) (x y : LatticePair n) :
    sumPairing (both a b x) y = sumPairing x (both (transpose a) b y) := by
  cases b <;> simp [sumPairing,both,transpose_identity,add_comm]

theorem reverse_complex (s : Emb K) (h : reversed s = true) :
    mate (base (site s)) ≠ base (site s) := by
  intro e
  have e' := (based_real s).mp e
  have h' : base (site s) ≠ s := of_decide_eq_true h
  exact h' (((two s).resolve_left h').trans e')

theorem reverse_orient (s : Emb K) (z : ℂˣ) :
    (if reversed s then LocalType.Logarithm.bar z else z) = orient s z := by
  by_cases h : base (site s) = s <;> simp [reversed,orient,h,Ne.symm]

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.pull_compact
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.both_transpose
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.reverse_orient

end


-- JrAutoInvolutions
section


/-! # The hypotheses on both rational involutions and the factor switch -/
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
namespace Duality

/-- Tests on the split group and on its restriction of scalars. -/
structure Pinned.{a} (n : ℕ) (f d : Operation) (b : Bool) : Prop where
  order : ∀ p : ComplexPair.{a} n, pull f b (pull f b p) = p
  compact : ∀ p : ComplexPair.{a} n, pull f b (compactCartan p) = compactCartan (pull f b p)
  split : ∀ p : Pair (Fin n) ℂ, act f (cartan p) = cartan (act f p)
  rational : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p : Pair (Fin n) R),
    act f (applyRing φ p) = applyRing φ (act f p)
  hom : ∀ {R : Type} [CommRing R] (p q : Pair (Fin n) R), act f (p*q) = act f p * act f q
  pins : ∀ g : GL (Fin n) ℂ, GeneralLinearGroup.det g = 1 → act f (g,1) = (g,1)
  dualPins : ∀ g : GL (Fin n) ℂ, GeneralLinearGroup.det g = 1 → act d (g,1) = (g,1)
  root : ∀ x : Lattice (Fin n), ∀ i j, (weight f x).1 i - (weight f x).1 j = x.1 i - x.1 j
  torus : ∀ (x : Lattice (Fin n)) (t : ℂˣ), act f (cocharacter x t) = cocharacter (weight f x) t
  dualTorus : ∀ (x : Lattice (Fin n)) (t : ℂˣ), act d (cocharacter x t) = cocharacter (weight d x) t
  transposed : ∀ x y : Lattice (Fin n), pairing (weight f x) y = pairing x (weight d y)
  transposedRes : ∀ x y : LatticePair n, sumPairing (both f b x) y = sumPairing x (both d b y)

theorem Pinned.valid (n : ℕ) (f : Operation) (b : Bool) : Pinned.{u} n f (transpose f) b where
  order := pull_twice _ _
  compact := pull_compact _ _
  split := commutes_cartan _
  rational := natural _
  hom := compose _
  pins := fixes_derived _
  dualPins := fixes_derived _
  root := roots _
  torus := on_torus _
  dualTorus := on_torus _
  transposed := transpose_identity _
  transposedRes := both_transpose _ _

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.Pinned.valid

end


-- JrAutoRestriction
section


/-! # The Weil parameter on the two dual factors -/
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
namespace Duality
local notation "barC" => LocalType.Logarithm.bar

abbrev Dual (n : ℕ) := Pair (Fin n) ℂ

abbrev LPair (n : ℕ) := (Dual n × Dual n) × Bool

def flipBy (b : Bool) (p : Dual n × Dual n) := if b then p.swap else p

def lmul (p q : LPair n) : LPair n :=
  (p.1 * flipBy p.2 q.1, xor p.2 q.2)

theorem lmul_assoc (p q r : LPair n) : lmul (lmul p q) r = lmul p (lmul q r) := by
  rcases p with ⟨⟨a,b⟩,i⟩
  rcases q with ⟨⟨c,d⟩,j⟩
  rcases r with ⟨⟨e,f⟩,k⟩
  cases i <;> cases j <;> cases k <;> simp [lmul,flipBy,mul_assoc]

/-- The induced parameter for the restriction of scalars model.
The chosen nontrivial coset representative is j with square -1. -/
def induced (P : ℂˣ →* Dual n) : RealWeil → LPair n
| .even z => ((P z,P (barC z)),false)
| .odd z => ((P z,P (barC z * (-1))),true)

theorem induced_one (P : ℂˣ →* Dual n) : induced P 1 = ((1,1),false) := by
  change induced P (.even 1) = _
  simp [induced]

theorem induced_mul (P : ℂˣ →* Dual n) (x y : RealWeil) :
    induced P (x*y) = lmul (induced P x) (induced P y) := by
  change induced P (RealWeil.product x y) = _
  cases x <;> cases y <;>
    simp only [RealWeil.product,induced,lmul,flipBy,if_true,Bool.false_eq_true,if_false,
      Prod.swap_prod_mk,Prod.mk_mul_mk,twice_bar,RealWeil.minus,
      map_mul LocalType.Logarithm.bar,← map_mul P] <;> congr 3 <;> ac_rfl

def actionOnDual (d : Operation) (b : Bool) (p : LPair n) : LPair n :=
  ((act d (flipBy b p.1).1,act d (flipBy b p.1).2),p.2)

theorem actionOnDual_mul (d : Operation) (b : Bool) (p q : LPair n) :
    actionOnDual d b (lmul p q) = lmul (actionOnDual d b p) (actionOnDual d b q) := by
  rcases p with ⟨⟨x,y⟩,i⟩
  rcases q with ⟨⟨z,t⟩,j⟩
  cases i <;> cases b <;> simp [actionOnDual,lmul,flipBy,compose]

def projected (d : Operation) (b : Bool) (P : ℂˣ →* Dual n) (w : ℂˣ) :=
  (actionOnDual d b (induced P (RealWeil.includeComplex w))).1.1

theorem projected_eq (d : Operation) (b : Bool) (P : ℂˣ →* Dual n) (w : ℂˣ) :
    projected d b P w = act d (P (if b then barC w else w)) := by
  cases b <;> rfl

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.induced_mul
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.actionOnDual_mul
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.projected_eq

end


-- JrAutoSimple
section


/-! # Recognizing a simple module in an arbitrary sum of simple modules -/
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
namespace LocalModule
universe v
variable {R : Type u} [Ring R] {V : Type v} [AddCommGroup V] [Module R V]

theorem simple_pair {M N W : Submodule R V} [IsSimpleModule R M] [IsSimpleModule R N]
    (h : M ≤ N ⊔ W) (hn : ¬ M ≤ W) : Nonempty (M ≃ₗ[R] N) := by
  let f := W.mkQ.comp M.subtype
  let g := W.mkQ.comp N.subtype
  have hf : f ≠ 0 := by
    intro h'
    apply hn
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero W).mp
    exact DFunLike.congr_fun h' ⟨x,hx⟩
  have hr (x : M) : f x ∈ LinearMap.range g := by
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (h x.property)
    refine ⟨⟨y,hy⟩,?_⟩
    change W.mkQ y = W.mkQ x.val
    rw [← e,map_add,show W.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hz,add_zero]
  have hg : g ≠ 0 := by
    intro h'
    apply hf
    ext x
    obtain ⟨y,hy⟩ := hr x
    rw [← hy,h']
    rfl
  let e := LinearEquiv.ofInjective g (LinearMap.injective_of_ne_zero hg)
  let φ := e.symm.toLinearMap.comp (f.codRestrict _ hr)
  have hφ : φ ≠ 0 := by
    intro h'
    apply hf
    ext x
    change f x = 0
    have ee : e.symm ⟨f x,hr x⟩ = 0 := DFunLike.congr_fun h' x
    exact congrArg Subtype.val (e.symm.injective (ee.trans (map_zero e.symm).symm))
  exact ⟨LinearEquiv.ofBijective φ (LinearMap.bijective_of_ne_zero hφ)⟩

theorem simple_in_sum {M : Submodule R V} [IsSimpleModule R M] {ι : Type*}
    (N : ι → Submodule R V) (hN : ∀ i, IsSimpleModule R (N i))
    (h : M ≤ ⨆ i, N i) : ∃ i, Nonempty (M ≃ₗ[R] N i) := by
  have a := (isSimpleModule_iff_isAtom (R := R) (M := V) (m := M)).mp inferInstance
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff M).mp a.1
  obtain ⟨s,hs⟩ := Submodule.exists_finset_of_mem_iSup N (h hx)
  rw [← Finset.sup_eq_iSup] at hs
  have hm : M ≤ s.sup N := by
    by_contra hn
    have he : M ⊓ s.sup N = ⊥ := a.2 _ (inf_lt_left.mpr hn)
    have hi : x ∈ M ⊓ s.sup N := ⟨hx,hs⟩
    exact hne (by rwa [he,Submodule.mem_bot] at hi)
  clear hs
  induction s using Finset.induction_on with
  | empty => exact (a.1 (bot_unique hm)).elim
  | insert i s hi ih =>
    rw [Finset.sup_insert] at hm
    by_cases hn : M ≤ s.sup N
    · exact ih hn
    exact ⟨i,simple_pair hm hn⟩

end LocalModule

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.LocalModule.simple_in_sum

end


-- JrAutoTorus
section


/-! # Real abelianization and the local rank-one character -/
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
namespace Duality
local notation "barC" => LocalType.Logarithm.bar

def atReal (s : Emb K) := decide (mate s = s)

def abelian (r : Bool) (z : ℂˣ) := if r then z * barC z else z

def torus (r : Bool) : Subgroup ℂˣ where
  carrier := {z | r = true → barC z = z}
  one_mem' _ := map_one _
  mul_mem' {x y} hx hy hr := by rw [map_mul,hx hr,hy hr]
  inv_mem' {x} hx hr := by rw [map_inv,hx hr]

def reduceWeil (r : Bool) : ℂˣ →* torus r where
  toFun z := ⟨abelian r z,fun e ↦ by simp [abelian,e,map_mul,twice_bar,mul_comm]⟩
  map_one' := Subtype.ext (by simp [abelian])
  map_mul' x y := Subtype.ext (by cases r <;> simp [abelian,mul_mul_mul_comm])

def insertScalar (s : Emb K) (z : torus (atReal s)) : ComplexPair.{u} 1 := (1,z.val)

theorem scalar_over (s : Emb K) (z : torus (atReal s)) : definedOver s (insertScalar s z) :=
  fun e ↦ Prod.ext (map_one (GeneralLinearGroup.map _)) (z.property (decide_eq_true e))

def toComponents (s : Emb K) (z : torus (atReal s)) : LocalWD.Infinity.components K :=
  coordinates (insertAt s (insertScalar s z) (scalar_over s z)).2

theorem scalar_entries (s t : Emb K) (z : torus (atReal s)) :
    (toComponents s z).val t = if t = s then z.val else if t = mate s then barC z.val else 1 := by
  have e : (toComponents s z).val t = (extend s (insertScalar s z) t).2 :=
    congrArg Prod.snd (insert_at _ _ (scalar_over s z) t)
  rw [e,extend]
  split_ifs <;> rfl

def localScalar (s : Emb K) : torus (atReal s) →* LocalWD.Infinity.components K where
  toFun := toComponents s
  map_one' := by
    apply Subtype.ext
    funext t
    rw [scalar_entries]
    simp
  map_mul' z w := by
    apply Subtype.ext
    funext t
    change _ = (toComponents s z).val t * (toComponents s w).val t
    rw [scalar_entries,scalar_entries,scalar_entries]
    split_ifs <;> simp

theorem scalar_reciprocity (s : Emb K) (w : ℂˣ) :
    localScalar s (reduceWeil (atReal s) w) = infiniteFactor s w := by
  apply Subtype.ext
  funext t
  apply Units.ext
  change ((toComponents s (reduceWeil (atReal s) w)).val t).val = ((atWeil s w).val t).val
  rw [scalar_entries,weil_entries]
  by_cases hs : mate s = s
  · by_cases ht : t = s <;> simp [hs,ht,reduceWeil,abelian,atReal] <;> rfl
  by_cases ht : t = s
  · subst t
    simp [reduceWeil,abelian,atReal,hs,Ne.symm hs]
  by_cases hu : t = mate s
  · simp [ht,hu,reduceWeil,abelian,atReal,hs] <;> rfl
  simp [ht,hu]

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.scalar_reciprocity

end
