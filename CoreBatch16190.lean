import CoreBatch16186


-- JrAutoBorelWeil
section


/-! # Identifying individual Borel–Weil sections with principal minors -/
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
open BUFM.DefiniteWeight
namespace Schur

def opposite (a : Fin n → ℤ) : Fin n → ℤ := fun i ↦ -a i.rev

@[simp] theorem opp_opp (a : Fin n → ℤ) : opposite (opposite a) = a := by
  funext i
  simp [opposite]

theorem dominant {a : Fin n → ℤ} (h : Antitone a) : Antitone (opposite a) :=
  fun _ _ e ↦ neg_le_neg (h (Fin.rev_le_rev.mpr e))

/-- Algebraic sections with the upper Borel on the right. -/
def sectionOf (μ : Fin n → ℤ) (f : GLc n → ℂ) : Prop :=
  f ∈ regular n ∧ ∀ g b : GLc n, b.val.BlockTriangular id →
    f (g*b) = f g * ∏ i, b.val i i ^ (-μ i.rev)

/-- Degree-zero Borel–Weil over the complex numbers in the form of
de Shalit and Goren, §1.2, (1.2.2) and the following paragraph. -/
def BorelWeil : Prop :=
  ∀ n : ℕ, 0 < n → ∀ μ : Fin n → ℤ, Antitone μ →
    ∀ U : Submodule ℂ (GLc n → ℂ), (∀ f ∈ U, sectionOf μ f) →
      (∀ f ∈ U, ∀ g : GLc n, (fun y ↦ f (g⁻¹*y)) ∈ U) → U ≠ ⊥ →
        ∀ f, sectionOf μ f → f ∈ U

def orbit (a : Fin n → ℤ) : Submodule ℂ (GLc n → ℂ) :=
  Submodule.span ℂ (Set.range fun x : GLc n ↦ fun y ↦ vector a (x*y))

theorem translate_section {a : Fin n → ℤ} (ha : Antitone a) (x : GLc n) :
    sectionOf (opposite a) (fun y ↦ vector a (x*y)) := by
  refine ⟨regular_vector ha _,fun g b hb ↦ ?_⟩
  simp only [← mul_assoc,vector_upper _ _ _ hb,opposite,Fin.rev_rev,neg_neg]

theorem orbit_sections {a : Fin n → ℤ} (ha : Antitone a) :
    ∀ f ∈ orbit a, sectionOf (opposite a) f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    exact translate_section ha x
  | zero => exact ⟨(regular n).zero_mem,by simp⟩
  | add f g _ _ h k =>
    exact ⟨(regular n).add_mem h.1 k.1,fun x b hb ↦ by simp [h.2 x b hb,k.2 x b hb,add_mul]⟩
  | smul r f _ h =>
    exact ⟨(regular n).toSubmodule.smul_mem r h.1,fun x b hb ↦
      by simp [h.2 x b hb,mul_assoc]⟩

theorem orbit_stable (a : Fin n → ℤ) :
    ∀ f ∈ orbit a, ∀ g : GLc n, (fun y ↦ f (g⁻¹*y)) ∈ orbit a := by
  intro f hf g
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    exact Submodule.subset_span ⟨x*g⁻¹,funext fun y ↦ congrArg (vector a) (mul_assoc _ _ _)⟩
  | zero => exact (orbit a).zero_mem
  | add f g _ _ h k => exact (orbit a).add_mem h k
  | smul r f _ h => exact (orbit a).smul_mem r h

theorem section_mem (B : BorelWeil) (hn : 0 < n) {a : Fin n → ℤ} (ha : Antitone a)
    {f : GLc n → ℂ} (h : sectionOf (opposite a) f) : f ∈ orbit a := by
  refine B n hn _ (dominant ha) _ (orbit_sections ha) (orbit_stable a) ?_ f h
  have hv : vector a ∈ orbit a :=
    Submodule.subset_span ⟨1,funext fun g ↦ congrArg (vector a) (one_mul g)⟩
  intro he
  rw [he,Submodule.mem_bot] at hv
  have hh := congrFun hv 1
  simp [unit_value] at hh

end Schur

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.section_mem

end


-- JrAutoFactorTensor
section


/-! # Products of finitely many coefficient spaces -/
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
open BUFM.DefiniteWeight
namespace Schur

variable {T : Type u} {a : T → Fin n → ℤ}

def pure (s : Finset T) (g : T → GLc n → ℂ) (x : Places T n) : ULift.{u} ℂ :=
  ULift.up (∏ t ∈ s, g t (x t))

def translates (a : T → Fin n → ℤ) (s : Finset T) :
    Submodule (ULift.{u} ℂ) (Places T n → ULift.{u} ℂ) :=
  Submodule.span _ (Set.range (fun x : Places T n ↦
    pure s (fun t g ↦ vector (a t) (x t * g))))

theorem adjoin [DecidableEq T] {s : Finset T} {i : T} (hi : i ∉ s)
    {f : GLc n → ℂ} (hf : f ∈ orbit (a i))
    {F : Places T n → ULift.{u} ℂ} (hF : F ∈ translates a s) :
    (fun x : Places T n ↦ ULift.up (f (x i)) * F x) ∈ translates a (insert i s) := by
  let U := translates a (insert i s)
  induction hf using Submodule.span_induction with
  | zero =>
    change (fun x ↦ (0 : ULift.{u} ℂ) * F x) ∈ U
    simp only [zero_mul]
    exact U.zero_mem
  | add f g _ _ h k =>
    convert U.add_mem h k using 1
    funext x
    exact add_mul _ _ _
  | smul r f _ h =>
    convert U.smul_mem (ULift.up r) h using 1
    funext x
    exact mul_assoc _ _ _
  | mem _ hf =>
    obtain ⟨y,rfl⟩ := hf
    induction hF using Submodule.span_induction with
    | zero =>
      simp only [Pi.zero_apply,mul_zero]
      exact U.zero_mem
    | add f g _ _ h k =>
      convert U.add_mem h k using 1
      funext x
      exact mul_add _ _ _
    | smul r f _ h =>
      convert U.smul_mem r h using 1
      funext x
      exact mul_left_comm _ _ _
    | mem _ hF =>
      obtain ⟨z,rfl⟩ := hF
      refine Submodule.subset_span ⟨Function.update z i y,?_⟩
      funext x
      apply ULift.ext
      change ∏ t ∈ insert i s, vector (a t) (Function.update z i y t * x t) =
        vector (a i) (y*x i) * ∏ t ∈ s, vector (a t) (z t*x t)
      rw [Finset.prod_insert hi,Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun t ht ↦
        by rw [Function.update_of_ne (show t ≠ i from fun e ↦ hi (e ▸ ht))]

theorem pure_mem (s : Finset T) {g : T → GLc n → ℂ} (h : ∀ i, g i ∈ orbit (a i)) :
    pure s g ∈ translates a s := by
  induction s using Finset.induction_on with
  | empty =>
    exact Submodule.subset_span ⟨1,by ext; simp [pure]⟩
  | @insert i s hi ih =>
    have e : pure (insert i s) g = fun x ↦ ULift.up (g i (x i)) * pure s g x := by
      funext x
      apply ULift.ext
      exact Finset.prod_insert hi
    rw [e]
    exact adjoin hi (h i) ih

end Schur

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.pure_mem

end


-- JrAutoBorelSections
section


/-! # The definite highest weight coefficient space as an exterior tensor product -/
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
open BUFM.DefiniteWeight
namespace Schur

variable {T : Type u} [Fintype T] {a : T → Fin n → ℤ}

/-- Exterior tensor product realized by spanning the products of sections
on distinct factors.  Its left action has highest weight μ. -/
def sections (μ : T → Fin n → ℤ) :
    Submodule (ULift.{u} ℂ) (Places T n → ULift.{u} ℂ) :=
  Submodule.span _ {f | ∃ g : T → GLc n → ℂ, (∀ i, sectionOf (μ i) (g i)) ∧
    f = pure Finset.univ g}

theorem section_space (B : BorelWeil) (hn : 0 < n) (ha : ∀ i, Antitone (a i)) :
    sections (opposite ∘ a) = coefficients a := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact pure_mem _ (fun i ↦ section_mem B hn (ha i) (hg i))
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact Submodule.subset_span ⟨_,fun i ↦ translate_section (ha i) (x i),rfl⟩

theorem coefficient_translate {f : Places T n → ULift.{u} ℂ} (h : f ∈ coefficients a)
    (g : Places T n) : (fun y ↦ f (g*y)) ∈ coefficients a := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    exact Submodule.subset_span ⟨x*g,funext fun y ↦ congrArg (highest a) (mul_assoc _ _ _)⟩
  | zero => exact (coefficients a).zero_mem
  | add f g _ _ h k => exact (coefficients a).add_mem h k
  | smul r f _ h => exact (coefficients a).smul_mem r h

end Schur

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.section_space
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.coefficient_translate

end


-- JrAutoPairedWeights
section


/-! # The other half of a definite weight over a quadratic field -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
open Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}


namespace Schur

variable {μ : Emb K → Fin n → ℤ}

def under (K : Type u) [Field K] [NumberField K] [Algebra K K'] (τ : Emb K') : Emb K :=
  (τ.toRingHom.comp (algebraMap K K')).toRatAlgHom

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem under_selected (σ : Emb K) : under K (selected K' σ) = σ :=
  AlgHom.ext (selected_extends σ)

/-- The type on the selected half is that of the infinite factor.
On its conjugate it is the contragredient type. -/
def extendWeight (K' : Type u) [Field K'] [NumberField K'] [Algebra K K']
    (μ : Emb K → Fin n → ℤ) (τ : Emb K') : Fin n → ℤ :=
  let σ := under K τ
  if τ = selected K' σ then μ σ else opposite (μ σ)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem weight_chosen (μ : Emb K → Fin n → ℤ) (σ : Emb K) :
    extendWeight K' μ (selected K' σ) = μ σ := by
  simp [extendWeight,under_selected]

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem other_half (h : finrank K K' = 2) {τ τ' : Emb K'} (he : τ ≠ τ')
    (h' : under K τ = under K τ') :
    τ = selected K' (under K τ) ∨ τ' = selected K' (under K τ) := by
  let j : Emb K' := selected K' (under K τ)
  letI : Algebra K ℂ := (under K τ).toRingHom.toAlgebra
  letI : Algebra.IsQuadraticExtension K K' := ⟨h⟩
  let u : K' →ₐ[K] ℂ := ⟨τ.toRingHom,fun _ ↦ rfl⟩
  let v : K' →ₐ[K] ℂ := ⟨τ'.toRingHom,fun r ↦ DFunLike.congr_fun h'.symm r⟩
  let w : K' →ₐ[K] ℂ := ⟨j.toRingHom,selected_extends _⟩
  have huv : u ≠ v := fun e ↦ he (AlgHom.ext fun t ↦ DFunLike.congr_fun e t)
  by_cases hw : u = w
  · exact Or.inl (AlgHom.ext fun r ↦ DFunLike.congr_fun hw r)
  have hv := same_other (by rw [Nat.card_eq_fintype_card,AlgHom.card,h])
    huv.symm (Ne.symm hw)
  exact Or.inr (AlgHom.ext fun r ↦ DFunLike.congr_fun hv r)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem extend_eq (W : FiniteVector Q) (hw : W.paired) :
    extendWeight K' W.labels = W.a := by
  funext τ
  by_cases he : τ = selected K' (under K τ)
  · exact (if_pos he).trans (congrArg W.a he.symm)
  exact (if_neg he).trans (funext fun i ↦
    (hw _ τ (Ne.symm he) (selected_extends (under K τ)) i).symm)

def withType (W : FiniteVector Q) (h : ∀ σ, Antitone (μ σ)) : FiniteVector Q :=
  { W with a := extendWeight K' μ
           dominant := fun τ ↦ by
             dsimp only [extendWeight]
             split
             · exact h _
             exact dominant (h _) }

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem paired (W : FiniteVector Q) (h : ∀ σ, Antitone (μ σ)) (hd : finrank K K' = 2) :
    (withType W h).paired := by
  intro τ τ' he hτ i
  have e : under K τ = under K τ' := AlgHom.ext hτ
  change extendWeight K' μ τ' i = -extendWeight K' μ τ i.rev
  dsimp only [extendWeight]
  rw [← e]
  rcases other_half hd he e with hg|hg
  · rw [if_pos hg,if_neg (show τ' ≠ selected K' (under K τ) from
      fun r ↦ he (hg.trans r.symm))]
    rfl
  rw [if_pos hg,if_neg (show τ ≠ selected K' (under K τ) from
    fun r ↦ he (r.trans hg.symm))]
  simp [opposite]

end Schur

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.other_half
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.extend_eq
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.paired

end


-- JrAutoWeightDual
section


/-! # Automorphic forms with coefficients in the opposite weight -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
open Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}


namespace Schur

variable {μ : Emb K → Fin n → ℤ}

abbrev algebraicCoefficients (μ : Emb K → Fin n → ℤ) := sections (opposite ∘ μ)

/-- A finite part embedded in the space of algebraic modular forms.
The weight μ belongs to the infinite constituent. The coefficient
module has the contragredient highest weight. -/
def automorphic (P : RationalChart Q) (W : FiniteVector Q) (μ : Emb K → Fin n → ℤ) : Prop :=
  ∃ f : W.V.space →ₗ[ULift.{u} ℂ] (Q.model.H → algebraicCoefficients μ), Function.Injective f ∧
    (∀ g v h, f (W.V.r g v) h = f v (h*g)) ∧
    (∀ γ v h y, (f v (P.finite γ * h)).val y =
      (f v h).val ((infinity P γ)⁻¹ * y)) ∧
    ∀ v, ∃ U : OpenSubgroup Q.model.H, ∀ g ∈ U, ∀ h, f v (h*g) = f v h

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem from_classical (B : BorelWeil) (hn : 0 < n) (h : ClassicalAt P W) :
    automorphic P W W.labels := by
  obtain ⟨_,_,f,hi,hr,hl,hs,hm,_⟩ := h
  have hv := section_space (a:=W.labels) B hn (fun i ↦ W.dominant (selected K' i))
  have hc (g : Q.model.H) (v : W.V.space) : f v g ∈ algebraicCoefficients W.labels := by
    rw [algebraicCoefficients,hv]
    exact hm _ _
  let F : W.V.space →ₗ[ULift.{u} ℂ] (Q.model.H → algebraicCoefficients W.labels) :=
    LinearMap.pi fun g ↦ ((LinearMap.proj g).comp f).codRestrict _ (hc g)
  refine ⟨F,?_,?_,?_,?_⟩
  · intro v w e
    exact hi (funext fun g ↦ congrArg Subtype.val (congrFun e g))
  · intro g v h
    exact Subtype.ext (funext fun y ↦ hr g v h y)
  · intro γ v h y
    have e := hl γ v h ((infinity P γ)⁻¹ * y)
    rw [mul_inv_cancel_left] at e
    exact e
  intro v
  obtain ⟨U,hu⟩ := hs v
  exact ⟨U,fun g hg h ↦ Subtype.ext (funext fun y ↦ hu g hg h y)⟩

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem to_classical (B : BorelWeil) (hn : 0 < n) (hd : finrank K K' = 2)
    (hμ : ∀ i, Antitone (μ i)) (h : automorphic P W μ) :
    ClassicalAt P (withType W hμ) := by
  obtain ⟨f,hi,hr,hl,hs⟩ := h
  let V := withType W hμ
  have hV : V.labels = μ := funext (weight_chosen μ)
  have hm (v : W.V.space) (g : Q.model.H) :
      (f v g).val ∈ BUFM.DefiniteWeight.coefficients V.labels := by
    rw [hV,← section_space B hn hμ]
    exact (f v g).property
  let F : WeightMaps V :=
    LinearMap.pi fun g ↦ (algebraicCoefficients μ).subtype.comp ((LinearMap.proj g).comp f)
  refine ⟨paired W hμ hd,finite_translates (a:=V.labels) (fun _ ↦ V.dominant _),F,
    ?_,?_,?_,?_,hm,fun v g ↦ coefficient_upper (hm v g)⟩
  · intro v w e
    exact hi (funext fun g ↦ Subtype.ext (congrFun e g))
  · intro g v h y
    exact congrFun (congrArg Subtype.val (hr g v h)) y
  · intro γ v h y
    have e := hl γ v h (infinity P γ * y)
    rw [inv_mul_cancel_left] at e
    exact e
  intro v
  obtain ⟨U,hu⟩ := hs v
  exact ⟨U,fun g hg h y ↦ congrFun (congrArg Subtype.val (hu g hg h)) y⟩

end Schur

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.from_classical
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.to_classical

end


-- JrAutoTensorClass
section


/-! # Local components of discrete and isobaric representations -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

/-- Coordinates of an automorphic tensor before applying any local
Langlands correspondence. -/
structure TensorClass (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  positive : 0 < n
  inf : Emb K → Fin n → ℂ
  V : ∀ v : Place K, LocalSpace (panel v) (ULift.{u} (Fin n))
  simple : ∀ v, (V v).simple
  finite : ∀ᶠ v : Place K in cofinite, HasFixed (V v).compact.act

namespace TensorClass
variable (T : TensorClass K n)

def phi (Y : CuspidalData.{u}) (v : Place K) : Parameter (reference v) n :=
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,T.positive⟩⟩⟩
  LocalFactorsOfCusps.parameterOfRank (by simp)
    ((Y.correspondence.atPlace v).param (T.V v) (T.simple v))

theorem label (Y : CuspidalData.{u}) (v : Place K) [Nonempty (ULift.{u} (Fin n))] :
    ((Y.correspondence.atPlace v).param (T.V v) (T.simple v)).label = finLabel (T.phi Y v) :=
  LocalFactorsOfCusps.rank_label (by simp) _

theorem fixed (Y : CuspidalData.{u}) (v : Place K) :
    HasFixed (T.V v).compact.act ↔ (T.phi Y v).unramified := by
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,T.positive⟩⟩⟩
  rw [(Y.correspondence.atPlace v).spherical _ (T.simple v),T.label,finLabel,cardChange_spherical]
  rfl

theorem semisimple (Y : CuspidalData.{u}) (v : Place K) :
    (T.phi Y v).FrobeniusSemisimple := by
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,T.positive⟩⟩⟩
  have hr {m : ℕ} (e : n = m) (D : Parameter (reference v) m)
      (h : D.FrobeniusSemisimple) :
      (LocalFactorsOfCusps.parameterOfRank e D).FrobeniusSemisimple := by
    subst m
    exact h
  exact hr (by simp) _ ((Y.correspondence.atPlace v).normal (T.V v) (T.simple v))

def profile (Y : CuspidalData.{u}) : DiscreteClass K where
  rank := n
  positive := T.positive
  inf := T.inf
  localAt := T.phi Y
  semisimple := T.semisimple Y

/-- Conjugate self-duality at the finite places, expressed as local
isomorphisms with the actual smooth contragredients. -/
def selfDual : Prop :=
  ∀ s : K ≃ₐ[ℚ] K, ActsAsConjugation s → ∀ v : Place K,
    matchesAlong (x:=Conjugation.moved s.toRingEquiv v) (y:=v)
      (over_moved s v).ring (T.V (Conjugation.moved s.toRingEquiv v))
      (LocalLanglands.SmoothDual.model (T.V v))

end TensorClass

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TensorClass.label
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TensorClass.fixed
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TensorClass.semisimple

end


-- JrAutoDiscreteDual
section


/-! # Conjugate self-duality of the actual discrete factors -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

namespace TensorClass

theorem dual_rank_label {v : Place K} {m : ℕ} (e : n = m)
    {P : Parameter (reference v) m} {D : Parameter (reference v) n}
    (h : P.label = cardChange e D.label) :
    (SplitPair.dual P).label = cardChange e (SplitPair.dual D).label := by
  subst m
  exact SplitPair.dual_label h

variable (T : TensorClass K n)
theorem dual_parameter (hl : degreeOneLaw Y.correspondence) (hG : GelfandKazhdan.{u})
    (hd : DualLaw Y.correspondence) (h : T.selfDual) (s : K ≃ₐ[ℚ] K)
    (hs : ActsAsConjugation s) (v : Place K) :
    (SplitPair.dual (T.phi Y v)).label =
      (relabelParameter s v (T.phi Y (Conjugation.moved s.toRingEquiv v))).label := by
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,T.positive⟩⟩⟩
  have hu := T.simple v
  have hv := transfer_simple (contragredientModel_simple hu) (inner hG _ hu)
  exact relabel_card (by simp) s (T.label Y _) (dual_rank_label (by simp) (T.label Y v))
    ((hd _ hu hv).symm.trans (degreeOneLaw.relabel hl s (T.simple _) hv (h s hs v)))

theorem paired (hl : degreeOneLaw Y.correspondence) (hG : GelfandKazhdan.{u})
    (hd : DualLaw Y.correspondence) (h : T.selfDual) : (T.profile Y).paired := by
  intro s hs
  filter_upwards [eventually_moved s T.finite] with v hv
  obtain ⟨_,g,hg⟩ := relabel_good (T.dual_parameter (Y:=Y) hl hG hd h s hs v)
    ((T.fixed Y _).mp hv)
  let M : Place K → GL (Fin n) ℂ := fun z ↦ (T.phi Y z).r (frob (reference z))⁻¹
  let w := Conjugation.moved s.toRingEquiv v
  have e : Hermitian.dual (M v) = g * M w * g⁻¹ := Units.ext hg
  refine ⟨g⁻¹,?_⟩
  change M w = g⁻¹ * Hermitian.dual (M v) * (g⁻¹)⁻¹
  rw [e,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_inv,inv_mul_cancel_right]

end TensorClass

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TensorClass.dual_parameter
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TensorClass.paired

end


-- JrAutoSatakeTest
section


/-! # Normalized spherical subquotients on the general linear side -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

open BUFM.Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace TransferSatake
variable {b : Place K} {M : LocalSpace (panel b) (Ix.{u} n)}

abbrev test (M : LocalSpace (panel b) (Ix.{u} n)) (z : Ix.{u} n → ℂ) : Prop :=
  diagonalTest (panel b) (ComplexRoots.root complexLift.{u}.toRingHom b)
    (fun i ↦ complexLift (z i)) M.r

def normalized (M : LocalSpace (panel b) (Ix.{u} n)) (z : Ix.{u} n → ℂ) : Prop :=
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  HasFixed M.compact.act ∧ ∃ hz : ∀ i, complexLift.{u} (z i) ≠ 0,
    Panel.Frame.SubquotientOf M.r (Series.action (inducing (panelVal b)
      (ComplexRoots.root complexLift.{u}.toRingHom b) (fun i ↦ complexLift (z i)) hz))

theorem normalized.matching {z y : Ix.{u} n → ℂ} (h : normalized (b:=b) M z)
    (ht : test (b:=b) M y) : ∃ e : Equiv.Perm (Ix.{u} n), ∀ i, z i = y (e i) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  let d := panelVal b
  let w := ComplexRoots.root complexLift.{u}.toRingHom b
  obtain ⟨_,hz,hm⟩ := h
  obtain ⟨A⟩ := hm.occurrence ((placeTopology b).compact_gl _) hz
  have H := A.image (Jacquet.Copies.self M.r)
  obtain ⟨v,hv,hk,he⟩ := ht
  have hc : w.val ^ 2 = (Fintype.card (panel b).K : ULift.{u} ℂ) := by
    dsimp only [w]
    rw [ComplexRoots.square,PlaceRing.size]
  have hs (j : ℕ) (hj : 0 < j) (hn : j ≤ Fintype.card (Ix.{u} n)) :
      sphericalValues w (fun i ↦ complexLift (z i)) j =
      sphericalValues w (fun i ↦ complexLift (y i)) j := by
    obtain ⟨D,X,f,R,hR⟩ := he j hj hn
    exact smul_left_injective (ULift.{u} ℂ) hv
      ((H.on_target R hc (iwasawa d _) v hk).symm.trans hR)
  obtain ⟨e,he⟩ := BUFM.Isobaric.Chamber.same_roots hs
  exact ⟨e,fun i ↦ complexLift.{u}.injective (he i)⟩

theorem LLC [Nonempty (Ix.{u} n)] {D : Parameter (reference b) n}
    (Y : CuspidalData.{u}) (hs : M.simple)
    (he : ((Y.correspondence.atPlace b).param M hs).label = finLabel D)
    (hu : D.unramified) :
    test (b:=b) M (rootsAt (ι:=Ix.{u} n) (finLabel D)) := by
  let B : LocalTheorems.{u} := Y.inductionFromParameters actualInduction
  let L := Y.correspondence.inverse.all B
  have hp : Parameter.LocalClass.spherical (finLabel D) := (cardChange_spherical _ _).mpr hu
  obtain ⟨x,hx,hk,hD⟩ := (L.local_test (ι:=Ix.{u} n) b (finLabel D)).eigenvalues hp
  obtain ⟨e,he⟩ := inverse_at_forward Y.correspondence B M hs _ he
  refine ⟨e x,fun hf ↦ hx (e.injective (hf.trans (map_zero e).symm)),fun g ↦ ?_,?_⟩
  · exact (he g x).symm.trans (congrArg e (hk g))
  intro j hj hnj
  obtain ⟨D,T,i,R,hR⟩ := hD j hj hnj
  refine ⟨D,T,i,R,?_⟩
  have hr := congrArg e hR
  simp only [LinearMap.sum_apply,map_sum,map_smul] at hr ⊢
  exact (Finset.sum_congr rfl (fun i _ ↦ (he (R.line i) x).symm)).trans hr

end TransferSatake
end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferSatake.normalized.matching
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferSatake.LLC

end


-- JrAutoSatakeRoots
section


/-! # The Frobenius polynomial at an unramified principal subquotient -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

open BUFM.Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace TransferSatake
variable {b : Place K} {M : LocalSpace (panel b) (Ix.{u} n)}

open Polynomial

theorem roots_card {ι : Type u} [Fintype ι] [Nonempty ι]
    (e : n = Fintype.card ι) (D : Parameter (reference b) n) :
    (D.r (frob (reference b))⁻¹).val.charpoly =
      ∏ i : ι, (X - C (rootsAt (cardChange e D.label) i)) := by
  subst n
  letI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,Fintype.card_pos⟩⟩
  change (D.r (LocalWeil.geometricLift (reference b) (reference b).frob)).val.charpoly = _
  rw [Parameter.LocalClass.polynomial,LocalBasis.diagonal_poly]
  exact (Equiv.prod_comp (Fintype.equivFin ι)
    (fun i ↦ X - C (Parameter.LocalClass.roots D.label i))).symm

theorem normalized.charpoly [Nonempty (Ix.{u} n)] {D : Parameter (reference b) n}
    {z : Ix.{u} n → ℂ} (h : normalized (b:=b) M z)
    (Y : CuspidalData.{u}) (hs : M.simple)
    (he : ((Y.correspondence.atPlace b).param M hs).label = finLabel D) :
    D.unramified ∧ (D.r (frob (reference b))⁻¹).val.charpoly =
      ∏ i : Ix.{u} n, (X - C (z i)) := by
  have hu : D.unramified := by
    have h' := h.1
    rw [(Y.correspondence.atPlace b).spherical _ hs,he,finLabel,cardChange_spherical] at h'
    exact h'
  obtain ⟨e,hg⟩ := h.matching (LLC (b:=b) Y hs he hu)
  refine ⟨hu,?_⟩
  rw [roots_card (ι:=Ix.{u} n) (by simp)]
  exact (Fintype.prod_equiv e _ _ (fun i ↦ congrArg (fun t ↦ X - C t) (hg i))).symm

end TransferSatake
end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferSatake.roots_card
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferSatake.normalized.charpoly

end


-- JrAutoSatakeRestriction
section


/-! # Reindexing the norm of a twisted Satake parameter -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

open BUFM.Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace TransferSatake
variable {b : Place K} {M : LocalSpace (panel b) (Ix.{u} n)}

open Polynomial

def row (a : Coordinate n) : Twisted.Slots n → ℂ
  | .inl _ => 1
  | .inr (i,true) => (a i).val
  | .inr (i,false) => (a i)⁻¹.val

theorem square (a : Coordinate n) : Twisted.square (Twisted.choose a) = diagonal (row a) := by
  rw [Twisted.square,diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext j
  rcases j with j|⟨j,bit⟩
  · simp [Twisted.frob,Twisted.reflect,Twisted.choose,row]
  cases bit <;> simp [Twisted.frob,Twisted.reflect,Twisted.choose,row]

def undo (B : GL (Fin n) ℂ) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toLinearMap := B.inv.mulVecLin
  invFun := B.val.mulVec
  left_inv x := by
    change B.val *ᵥ B.inv *ᵥ x = _
    rw [mulVec_mulVec,B.val_inv,one_mulVec]
  right_inv x := by
    change B.inv *ᵥ B.val *ᵥ x = _
    rw [mulVec_mulVec,B.inv_val,one_mulVec]

theorem read_diagonal {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : Module.End.IsSemisimple (toLin' A)) (a : Coordinate n)
    (hp : A.charpoly = ∏ i, (X - C (row a i))) :
    ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Twisted.Slots n → ℂ),
      ∀ x, e (A *ᵥ x) = Twisted.square (Twisted.choose a) *ᵥ e x := by
  obtain ⟨p,B,hB⟩ := SatakePolynomial.conjugate ha (row a) hp
  let f := LinearEquiv.piCongrLeft' ℂ (fun _ : Fin n ↦ ℂ) p
  refine ⟨(undo B).trans f,fun x ↦ ?_⟩
  have e : B.inv * A = diagonal (fun i ↦ row a (p i)) * B.inv := by
    rw [hB,← mul_assoc,← mul_assoc,B.inv_val,one_mul]
  rw [square]
  funext i
  change (B.inv *ᵥ (A *ᵥ x)) (p.symm i) =
    (diagonal (row a) *ᵥ ((B.inv *ᵥ x) ∘ p.symm)) i
  rw [mulVec_mulVec,e,← mulVec_mulVec,mulVec_diagonal,mulVec_diagonal,p.apply_symm_apply]
  rfl

end TransferSatake
end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferSatake.square
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferSatake.read_diagonal

end


-- JrAutoSatakeBC
section


/-! # Reading spherical transfer from the two normalized principal subquotients -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

namespace TransferSatake

/-- The unramified local transfer in Mínguez–Sécherre, §§6.3–6.4.
Only normalized principal constituents and a nonzero fixed vector
enter here.  The principal characters are specified by their values on
a uniformizer. -/
def baseChange (Ξ : InertDecompositions Q) (v : Place K)
    (hv : ¬ Completions.SplitAt J v) (U : localIrrep Q v) (y : Place K')
    (M : LocalSpace (panel y) (Ix.{u} n)) : Prop :=
  ∃ (a : Coordinate n) (e : Ix.{u} n ≃ Twisted.Slots n),
    ((Ξ.chart v hv).A.principal a).Constituent U.r ∧
      normalized (b:=y) M (row a ∘ e)

variable {M : LocalSpace (panel y) (Ix.{u} n)}
    {U : localIrrep Q v} {hv : ¬ Completions.SplitAt J v}
    {D : Parameter (reference y) n}

omit [IsGalois K K'] in
theorem baseChange.read (Y : CuspidalData.{u}) (h : baseChange Ξ v hv U y M)
    (hm : M.simple) (he : ((Y.correspondence.atPlace y).param M hm).label = finLabel D)
    (hd : D.FrobeniusSemisimple) : spherical Ξ v hv U y D := by
  obtain ⟨a,e,ha,hp⟩ := h
  obtain ⟨hu,hp⟩ := hp.charpoly Y hm he
  refine ⟨hu,Twisted.choose a,?_,read_diagonal hd a ?_⟩
  · rwa [Twisted.section_eq]
  exact hp.trans (Equiv.prod_comp e (fun i ↦ Polynomial.X - Polynomial.C (row a i)))

end TransferSatake

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferSatake.baseChange.read

end


-- JrAutoHyperspecial
section


/-! # Descent on smooth finite components with arbitrary infinite weight -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

/-- The reverse direction, with the hyperspecial tests and all
identifications made directly on the automorphic representations. -/
def shotton (P : RationalChart Q) (Y : CuspidalData.{u})
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) : Prop :=
  ∀ {S : Set (Place K)} {ℓ : ℕ}, GoodLevel Q S ℓ → CM J →
  ∀ (π : cusp Y K' n), algebraic Y π →
  ∀ (s : K' ≃ₐ[ℚ] K'), ActsAsConjugation s →
  (Y.packets.spectrum.systems K' n).move s π = (Y.packets.spectrum.systems K' n).dual π →
  (∀ y : Place K', Reduction.below K y ∉ S →
    HasFixed ((Y.factors.all K' n).space π y).compact.act) →
  ∃ (W : FiniteVector Q) (μ : Emb K → Fin n → ℤ), (∀ i, Antitone (μ i)) ∧ automorphic P W μ ∧
    ∀ v ∉ S, HasFixed ((W.parts v).r.comp (Q.B.K v).subtype) ∧
      if hs : Completions.SplitAt J v then
        linkedSpaces (v:=selectedPrime J v) ((Y.factors.all K' n).space π (selectedPrime J v))
          (sourceAt E hs (W.parts v))
      else ∀ (y : Place K'), Reduction.below K y = v →
        TransferSatake.baseChange Ξ v hs (W.parts v) y ((Y.factors.all K' n).space π y)

theorem shotton.descent (B : BorelWeil) (hn : 0 < n) (H : shotton P Y Ξ E) :
    hyperspecialDescent P Y Ξ E := by
  intro S ℓ hL hc π ha s hs hd hp
  let F := Y.factors.all K' n
  obtain ⟨W,μ,hμ,hw,hv⟩ := H hL hc π ha s hs hd fun y hy ↦
    (F.fixed_iff Y.correspondence π y).mpr (hp y hy)
  refine ⟨withType W hμ,(to_classical B hn hc.degree hμ hw).occurs,?_⟩
  intro v h
  obtain ⟨hf,ht⟩ := hv v h
  refine ⟨hf,?_⟩
  by_cases hi : Completions.SplitAt J v
  · rw [dif_pos hi] at ht ⊢
    exact ht
  rw [dif_neg hi] at ht ⊢
  intro y hy
  exact (ht y hy).read Y (F.simple π y) (F.parameter_label Y.correspondence π y)
    (Y.semisimple_at π y)

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.shotton.descent

end
