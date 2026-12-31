import CoreBatch16166
import OneCoefficientField
import CoreBatch16113
import CoreBatch10465
import CoreBatch10924


-- JrAutoCharacter
section


/-! # From a local unitary character to coefficients and parameters of the product -/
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

def localChar (χ : ClassChar K) (s : Emb K) := χ.inf.comp (localScalar s)

theorem localChar_continuous (χ : ClassChar K) (s : Emb K) : Continuous (localChar χ s) := by
  have h (t : Emb K) : Continuous (fun w : torus (atReal s) ↦ ((localScalar s w).val t).val) := by
    change Continuous (fun w : torus (atReal s) ↦ ((toComponents s w).val t).val)
    simp only [scalar_entries]
    split_ifs
    · exact Units.continuous_val.comp continuous_subtype_val
    · exact continuous_star.comp (Units.continuous_val.comp continuous_subtype_val)
    exact continuous_const
  have hf : Continuous (localScalar s) := by
    apply continuous_induced_rng.mpr
    refine continuous_pi fun t ↦ Units.continuous_iff.mpr ⟨h t,?_⟩
    simp only [Function.comp_def,Units.val_inv_eq_inv_val]
    exact (h t).inv₀ fun w ↦ ((localScalar s w).val t).ne_zero
  exact χ.arch.comp hf

theorem localChar_unitary (χ : ClassChar K) (hu : IsUnitary χ)
    (s : Emb K) (w : torus (atReal s)) : ‖(localChar χ s w).val‖ = 1 := by
  have h := hu (1,localScalar s w)
  change ‖(χ.fin 1 * χ.inf (localScalar s w)).val‖ = 1 at h
  rw [map_one,one_mul] at h
  exact h

def secondAt (s : Emb K) (q : ComplexPair.{u} n) (h : definedOver s q) : torus (atReal s) :=
  ⟨q.2,fun e ↦ congrArg Prod.snd (h (of_decide_eq_true e))⟩

theorem components_at (s : Emb K) (q : ComplexPair.{u} n) (h : definedOver s q) :
    localScalar s (secondAt s q h) = coordinates (insertAt s q h).2 := by
  apply Subtype.ext
  funext t
  change (toComponents s _).val t = _
  rw [scalar_entries]
  have he : (coordinates (insertAt s q h).2).val t = (extend s q t).2 :=
    congrArg Prod.snd (insert_at _ _ h t)
  rw [he,extend]
  split_ifs <;> rfl

def localProduct (A : ArchParameter n) {r : Bool} (χ : torus r →* ℂˣ) : ℂˣ →* Dual n :=
  (matrix A).prod (χ.comp (reduceWeil r))

theorem localProduct_eq (A : ArchParameter n) (χ : ClassChar K) (s : Emb K) :
    localProduct A (localChar χ s) = parameter A χ s := by
  apply MonoidHom.ext
  intro z
  refine Prod.ext rfl ?_
  change χ.inf (localScalar s (reduceWeil (atReal s) z)) = χ.inf (infiniteFactor s z)
  rw [scalar_reciprocity]

def outerAt (x : Form K n) (g : Point K n) (s : Emb K) (χ : torus (atReal s) →* ℂˣ)
    (p : ComplexPair.{u} n) : ℂ :=
  if h : definedOver s p then
    (value x (g * ((insertAt s p h).1,1))).down * (χ (secondAt s p h)).val
  else 0

theorem outerAt_eq (x : Form K n) (g : Point K n) (χ : ClassChar K) (s : Emb K) :
    outerAt x g s (localChar χ s) = sectionAt x g χ s := by
  funext p
  simp only [outerAt,sectionAt,localValue,localChar,MonoidHom.comp_apply,components_at]

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.localChar_continuous
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.localProduct_eq
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.outerAt_eq

end


-- JrAutoFactors
section


/-! # Local constituents and the restricted tensor product -/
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
open Duality
namespace LocalModule

/-- The algebra of the local Harish-Chandra pair, its function model
and the local parameters on restriction to the complex Weil group. -/
structure Model.{a} (n : ℕ) where
  R : Type a
  [ring : Ring R]
  ambient : Submodule ℂ (ComplexPair.{a} n → ℂ)
  [action : Module R ambient]
  carries : ∀ (M : Type a) [AddCommGroup M] [Module R M], (ℂˣ →* Dual n) → Prop
  simple : ∀ (M : Type a) [AddCommGroup M] [Module R M] (P : ℂˣ →* Dual n),
    carries M P → IsSimpleModule R M
  unique : ∀ (M N : Type a) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (P Q : ℂˣ →* Dual n), carries M P → carries N Q → Nonempty (M ≃ₗ[R] N) →
    equivalent P Q

attribute [local instance] Model.ring Model.action

namespace Model
variable (B : Model.{u} n)

abbrev Space := Submodule B.R B.ambient

/-- All restricted tensor factors other than the displayed one
supply multiplicity indices. The last formula writes out the local
intertwining property under evaluation at g. -/
def factor (X : IntegralSpace K n) (s : Emb K) (A : ArchParameter n) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Coefficient.{u} V)
    (I : Type u) (e : I → (V →ₗ[Coefficient.{u}] X.V)),
    (⨆ i, LinearMap.range (e i)) = ⊤ ∧
    ∀ χ : torus (atReal s) →* ℂˣ, Continuous χ → (∀ z, ‖(χ z).val‖ = 1) →
      ∃ _ : Module B.R V, B.carries V (localProduct A χ) ∧
      ∀ i (g : Point K n), ∃ T : V →ₗ[B.R] B.ambient,
        ∀ x, (T x).val = outerAt (e i x).val g s χ

def realizes (M : B.Space) (P : ℂˣ →* Dual n) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module B.R V),
    B.carries V P ∧ Nonempty (V ≃ₗ[B.R] M)

variable {B} {P Q : ℂˣ →* Dual n} {M N : B.Space}

theorem realizes.isSimple (h : B.realizes M P) : IsSimpleModule B.R M := by
  obtain ⟨V,_,_,hv,⟨e⟩⟩ := h
  haveI := B.simple _ _ hv
  exact IsSimpleModule.congr e.symm

theorem realizes.compare (hp : B.realizes M P) (hq : B.realizes N Q)
    (h : Nonempty (M ≃ₗ[B.R] N)) : equivalent P Q := by
  obtain ⟨V,_,_,hv,⟨e⟩⟩ := hp
  obtain ⟨W,_,_,hw,⟨d⟩⟩ := hq
  exact B.unique V W P Q hv hw ⟨e.trans (h.some.trans d.symm)⟩

theorem range_realizes {V : Type u} [AddCommGroup V] [Module B.R V]
    (hv : B.carries V P) (T : V →ₗ[B.R] B.ambient) (ht : T ≠ 0) :
    B.realizes (LinearMap.range T) P := by
  haveI := B.simple V P hv
  exact ⟨V,_,_,hv,⟨LinearEquiv.ofInjective T (LinearMap.injective_of_ne_zero ht)⟩⟩

end Model
end LocalModule

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.LocalModule.Model.realizes.compare
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.LocalModule.Model.range_realizes

end


-- JrAutoNonzero
section


/-! # Nonzero coefficients of a global cusp space at every archimedean place -/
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

theorem section_add (x y : Form K n) (g : Point K n) (χ : ClassChar K) (s : Emb K) :
    sectionAt (x+y) g χ s = sectionAt x g χ s + sectionAt y g χ s := by
  funext p
  rw [Pi.add_apply]
  simp only [sectionAt,localValue]
  split
  · rename_i hp
    change ((value x _).down + (value y _).down) * _ = _
    rw [add_mul]
  exact (zero_add _).symm

theorem section_zero (g : Point K n) (χ : ClassChar K) (s : Emb K) :
    sectionAt 0 g χ s = 0 := by
  have h := section_add (0 : Form K n) 0 g χ s
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem section_scale (x : Form K n) (g : Point K n) (χ : ClassChar K) (s : Emb K)
    (c : ℂ) : sectionAt (complexLift.{u} c • x) g χ s = fun p ↦ c * sectionAt x g χ s p := by
  funext p
  simp only [sectionAt,localValue]
  split
  · rw [← mul_assoc]
    rfl
  exact (mul_zero _).symm

theorem insert_identity (s : Emb K) (h : definedOver s (1 : ComplexPair.{u} n)) :
    insertAt s (1 : ComplexPair.{u} n) h = 1 := by
  apply injective_family
  intro t
  rw [insert_at]
  simp only [extend,bar_one,ite_self]
  exact Prod.ext (map_one (GeneralLinearGroup.map _)).symm (map_one (Units.map _)).symm

theorem sections_nonzero (X : IntegralSpace K n) (χ : ClassChar K) (s : Emb K) :
    ∃ f ∈ sectionsAt X χ s, f ≠ 0 := by
  obtain ⟨x,g,hg⟩ := nonzero_value X.minimal
  refine ⟨_,⟨x,g,1,rfl⟩,fun h ↦ hg ?_⟩
  have he := congrFun h 1
  have hd : definedOver s (1 : ComplexPair.{u} n) := fun _ ↦ bar_one
  change 1 * sectionAt x.val g χ s 1 = 0 at he
  rw [one_mul,sectionAt,dif_pos hd,insert_identity,localValue,Prod.fst_one,Prod.snd_one,
      map_one,map_one,Units.val_one,mul_one] at he
  rw [show ((1,1) : Point K n) = 1 from rfl,mul_one] at he
  exact ULift.ext _ _ he

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.sections_nonzero
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.section_scale

end


-- JrAutoHomogeneous
section


/-! # Identifying the local type of any nonzero irreducible coefficient subspace -/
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
open Duality
namespace LocalModule
attribute [local instance] Model.ring Model.action
namespace Model
variable {B : Model.{u} n} {P Q : ℂˣ →* Dual n} {M N : B.Space}

def liesIn (M : B.Space) (S : Set (ComplexPair.{u} n → ℂ)) : Prop :=
  ∀ x ∈ M, x.val ∈ S

def copies (B : Model.{u} n) (S : Set (ComplexPair.{u} n → ℂ)) (P : ℂˣ →* Dual n) :=
  {M : B.Space // B.realizes M P ∧ liesIn M S}

def homogeneous (B : Model.{u} n) (S : Set (ComplexPair.{u} n → ℂ)) (P : ℂˣ →* Dual n) :=
  ∀ f ∈ S, ∃ x : B.ambient, x.val = f ∧ x ∈ ⨆ M : B.copies S P, M.val

variable {S : Set (ComplexPair.{u} n → ℂ)}

theorem homogeneous.exists_copy (h : B.homogeneous S P) (hne : ∃ f ∈ S, f ≠ 0) :
    ∃ M : B.Space, B.realizes M P ∧ liesIn M S := by
  obtain ⟨f,hf,hn⟩ := hne
  obtain ⟨x,hx,hm⟩ := h f hf
  by_contra he
  have he' : (⨆ M : B.copies S P, M.val) ≤ (⊥ : B.Space) :=
    iSup_le fun M ↦ (he ⟨M.val,M.property⟩).elim
  have hz : x = 0 := he' hm
  exact hn (hx.symm.trans (congrArg Subtype.val hz))

theorem homogeneous.compare (h : B.homogeneous S Q) (hp : B.realizes M P) (hm : liesIn M S) :
    equivalent P Q := by
  have hle : M ≤ ⨆ N : B.copies S Q, N.val := by
    intro x hx
    obtain ⟨y,hy,hmem⟩ := h _ (hm _ hx)
    rwa [← show y = x from Subtype.ext hy]
  haveI := hp.isSimple
  obtain ⟨N,he⟩ := simple_in_sum (fun N : B.copies S Q ↦ N.val)
    (fun N ↦ N.property.1.isSimple) hle
  exact hp.compare N.property.1 he

theorem factor.homogeneous {X : IntegralSpace K n} {s : Emb K} {A : ArchParameter n}
    (h : B.factor X s A) (χ : ClassChar K) (hu : IsUnitary χ) :
    B.homogeneous (sectionsAt X χ s) (parameter A χ s) := by
  obtain ⟨V,_,_,I,e,ht,hs⟩ := h
  obtain ⟨_,hv,he⟩ := hs (localChar χ s) (localChar_continuous _ _) (localChar_unitary χ hu s)
  rw [localProduct_eq] at hv
  rintro _ ⟨x,g,c,rfl⟩
  rw [← section_scale]
  let U := ⨆ N : B.copies (sectionsAt X χ s) (parameter A χ s), N.val
  let C (x : X.V) := ∃ v : B.ambient, v.val = sectionAt x.val g χ s ∧ v ∈ U
  have hx : complexLift.{u} c • x ∈ ⨆ i, LinearMap.range (e i) := by rw [ht]; exact trivial
  refine Submodule.iSup_induction _ (motive := C) hx ?_ ?_ ?_
  · rintro i _ ⟨w,rfl⟩
    obtain ⟨T,hT⟩ := he i g
    simp only [outerAt_eq] at hT
    refine ⟨T w,hT w,?_⟩
    by_cases hn : T = 0
    · rw [hn]
      exact U.zero_mem
    have hm : liesIn (B:=B) (LinearMap.range T) (sectionsAt X χ s) := by
      rintro _ ⟨y,rfl⟩
      exact ⟨e i y,g,1,by simp [hT]⟩
    exact Submodule.mem_iSup_of_mem (p:=fun N : B.copies _ _ ↦ N.val)
      ⟨_,range_realizes hv T hn,hm⟩ (LinearMap.mem_range_self T w)
  · exact ⟨0,(section_zero _ _ _).symm,U.zero_mem⟩
  rintro x y ⟨v,hv',h⟩ ⟨w,hw,h'⟩
  refine ⟨v+w,?_,U.add_mem h h'⟩
  exact (congrArg₂ (·+·) hv' hw).trans (section_add _ _ _ _ _).symm

end Model
end LocalModule

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.LocalModule.Model.factor.homogeneous
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.LocalModule.Model.homogeneous.compare

end


-- JrAutoEquivariance
section


/-! # Applying packet equivariance using a shared coefficient -/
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
open Duality
namespace Duality
local notation "barC" => LocalType.Logarithm.bar

def dualProjection (r : Bool) (d : Operation) (b : Bool) (P : ℂˣ →* Dual n) :
    ℂˣ →* Dual n where
  toFun z := if r then act d (P z) else projected d b P z
  map_one' := by
    rw [projected_eq,map_one,map_one,ite_self,map_one,ite_self]
    exact map_one (automorphism _) 
  map_mul' x y := by
    cases r <;> cases b <;> simp only [projected_eq,Bool.false_eq_true,if_false,if_true,
      map_mul,compose]

theorem dualProjection_eq (r : Bool) (d : Operation) (b : Bool) (P : ℂˣ →* Dual n)
    (hc : b = true → r = false) (z : ℂˣ) :
    dualProjection r d b P z = act d (P (if b then barC z else z)) := by
  cases b
  · cases r <;> rfl
  rw [hc rfl]
  rfl

end Duality
namespace LocalModule
attribute [local instance] Model.ring Model.action
namespace Model

def image (B : Model.{u} n) (M : B.Space) : Set (ComplexPair.{u} n → ℂ) :=
  {f | ∃ x ∈ M, x.val = f}

/-- Adams--Vogan's equivariance on irreducible local modules.
No global space or automorphic operation occurs in this condition. -/
def equivariant (B : Model.{u} n) (r : Bool) : Prop :=
  ∀ (a : Operation) (b : Bool), (a ≠ .fixed ∨ b = true) → (b = true → r = false) →
    Pinned.{u} n a (Duality.transpose a) b →
    ∀ (M : B.Space) (P : ℂˣ →* Dual n), B.realizes M P →
      ∃ N : B.Space, B.realizes N (dualProjection r (Duality.transpose a) b P) ∧
        B.image N = (fun f ↦ f ∘ pull a b) '' B.image M

variable {B : Model.{u} n} {r : Bool}

theorem equivariant.comparison (h : B.equivariant r) (a : Operation) (b : Bool)
    (hc : b = true → r = false) {S T : Set (ComplexPair.{u} n → ℂ)}
    (hp : (fun f ↦ f ∘ pull a b) '' S = T) (hne : ∃ f ∈ S, f ≠ 0)
    {P Q : ℂˣ →* Dual n} (hx : B.homogeneous S P) (hy : B.homogeneous T Q) :
    equivalent (dualProjection r (Duality.transpose a) b P) Q := by
  obtain ⟨M,hM,hs⟩ := hx.exists_copy hne
  have he : ∃ N : B.Space, B.realizes N (dualProjection r (Duality.transpose a) b P) ∧
        B.image N = (fun f ↦ f ∘ pull a b) '' B.image M := by
    by_cases ha : a ≠ .fixed ∨ b = true
    · exact h a b ha hc (Pinned.valid _ _ _) _ _ hM
    push_neg at ha
    obtain ⟨rfl,hb⟩ := ha
    rw [Bool.eq_false_iff.mpr hb]
    refine ⟨M,?_,?_⟩
    · rw [show dualProjection r (Duality.transpose .fixed) false P = P from by
        ext1 z
        rw [dualProjection_eq _ _ _ _ (by simp)]
        rfl]
      exact hM
    change B.image M = id '' B.image M
    rw [Set.image_id]
  obtain ⟨N,hN,hf⟩ := he
  apply hy.compare hN
  intro y hY
  have hmem : y.val ∈ B.image N := ⟨y,hY,rfl⟩
  rw [hf] at hmem
  rw [← hp]
  exact Set.image_mono (by rintro _ ⟨x,hx',rfl⟩; exact hs x hx') hmem

end Model
end LocalModule

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.LocalModule.Model.equivariant.comparison

end


-- JrAutoAdamsVogan
section


/-! # The Archimedean correspondence and its application to two global cusps -/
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
open Duality LocalModule

/-- Archimedean local Langlands, including the real parameter and
Adams--Vogan equivariance, with the K-finite realization of the local
module in the restricted tensor product of Grobner--Žunar. -/
structure AdamsVogan (A : InfinityData.{u}) : Prop where
  real : ∀ {F : Type u} [Field F] [NumberField F] {r : ℕ} (hn : 1 < r)
    (X : IntegralSpace F r) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace F),
    v.IsReal → RealWeil.extendsToReal (A.component hn X hx v)
  packets : ∀ {r : ℕ} (hn : 1 < r), ∃ B : Bool → Model.{u} r,
    (∀ t, (B t).equivariant t) ∧
    ∀ {F : Type u} [Field F] [NumberField F] (X : IntegralSpace F r)
      (hx : OnUnitarySpectrum X.read), X.read.Smooth → X.read.UniformBounds →
      X.read.commonIdeal → CompactFamily.finiteAtType X.read → ∀ v : InfinitePlace F,
      (B (atReal (base v))).factor X (base v) (A.component hn X hx v)

namespace AdamsVogan
variable {A : InfinityData.{u}}

theorem factors (H : AdamsVogan A) (G : GrobnerZunar.{u}) (hn : 1 < n) :
    ∃ B : Bool → Model.{u} n, (∀ t, (B t).equivariant t) ∧
      ∀ {F : Type u} [Field F] [NumberField F] (X : IntegralSpace F n)
        (hx : OnUnitarySpectrum X.read) (v : InfinitePlace F),
        (B (atReal (base v))).factor X (base v) (A.component hn X hx v) := by
  obtain ⟨B,hb,hf⟩ := H.packets hn
  refine ⟨B,hb,?_⟩
  intro F _ _ X hx v
  obtain ⟨ω,h,hu⟩ := hx
  have hs := X.read.smooth_of_central h
  have hg := X.read.bounded_of_unitary h hu
  have hi := X.read.infinitesimal_common X.read.infinitesimal
  exact hf X ⟨ω,h,hu⟩ hs hg hi (G.types X.read hn hs hg hi) v

theorem involution (H : AdamsVogan A) (G : GrobnerZunar.{u}) (hn : 1 < n)
    (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (χ : ClassChar K) (η : ClassChar L) (hu : IsUnitary χ) (hv : IsUnitary η)
    (v : InfinitePlace K) (w : InfinitePlace L) (a : Operation) (b : Bool)
    (hc : b = true → mate (base v) ≠ base v)
    (he : pulled a b X χ (base v) Y η (base w)) :
    equivalent (fun z ↦ act (Duality.transpose a)
      (parameter (A.component hn X hx v) χ (base v) (if b then LocalType.Logarithm.bar z else z)))
      (parameter (A.component hn Y hy w) η (base w)) := by
  obtain ⟨B,hb,hf⟩ := H.factors G hn
  have hr : atReal (base v) = atReal (base w) := by simp only [atReal,propext he.1]
  have hbc : b = true → atReal (base v) = false := fun e ↦ decide_eq_false (hc e)
  have hX := (hf X hx v).homogeneous χ hu
  have hY := (hf Y hy w).homogeneous η hv
  rw [← hr] at hY
  have h := (hb _).comparison a b hbc he.2 (sections_nonzero X χ (base v)) hX hY
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun z ↦ ?_⟩
  have t := hM z
  rwa [dualProjection_eq _ _ _ _ hbc] at t

end AdamsVogan

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.AdamsVogan.factors
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.AdamsVogan.involution

end


-- JrAutoSpectrum
section


/-! # The four archimedean character identities and compact-type finiteness -/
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
open Duality

namespace AdamsVogan
variable {A : InfinityData.{u}} (H : AdamsVogan A) (G : GrobnerZunar.{u})

include H G in
theorem central (hn : 1 < n) (X : IntegralSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (v : InfinitePlace K) (z : ℂˣ) : (ω (1,infiniteFactor (base v) z)).val =
      ∏ i, A.characters.row hn X ⟨ω,h,hu⟩ v i z := by
  let hx : OnUnitarySpectrum X.read := ⟨ω,h,hu⟩
  let r := A.component hn X hx v
  have t := H.involution G hn X X hx hx (trivialCharacter K) (h.split X.read.discrete)
    (trivial_unitary K) (split_unitary X h hu) v v .central false (by simp)
    (central_pull X h (base v))
  have hs := t.second z
  change GeneralLinearGroup.det (matrix r z) / (1:ℂˣ) = ω (1,infiniteFactor (base v) z) at hs
  rw [div_one] at hs
  exact (congrArg Units.val hs.symm).trans ((det_matrix r z).trans (A.prod hn X hx v z).symm)

include H G in
theorem twist (hn : 1 < n) (X Y : IntegralSpace K n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) (χ : ClassChar K)
    (hu : IsUnitary χ) (he : X.read.twist χ = Y.read) (v : InfinitePlace K) (z : ℂˣ) :
    twistAt χ (base v) z * (∑ i, A.characters.row hn X hx v i z) =
      ∑ i, A.characters.row hn Y hy v i z := by
  have he' : twistSpace X χ = Y := congrArg ClassicalSpace.ordinary he
  subst Y
  let r := A.component hn X hx v
  let r' := A.component hn (twistSpace X χ) hy v
  have t := H.involution G hn X _ hx hy χ χ.inverse hu (inverse_unitary hu) v v
    .tensor false (by simp) (tensor_pull X χ (base v))
  have hs := t.first z
  change (act .central (parameter r χ (base v) z)).1.val.trace = (matrix r' z).val.trace at hs
  rw [tensor_trace] at hs
  change twistAt χ (base v) z * (matrix r z).val.trace = _ at hs
  rw [trace_matrix,trace_matrix] at hs
  exact (congrArg (twistAt χ (base v) z * ·) (r.sum z)).trans (hs.trans (r'.sum z).symm)

include H G in
theorem transport [Algebra K L] (hn : 1 < n) (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b)
    (he : X.read.transport f hf = Y.read) (v : InfinitePlace L) (z : ℂˣ) :
    (∑ i, A.characters.oriented hn X hx ((base v).comp f.toAlgHom) i z) =
      ∑ i, A.characters.row hn Y hy v i z := by
  have he' : along f hf X = Y := congrArg ClassicalSpace.ordinary he
  subst Y
  let s := (base v).comp f.toAlgHom
  let r := A.component hn X hx (site s)
  let r' := A.component hn (along f hf X) hy v
  have t := H.involution G hn X _ hx hy (trivialCharacter K) (trivialCharacter L)
    (trivial_unitary K) (trivial_unitary L) (site s) v .fixed (reversed s)
    (reverse_complex s) (along_pull f hf X (base v))
  have hs := t.first z
  change (matrix r (if reversed s then LocalType.Logarithm.bar z else z)).val.trace =
    (matrix r' z).val.trace at hs
  rw [reverse_orient,trace_matrix,trace_matrix] at hs
  exact (r.sum (orient s z)).trans (hs.trans (r'.sum z).symm)

include H G in
theorem spectrum : A.characters.SpectrumLaws where
  finiteness X hn hs hb hi _ _ _ _ := G.types X hn hs hb hi
  real hn X hx v hv z := by
    let r := A.component hn X hx v
    exact (r.sum _).trans (((H.real hn X hx v hv).at_real.trace z).trans (r.sum z).symm)
  determinant := H.central G
  tensor := H.twist G
  places := H.transport G

end AdamsVogan

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.AdamsVogan.spectrum

end


-- PeriodAttachment
section



/-! # Attachment with one semisimple comparison per prime above the coefficient prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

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
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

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
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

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

structure PeriodAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep),
    RealBase N → (A.cusps.π π).byDual (A.cusps.π π) →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a)) ∧
        (a = 0 → Observed Y A c π fun t ↦ WithSeparateMaps fun Q' ↦ OrdinaryComparison Y.packets.spectrum Q'.family π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
        Observed Y A c π (fun t ↦ WithSeparateMaps fun Q' ↦ OnePeriod Φ Q'.family.weilSystem Y.packets.spectrum π c t) ∧
        (1 < Fintype.card ι →
          (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
          Observed Y A c π (symmetricForm Q))


theorem PeriodAttachment.sign (H : PeriodAttachment Φ Y A) : SignAttachment Φ Y A := by
  refine ⟨H.real,?_⟩
  intro L N ι _ _ _ _ _ _ _ Q π a hq hc ha p _ V _ c
  obtain ⟨r,u,⟨t,hs,ht,hg,⟨P,hP,hc'⟩⟩,w⟩ := H.cm Q π a hq hc ha V c
  exact ⟨r,u,⟨t,hs,ht,hg,⟨P,hP,hc'.referencePeriods⟩⟩,w⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- SpectrumAttachment
section


/-! # The attachment tests use the reciprocity law of the given spectrum -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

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
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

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
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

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

omit [Fact p.Prime] [CharZero V.D] in
theorem Observed.separate {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {J : LocalSymbols.{u} → (GK K →* GL ι (Closure V.D)) → Prop}
    (hP : P₀.SingleField) (h : Observed Y A c x (J P₀)) :
    Observed Y A c x (fun t ↦ WithSeparateMaps fun S ↦ J S t) := by
  obtain ⟨t,hs,ht,hg,hj⟩ := h
  exact ⟨t,hs,ht,hg,P₀,hP,hj⟩

omit [Fact p.Prime] [CharZero V.D] in
theorem Observed.normalized {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {J : LocalSymbols.{u} → (GK K →* GL ι (Closure V.D)) → Prop}
    (hP : P₀.SingleField) (h : Observed Y A c x (fun t ↦ WithSeparateMaps fun S ↦ J S t)) :
    Observed Y A c x (J P₀) := by
  obtain ⟨t,hs,ht,hg,hj⟩ := h
  exact ⟨t,hs,ht,hg,(WithSeparateMaps.iff hP.norm).mp hj⟩

structure SpectrumAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep),
    RealBase N → (A.cusps.π π).byDual (A.cusps.π π) →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a)) ∧
        (a = 0 → Observed Y A c π fun t ↦ OrdinaryComparison Y.packets.spectrum Y.symbols.family π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
        Observed Y A c π (fun t ↦ OnePeriod Φ Y.symbols.family.weilSystem Y.packets.spectrum π c t) ∧
        (1 < Fintype.card ι →
          (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
          Observed Y A c π (symmetricForm Q))



theorem SpectrumAttachment.period (H : SpectrumAttachment Φ Y A)
    (hP : Y.symbols.SingleField) : PeriodAttachment Φ Y A := by
  constructor
  · intro N ι _ _ _ _ π hN hd a ha p _ V _ c
    obtain ⟨⟨t,ht⟩,h,k⟩ := H.real π hN hd a ha V c
    exact ⟨⟨t,Y.symbols,hP,ht⟩,h,fun ha ↦ Observed.separate
      (J:=fun S ↦ OrdinaryComparison Y.packets.spectrum S.family π c) hP (k ha)⟩
  intro L N ι _ _ _ _ _ _ _ Q π a hq hc ha p _ V _ c
  obtain ⟨⟨t,ht⟩,h,k,o⟩ := H.cm Q π a hq hc ha V c
  exact ⟨⟨t,Y.symbols,hP,ht⟩,h,Observed.separate
    (J:=fun S ↦ OnePeriod Φ S.family.weilSystem Y.packets.spectrum π c) hP k,o⟩

theorem PeriodAttachment.normalized (H : PeriodAttachment Φ Y A)
    (hP : Y.symbols.SingleField) : SpectrumAttachment Φ Y A := by
  constructor
  · intro N ι _ _ _ _ π hN hd a ha p _ V _ c
    obtain ⟨⟨t,ht⟩,h,k⟩ := H.real π hN hd a ha V c
    exact ⟨⟨t,(WithSeparateMaps.iff hP.norm).mp ht⟩,h,fun ha ↦ Observed.normalized
      (J:=fun S ↦ OrdinaryComparison Y.packets.spectrum S.family π c) hP (k ha)⟩
  intro L N ι _ _ _ _ _ _ _ Q π a hq hc ha p _ V _ c
  obtain ⟨⟨t,ht⟩,h,k,o⟩ := H.cm Q π a hq hc ha V c
  exact ⟨⟨t,(WithSeparateMaps.iff hP.norm).mp ht⟩,h,Observed.normalized
    (J:=fun S ↦ OnePeriod Φ S.family.weilSystem Y.packets.spectrum π c) hP k,o⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- ChosenAttachment
section



/-! # The two attachment assertions with one flag at each prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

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
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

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
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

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

def flagComparison (W : Spectra.{u}) (P : DirectArtin.LocalSymbols.{u})
    (π : (W.systems K (Fintype.card ι)).Rep) (D : Coefficient.Comparison V.D)
    (t : GK K →* GL ι (Closure V.D)) : Prop :=
  let κ := (Coefficient.canonical p V.D).exists.choose
  (W.systems K _).classes.level p π →
    oneOrdinaryFlag P (Seed.fieldInc κ) t →
    ∀ v : Place K, (p : OK K) ∈ v.val →
      OrdinaryOperators.Maximal V D.j v (((W.systems K _).finitePart π).raw v)

structure ChosenAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep),
    RealBase N → (A.cusps.π π).byDual (A.cusps.π π) →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a)) ∧
        (a = 0 → Observed Y A c π fun t ↦ flagComparison Y.packets.spectrum Y.symbols π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
        Observed Y A c π (fun t ↦ OnePeriod Φ Y.symbols.family.weilSystem Y.packets.spectrum π c t) ∧
        (1 < Fintype.card ι →
          (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
          Observed Y A c π (symmetricForm Q))



theorem ChosenAttachment.spectrum (H : ChosenAttachment Φ Y A) : SpectrumAttachment Φ Y A := by
  refine ⟨?_,H.cm⟩
  intro N ι _ _ _ _ π hN hd a ha p _ V _ c
  obtain ⟨r,h,k⟩ := H.real π hN hd a ha V c
  refine ⟨r,h,fun e ↦ ?_⟩
  obtain ⟨s,hs,ht,hg,hj⟩ := k e
  exact ⟨s,hs,ht,hg,fun hv hO ↦ hj hv (oneOrdinaryFlag_iff.mpr hO)⟩

theorem SpectrumAttachment.chosen (H : SpectrumAttachment Φ Y A) : ChosenAttachment Φ Y A := by
  refine ⟨?_,H.cm⟩
  intro N ι _ _ _ _ π hN hd a ha p _ V _ c
  obtain ⟨r,h,k⟩ := H.real π hN hd a ha V c
  refine ⟨r,h,fun e ↦ ?_⟩
  obtain ⟨s,hs,ht,hg,hj⟩ := k e
  exact ⟨s,hs,ht,hg,fun hv hO ↦ hj hv (oneOrdinaryFlag_iff.mp hO)⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- OneTraceAttachment
section



/-! # First traces at one Frobenius for the auxiliary realizations -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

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
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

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
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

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
def SeenAtOne (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (c : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep)
    (H : (GK K →* GL ι (Closure V.D)) → Prop) : Prop :=
  ∃ s : GK K →* GL ι (Closure V.D), SingleBlock.Semisimple s.range ∧
    (letI := Valued.mk' c.A.valuation
     Continuous fun g ↦ (s g).val) ∧ firstChoice Y A c x s ∧ H s


omit [Fact p.Prime] [CharZero V.D] in
theorem SeenAtOne.observed {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {J : (GK K →* GL ι (Closure V.D)) → Prop}
    (l : LocalClassification Y) (C : Chebotarev K) (ht : AttachedAt Y.packets.spectrum c x t)
    (h : SeenAtOne Y A c x J) : Observed Y A c x J := by
  obtain ⟨s,hs,hc,hg,hj⟩ := h
  exact ⟨s,hs,hc,hg.all l C ht hc,hj⟩

structure OneTraceAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep),
    RealBase N → (A.cusps.π π).byDual (A.cusps.π π) →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      SeenAtOne Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a)) ∧
        (a = 0 → SeenAtOne Y A c π fun t ↦ flagComparison Y.packets.spectrum Y.symbols π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      SeenAtOne Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
        SeenAtOne Y A c π (fun t ↦ OnePeriod Φ Y.symbols.family.weilSystem Y.packets.spectrum π c t) ∧
        (1 < Fintype.card ι →
          (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
          SeenAtOne Y A c π (symmetricForm Q))



theorem OneTraceAttachment.chosen (H : OneTraceAttachment Φ Y A)
    (hP : Y.symbols.SingleField) (E : ArtinInputs.{u}) (l : LocalClassification Y)
    (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) : ChosenAttachment Φ Y A := by
  constructor
  · intro N ι _ _ _ _ π hN hd a ha p _ V _ c
    obtain ⟨⟨t,ht⟩,h,k⟩ := H.real π hN hd a ha V c
    have h' := reference_attached (W:=Y.packets.spectrum) (π:=π) (c:=c) (t:=t) E
      ⟨Y.symbols,hP,ht⟩
    exact ⟨⟨t,ht⟩,h.observed l (C N) h',fun e ↦ (k e).observed l (C N) h'⟩
  intro L N ι _ _ _ _ _ _ _ Q π a hq hc ha p _ V _ c
  obtain ⟨⟨t,ht⟩,h,k,o⟩ := H.cm Q π a hq hc ha V c
  have h' := reference_attached (W:=Y.packets.spectrum) (π:=π) (c:=c) (t:=t) E
    ⟨Y.symbols,hP,ht⟩
  exact ⟨⟨t,ht⟩,h.observed l (C N) h',k.observed l (C N) h',
    fun hi e ↦ (o hi e).observed l (C N) h'⟩
end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
