import CoreBatch16128
import CoreBatch00600
import CoreBatch16121
import CoreBatch16189


-- CuspidalExpansion
section




/-! # Cuspidal Fourier expansion over the rational cosets -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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
namespace ClassicalSpace

/-- The usual cuspidal expansion in rank n+1 with probability normalization. -/
def MirabolicSum (X : ClassicalSpace K (n+1)) : Prop :=
  let p := traceCharacter K
  let D := p.unipotent (n+1)
  ∀ μ : Measure D.Domain, IsProbabilityMeasure μ → μ.Regular → ∀ hi : D.Invariant μ,
    ∀ (x : X.V) (g : Point K (n+1)),
    HasSum (p.term X.periods hi x g) (value x.val g).down

theorem MirabolicSum.separation {X : ClassicalSpace K (n+1)} (h : X.MirabolicSum) :
    X.Separation := by
  let p := traceCharacter K
  haveI := AdditiveBox.quotient_compact K (n+1)
  have hc : IsClosed p.principal := AdditiveBox.closed K
  obtain ⟨μ,hμ,hr,hi⟩ := p.right_probability hc (n+1)
  haveI := hμ
  refine ⟨μ,inferInstance,hi,fun x g hx ↦ ?_⟩
  have he : p.term X.periods hi x g = 0 := by
    funext c
    induction c using Quot.inductionOn with
    | _ a => exact hx (FormTests.SplitPhase.block K n a)
  have hs := h μ hμ hr hi x g
  apply ULift.ext
  exact hs.unique (he.symm ▸ (hasSum_zero (α:=ℂ) (β:=FormTests.SplitPhase.Cosets K n)))

end ClassicalSpace
namespace ArchAtPlace.System

variable {A : System.{u}}

structure FourierLaws (A : System.{u}) : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.Vanishing →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      CompactFamily.FixedTypes X
  expansion : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K (n+1)),
    1 < n+1 → X.Smooth → X.UniformBounds → X.Infinitesimal → X.Vanishing →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      (∀ z, ‖(traceCharacter K).phase z‖ = 1) → (∃ z, (traceCharacter K).phase z ≠ 1) →
      X.MirabolicSum

  real : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (h : OnUnitarySpectrum X.read) (v : InfinitePlace K), v.IsReal → AtReal (A.localAt X h v)
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (v : InfinitePlace K) (w : ℂˣ), (ω (1,infiniteFactor (base v) w)).val =
      LinearMap.det ((A.localAt X ⟨ω,h,hu⟩ v).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : IntegralSpace K n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) (χ : ClassChar K),
    IsUnitary χ → X.read.twist χ = Y.read → ∀ v : InfinitePlace K,
      Equivalent (scalarTensor (A.localAt X hx v) (twistAt χ (base v))
        (continuous_twistAt _ _)) (A.localAt Y hy v)
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.read.transport f hf = Y.read → ∀ v : InfinitePlace L,
      Equivalent (A.embeddings.parameters X.read hx ((base v).comp f.toAlgHom))
        (A.localAt Y hy v)



theorem FourierLaws.laws (p : A.FourierLaws) : A.Laws where
  finiteness := p.finiteness
  expansion := by
    intro K _ _ n X hn
    cases n with
    | zero => exact (by omega : False).elim
    | succ n =>
      intro hs hb hz hv ω hω hu hχ hnz
      exact (p.expansion X hn hs hb hz hv ω hω hu hχ hnz).separation
  real := p.real
  determinant := p.determinant
  tensor := p.tensor
  places := p.places

end ArchAtPlace.System
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- JrAutoHCCoefficients
section


/-! # Matrix coefficient maps for a module and its pullback -/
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
namespace HC
variable {r : Bool}

variable {V W : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
  [AddCommGroup W] [Module Coefficient.{u} W]
  {D : Operators.{u} r n V} {E : Operators.{u} r n W}

abbrev Morphism (D : Operators.{u} r n V) :=
  letI := action D
  letI := action (regular r n)
  V →ₗ[AlgebraOf.{u} r n] (domain.{u} r n)

theorem coefficient_map (D : Operators.{u} r n V) (f : V → Fibres.{u} n)
    (hz : f 0 = 0) (ha : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ (c : Coefficient.{u}) x, f (c • x) = c.down • f x)
    (he : ∀ d x, follows d (f x) (f (D d x))) :
    ∃ T : Morphism D, ∀ x, (T x).val = f x := by
  let U : Submodule ℂ (Fibres.{u} n) :=
    { carrier := Set.range f
      zero_mem' := ⟨_,hz⟩
      add_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨_,ha x y⟩
      smul_mem' := by
        rintro c _ ⟨x,rfl⟩
        exact ⟨_,hs ⟨c⟩ x⟩ }
  have hu : stable r U := by
    rintro _ ⟨x,rfl⟩ d
    exact ⟨_,⟨D d x,rfl⟩,he _ _⟩
  let F : V →ₗ[Coefficient.{u}] domain.{u} r n :=
    { toFun x := ⟨f x,hu.le ⟨x,rfl⟩⟩
      map_add' x y := Subtype.ext (ha x y)
      map_smul' c x := Subtype.ext (hs c x) }
  have hF (d x) : F (D d x) = regular r n d (F x) :=
    Subtype.ext ((he d x).unique (regular_spec d (F x)))
  exact ⟨lift D _ F hF,fun x ↦ rfl⟩

theorem move_coefficients (D : Operators.{u} r n V) (T : Morphism D)
    (a : Operation) (b : Bool) :
    ∃ U : Morphism (D ∘ Test.move a b), ∀ x, (U x).val = (T x).val ∘ Duality.pull a b := by
  letI := action D
  letI := action (regular r n)
  apply coefficient_map
  · rw [map_zero]
    rfl
  · intro x y
    rw [map_add]
    rfl
  · intro c x
    rw [← scalar D c x,map_smul,scalar (regular r n)]
    rfl
  intro d x
  dsimp only [Function.comp_apply]
  rw [← letter D _ x,map_smul,letter (regular r n)]
  exact follows.pull a b (regular_spec _ _)

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHCPullback
section


/-! # Equivariance of local coefficient spaces from the packet pullback rule -/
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
namespace HC
variable {r : Bool}

open LocalModule
attribute [local instance] Model.ring Model.action
namespace Packets
variable {B : Packets.{u} r n}

theorem carries_of_represents {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {D : Operators.{u} r n V} {P : ℂˣ →* Dual n} (h : B.represents D P) :
    letI := action D
    B.carries V P := by
  letI := action D
  exact ⟨V,_,_,D,h,⟨LinearEquiv.refl _ _⟩⟩

theorem model_method {M : B.model.Space} {P : ℂˣ →* Dual n}
    (h : B.model.realizes M P) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Coefficient.{u} V)
      (D : Operators.{u} r n V) (_ : B.represents D P) (T : Morphism D),
        Function.Injective T ∧ B.model.image M = Set.range fun x ↦ (T x).val := by
  obtain ⟨A,_,_,hA,⟨f⟩⟩ := h
  obtain ⟨V,_,_,D,hD,⟨e⟩⟩ := hA
  letI : Module B.model.R V := action D
  let e' : V ≃ₗ[B.model.R] A := e
  let t := e'.trans f
  refine ⟨V,_,_,D,hD,M.subtype.comp t.toLinearMap,
    (Submodule.subtype_injective M).comp t.injective,?_⟩
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨v,hv⟩ := t.surjective ⟨x,hx⟩
    exact ⟨v,congrArg (fun z : M ↦ z.val.val) hv⟩
  rintro ⟨v,rfl⟩
  exact ⟨_,(t v).prop,rfl⟩

theorem natural.equivariant (h : B.natural) : B.model.equivariant r := by
  intro a b h₁ h₂ hp M P hM
  obtain ⟨V,_,_,D,hD,T,hi,he⟩ := model_method hM
  obtain ⟨U,hU⟩ := move_coefficients D T a b
  letI := action (D ∘ Test.move a b)
  have hi' : Function.Injective U := by
    intro x y e
    apply hi
    apply Subtype.ext
    funext p
    have e' := congrArg (fun w : domain.{u} r n ↦ w.val) e
    dsimp only at e'
    rw [hU,hU] at e'
    simpa only [Function.comp_apply,pull_twice] using congrFun e' (Duality.pull a b p)
  have hD' := h a b h₁ h₂ hp D P hD
  letI : Module B.model.R V := action (D ∘ Test.move a b)
  have hv : B.model.carries V (dualProjection r (Duality.transpose a) b P) :=
    carries_of_represents hD'
  refine ⟨LinearMap.range U,⟨V,_,_,hv,⟨LinearEquiv.ofInjective U hi'⟩⟩,?_⟩
  rw [he]
  ext g
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,⟨x,rfl⟩,(hU x).symm⟩
  rintro ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨_,⟨x,rfl⟩,hU x⟩

end Packets

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHCMatrices
section


/-! # Matrix and character factors of the local operators -/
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
namespace HC
variable {r : Bool}

def matrixPart (p : ComplexPair.{u} n) : ComplexPair.{u} n := (p.1,1)

theorem over.matrix {p : ComplexPair.{u} n} (h : over r p) : over r (matrixPart p) := by
  intro e
  exact Prod.ext (by have he := congrArg Prod.fst (h e); exact he) (map_one (Units.map (starRingEnd ℂ).toMonoidHom))

def Rotation.matrix (k : Rotation.{u} r n) : Rotation.{u} r n where
  point := matrixPart k.point
  field := k.field.matrix
  compact := Prod.ext (by have he := congrArg Prod.fst k.compact; exact he)
    (inv_one.trans (map_one (Units.map (starRingEnd ℂ).toMonoidHom)).symm)

def Line.matrix (l : Line.{u} r n) : Line.{u} r n where
  path t := matrixPart (l.path t)
  field t := (l.field t).matrix
  cont := l.cont.fst.prodMk continuous_const
  start := Prod.ext (by have he := congrArg Prod.fst l.start; exact he) rfl
  add t u := Prod.ext (by have he := congrArg Prod.fst (l.add t u); exact he) (one_mul _).symm

def matrixOnly : Test.{u} r n → Prop
| .rotate k => k.point.2 = 1
| .derive l => ∀ t, (l.path t).2 = 1

abbrev MatrixTest.{a} (r : Bool) (n : ℕ) := {d : Test.{a} r n // matrixOnly d}

def Rotation.first (k : Rotation.{u} r n) : MatrixTest.{u} r n := ⟨.rotate k.matrix,rfl⟩

def Line.first (l : Line.{u} r n) : MatrixTest.{u} r n := ⟨.derive l.matrix,fun _ ↦ rfl⟩

def second (p : ComplexPair.{u} n) (h : over r p) : torus r :=
  ⟨p.2,fun e ↦ congrArg Prod.snd (h e)⟩

def lineAt (l : Line.{u} r n) (χ : torus r →* ℂˣ) (t : ℝ) : ℂ :=
  (χ (second (l.path t) (l.field t))).val

theorem line_start (l : Line.{u} r n) (χ : torus r →* ℂˣ) : lineAt l χ 0 = 1 := by
  have h : second (l.path 0) (l.field 0) = 1 := Subtype.ext (congrArg Prod.snd l.start)
  rw [lineAt,h,map_one,Units.val_one]

theorem derivative (l : Line.{u} r n) (χ : torus r →* ℂˣ) (hχ : Continuous χ) :
    Differentiable ℝ (lineAt l χ) := by
  apply SmoothTest.character _ (line_start l χ)
  · intro t u
    have h : second (l.path (t+u)) (l.field (t+u)) =
        second (l.path t) (l.field t) * second (l.path u) (l.field u) :=
      Subtype.ext (congrArg Prod.snd (l.add t u))
    rw [lineAt,h,map_mul,Units.val_mul]
    rfl
  exact Units.continuous_val.comp (hχ.comp (l.cont.snd.subtype_mk _))

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHCAtPlace
section


/-! # Translation at a single archimedean place -/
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
namespace HC
variable {r : Bool}

variable {s : Emb K} {p q : ComplexPair.{u} n}

theorem asField (h : over (atReal s) p) : definedOver s p :=
  fun e ↦ h (decide_eq_true e)

theorem over_mul (hp : definedOver s p) (hq : definedOver s q) : definedOver s (p*q) :=
  fun e ↦ (bar_mul p q).trans (congrArg₂ (· * ·) (hp e) (hq e))

theorem over_mul_iff (hq : definedOver s q) : definedOver s (p*q) ↔ definedOver s p := by
  refine ⟨fun h e ↦ ?_,fun h ↦ over_mul h hq⟩
  have he := h e
  rw [bar_mul,hq e] at he
  exact mul_right_cancel he

theorem insert_matrix (h : definedOver s p) (h' : definedOver s (matrixPart p)) :
    (insertAt s (matrixPart p) h').1 = (insertAt s p h).1 := by
  apply Units.ext
  apply matrix_ext
  intro t
  have e : (extend s (matrixPart p) t).1 = (extend s p t).1 := by
    simp only [Duality.extend]
    split_ifs <;> rfl
  rw [← insert_at s _ h',← insert_at s _ h] at e
  exact congrArg Units.val e

def translation (s : Emb K) (p : ComplexPair.{u} n) (h : definedOver s p) : Point K n :=
  ((insertAt s p h).1,1)

theorem translate_identity (h : definedOver s (1 : ComplexPair.{u} n)) :
    translation s 1 h = 1 := by
  rw [translation,insert_identity]
  rfl

theorem translate_factors (hp : definedOver s p) (hq : definedOver s q)
    (h' : definedOver s (matrixPart q)) (g : Point K n) :
    g * translation s (p*q) (over_mul hp hq) =
      (g * translation s p hp) * translation s (matrixPart q) h' := by
  rw [mul_assoc,translation,translation,translation,insert_mul s p q hp hq,
    insert_matrix hq h']
  simp only [Prod.mk_mul_mk,Prod.fst_mul,one_mul]

theorem second_mul (hp : definedOver s p) (hq : over (atReal s) q) :
    secondAt s (p*q) (over_mul hp (asField hq)) = secondAt s p hp * second q hq :=
  Subtype.ext rfl

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHCProduct
section


/-! # The product with a local torus character in function coordinates -/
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
namespace HC
variable {r : Bool}

variable {s : Emb K} {p q : ComplexPair.{u} n}

theorem product_value (x : Form K n) (g : Point K n) (χ : torus (atReal s) →* ℂˣ)
    (hp : definedOver s p) (hq : over (atReal s) q) :
    outerAt x g s χ (p*q) =
      ((value x ((g * translation s p hp) *
        translation s (matrixPart q) (asField hq.matrix))).down *
        (χ (secondAt s p hp)).val) * (χ (second q hq)).val := by
  rw [outerAt,dif_pos (over_mul hp (asField hq)),second_mul hp hq,map_mul,Units.val_mul]
  change (value x (g * translation s (p*q) _)).down * _ = _
  rw [← mul_assoc,translate_factors hp (asField hq) (asField hq.matrix)]

theorem absent (x : Form K n) (g : Point K n) (χ : torus (atReal s) →* ℂˣ)
    (hp : ¬ definedOver s p) (hq : over (atReal s) q) :
    outerAt x g s χ (p*q) = 0 := by
  rw [outerAt,dif_neg (mt (over_mul_iff (asField hq)).mp hp)]

theorem value_add (x y : Form K n) (g : Point K n) (χ : torus (atReal s) →* ℂˣ) :
    outerAt (x+y) g s χ = outerAt x g s χ + outerAt y g s χ := by
  funext p
  simp only [Pi.add_apply,outerAt]
  split
  · exact add_mul _ _ _
  exact (zero_add _).symm

theorem value_smul (x : Form K n) (g : Point K n) (χ : torus (atReal s) →* ℂˣ)
    (c : Coefficient.{u}) :
    outerAt (c • x) g s χ = c.down • outerAt x g s χ := by
  funext p
  simp only [Pi.smul_apply,outerAt,smul_eq_mul]
  split
  · exact mul_assoc _ _ _
  exact (mul_zero _).symm

theorem value_zero (g : Point K n) (χ : torus (atReal s) →* ℂˣ) : outerAt 0 g s χ = 0 := by
  rw [← zero_smul Coefficient.{u} (0 : Form K n),value_smul]
  exact zero_smul ℂ _

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHCActions
section


/-! # The compact action and the Lie product rule at an archimedean place -/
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
namespace HC
variable {r : Bool}

/-- Action of a single local test by right translation in the
GLₙ factor, or the derivative of this translation. -/
def actsAt (s : Emb K) (d : Test.{u} (atReal s) n) (x y : Form K n) : Prop :=
  match d with
  | .rotate k => ∀ g, value x (g * translation s k.point (asField k.field)) = value y g
  | .derive l => ∀ g, HasDerivAt
      (fun t ↦ (value x (g * translation s (l.path t) (asField (l.field t)))).down)
      (value y g).down 0

variable {s : Emb K} {x y : Form K n} {χ : torus (atReal s) →* ℂˣ}

theorem compact_action (g : Point K n) (k : Rotation.{u} (atReal s) n)
    (h : actsAt s (.rotate k.matrix) x y) :
    follows (.rotate k) (outerAt x g s χ)
      ((χ (second k.point k.field)).val • outerAt y g s χ) := by
  intro p
  by_cases hp : definedOver s p
  · rw [product_value x g χ hp k.field,Pi.smul_apply,smul_eq_mul,outerAt,dif_pos hp]
    have he := h (g * translation s p hp)
    exact (congrArg (fun u : Coefficient.{u} ↦ u.down * (χ (secondAt s p hp)).val *
      (χ (second k.point k.field)).val) he).trans (mul_comm _ _)
  rw [absent x g χ hp k.field,Pi.smul_apply,outerAt,dif_neg hp,smul_zero]


theorem lie_action (g : Point K n) (l : Line.{u} (atReal s) n)
    (hχ : Continuous χ) (h : actsAt s (.derive l.matrix) x y) :
    follows (.derive l) (outerAt x g s χ)
      (outerAt y g s χ + deriv (lineAt l χ) 0 • outerAt x g s χ) := by
  intro p
  by_cases hp : definedOver s p
  · let u := g * translation s p hp
    let z := (χ (secondAt s p hp)).val
    let f (t : ℝ) :=
      (value x (u * translation s (l.matrix.path t) (asField (l.matrix.field t)))).down
    have he : HasDerivAt f (value y u).down 0 := h u
    have h₀ : f 0 = (value x u).down := by
      have ht : translation s (l.matrix.path 0) (asField (l.matrix.field 0)) = 1 := by
        have h1 : definedOver s (1 : ComplexPair.{u} n) := fun _ ↦ bar_one
        exact (show translation s (l.matrix.path 0) _ = translation s 1 h1 by
          simp only [l.matrix.start]).trans (translate_identity h1)
      simp only [f,ht,mul_one]
    have h₁ := (he.mul_const z).mul ((derivative l χ hχ 0).hasDerivAt)
    rw [line_start,mul_one,h₀] at h₁
    have eh (t : ℝ) : outerAt x g s χ (p*l.path t) = (f t * z) * lineAt l χ t :=
      product_value _ _ _ hp (l.field t)
    simp only [eh,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm (deriv _ _),outerAt,dif_pos hp,outerAt,dif_pos hp]
    exact h₁
  have eh (t : ℝ) : outerAt x g s χ (p*l.path t) = 0 := absent _ _ _ hp (l.field t)
  simp only [eh,Pi.add_apply,Pi.smul_apply]
  rw [outerAt,dif_neg hp,outerAt,dif_neg hp,smul_zero,zero_add]
  exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHCExternal
section


/-! # Evaluation is an intertwiner for the external tensor product -/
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
namespace HC
variable {r : Bool}

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]

abbrev GLAction.{a} (r : Bool) (n : ℕ) (V : Type a) [AddCommGroup V]
    [Module Coefficient.{a} V] := MatrixTest.{a} r n → Module.End Coefficient.{a} V

/-- The action of the external tensor product with a character on
the same underlying vector space. -/
def outer (D : GLAction.{u} r n V) (χ : torus r →* ℂˣ) : Operators.{u} r n V
| .rotate k => complexLift.{u} (χ (second k.point k.field)).val • D k.first
| .derive l => D l.first + complexLift.{u} (deriv (lineAt l χ) 0) • LinearMap.id

variable {s : Emb K} {X : IntegralSpace K n}

theorem intertwining (D : GLAction.{u} (atReal s) n V)
    (e : V →ₗ[Coefficient.{u}] X.V)
    (he : ∀ d x, actsAt s d.val (e x).val (e (D d x)).val)
    (g : Point K n) (χ : torus (atReal s) →* ℂˣ) (hχ : Continuous χ) :
    ∃ T : Morphism (outer D χ), ∀ x, (T x).val = outerAt (e x).val g s χ := by
  apply coefficient_map
  · rw [map_zero]
    exact value_zero _ _
  · intro x y
    rw [map_add]
    exact value_add _ _ _ _
  · intro c x
    rw [map_smul]
    exact value_smul _ _ _ _
  rintro (k|l) x
  · rw [outer,LinearMap.smul_apply,map_smul,Submodule.coe_smul_of_tower,value_smul]
    exact compact_action g k (he k.first x)
  rw [outer,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,value_add,value_smul]
  exact lie_action g l hχ (he l.first x)

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHCTensor
section


/-! # A restricted tensor factor yields all required local coefficient maps -/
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
namespace HC
variable {r : Bool}

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]

open scoped TensorProduct
variable {M : Type u} [AddCommGroup M] [Module Coefficient.{u} M]
  {X : IntegralSpace K n} {s : Emb K}

def along (e : V ⊗[Coefficient.{u}] M ≃ₗ[Coefficient.{u}] X.V) (m : M) :
    V →ₗ[Coefficient.{u}] X.V :=
  e.toLinearMap.comp ((TensorProduct.mk Coefficient.{u} V M).flip m)

theorem span_all (e : V ⊗[Coefficient.{u}] M ≃ₗ[Coefficient.{u}] X.V) :
    (⨆ m, LinearMap.range (along (X:=X) e m)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨z,rfl⟩ := e.surjective x
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul x y => exact Submodule.mem_iSup_of_mem y ⟨x,rfl⟩

/-- The algebraic local multiplicity factor of the restricted
tensor product, with the Harish-Chandra action in the chosen slot. -/
def split (X : IntegralSpace K n) (s : Emb K) (D : GLAction.{u} (atReal s) n V) : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module Coefficient.{u} M)
    (e : V ⊗[Coefficient.{u}] M ≃ₗ[Coefficient.{u}] X.V),
    ∀ d m x, actsAt s d.val (e (x ⊗ₜ[Coefficient.{u}] m)).val
      (e (D d x ⊗ₜ[Coefficient.{u}] m)).val

variable {D : GLAction.{u} (atReal s) n V}
    {B : Packets.{u} (atReal s) n} {A : ArchParameter n}

theorem split.factor (h : split X s D)
    (he : ∀ χ : torus (atReal s) →* ℂˣ, Continuous χ → (∀ z, ‖(χ z).val‖ = 1) →
      B.represents (outer D χ) (localProduct A χ)) :
    B.model.factor X s A := by
  obtain ⟨M,_,_,e,hf⟩ := h
  refine ⟨V,_,_,M,along (X:=X) e,span_all (X:=X) e,?_⟩
  intro χ hχ hu
  refine ⟨action (outer D χ),Packets.carries_of_represents (he χ hχ hu),?_⟩
  intro m g
  exact intertwining (s:=s) (X:=X) D (along (X:=X) e m) (fun d x ↦ hf d m x) g χ hχ

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHCLocal
section


/-! # From an actual local Harish-Chandra factor to coefficient spaces -/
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
namespace HC
variable {r : Bool}

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]

/-- The single-factor correspondence for GLₙ over ℝ or ℂ and the
correspondence for GLₙ × GL₁, with the torus normalized by reciprocity. -/
structure Local.{a} (r : Bool) (n : ℕ) where
  packets : Packets.{a} r n
  gl : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V],
    GLAction.{a} r n V → ArchParameter n → Prop
  real : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
    (D : GLAction.{a} r n V) (P : ArchParameter n), gl D P → r = true →
      RealWeil.extendsToReal P
  product : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
    (D : GLAction.{a} r n V) (P : ArchParameter n), gl D P →
    ∀ χ : torus r →* ℂˣ, Continuous χ → (∀ z, ‖(χ z).val‖ = 1) →
      packets.represents (outer D χ) (localProduct P χ)

/-- One local factor in the algebraic restricted tensor product of
the compact-finite part. -/
def factor (X : IntegralSpace K n) (s : Emb K) (B : Local.{u} (atReal s) n)
    (P : ArchParameter n) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Coefficient.{u} V)
    (D : GLAction.{u} (atReal s) n V), split X s D ∧ B.gl D P

theorem is_real {v : InfinitePlace K} (hv : v.IsReal) : atReal (base v) = true := by
  apply decide_eq_true
  exact AlgHom.ext fun x ↦ DFunLike.congr_fun
    (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hv)) x

variable {X : IntegralSpace K n} {s : Emb K} {v : InfinitePlace K} {P : ArchParameter n}

theorem factor.real {B : Local.{u} (atReal (base v)) n} (h : factor X (base v) B P)
    (hv : v.IsReal) : RealWeil.extendsToReal P := by
  obtain ⟨_,_,_,D,_,hd⟩ := h
  exact B.real D P hd (is_real hv)

theorem factor.sections {B : Local.{u} (atReal s) n} (h : factor X s B P) :
    B.packets.model.factor X s P := by
  obtain ⟨_,_,_,D,hs,hd⟩ := h
  exact hs.factor (B.product D P hd)

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoArchimedean
section


/-! # Local automorphisms and the unrestricted archimedean tensor factors -/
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

/-- The archimedean correspondence and the restricted tensor
theorem. The local automorphism law concerns arbitrary irreducible
Harish-Chandra modules and has no dependence on an automorphic
realization. -/
def Archimedean (A : InfinityData.{u}) : Prop :=
  ∀ {r : ℕ} (hn : 1 < r), ∃ B : ∀ t : Bool, HC.Local.{u} t r,
    (∀ t, (B t).packets.natural) ∧
    ∀ {F : Type u} [Field F] [NumberField F] (X : IntegralSpace F r)
      (hx : OnUnitarySpectrum X.read), X.read.Smooth → X.read.UniformBounds →
      X.read.commonIdeal → CompactFamily.finiteAtType X.read → ∀ v : InfinitePlace F,
        HC.factor X (base v) (B (atReal (base v))) (A.component hn X hx v)

namespace Archimedean
variable {A : InfinityData.{u}}

theorem adamsVogan (H : Archimedean A) (G : Admissibility.{u}) : AdamsVogan A where
  real hn X hx v hv := by
    obtain ⟨B,_,h⟩ := H hn
    obtain ⟨ω,hω,hu⟩ := hx
    have hs := X.read.smooth_of_central hω
    have hb := X.read.bounded_of_unitary hω hu
    have hi := X.read.infinitesimal_common X.read.infinitesimal
    exact (h X ⟨ω,hω,hu⟩ hs hb hi (GrobnerZunar.types G.grobnerZunar X.read hn hs hb hi) v).real hv
  packets hn := by
    obtain ⟨B,hb,h⟩ := H hn
    exact ⟨fun t ↦ (B t).packets.model,fun t ↦ (hb t).equivariant,
      fun X hx hs hg hi ht v ↦ (h X hx hs hg hi ht v).sections⟩

theorem spectrum (H : Archimedean A) (G : Admissibility.{u}) :
    A.characters.SpectrumLaws :=
  G.spectrum (H.adamsVogan G)

end Archimedean

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHCFirst
section


/-! # Restriction to the first factor of a local product -/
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
namespace HC
variable {r : Bool}

variable {V W : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
  [AddCommGroup W] [Module Coefficient.{u} W]
  {D : GLAction.{u} r n V} {E : GLAction.{u} r n W}
  {χ η : torus r →* ℂˣ}

theorem rotation_fst {k : Rotation.{u} r n} (h : k.point.2 = 1) : k.matrix = k := by
  cases k with
  | mk point hf hc =>
    have he : matrixPart point = point := Prod.ext rfl h.symm
    simp only [Rotation.matrix,he]

theorem line_fst {l : Line.{u} r n} (h : ∀ t, (l.path t).2 = 1) : l.matrix = l := by
  cases l with
  | mk p hf hc h₀ ha =>
    have he : (fun t ↦ matrixPart (p t)) = p := funext fun t ↦ Prod.ext rfl (h t).symm
    simp only [Line.matrix,he]

theorem outer_first (D : GLAction.{u} r n V) (χ : torus r →* ℂˣ)
    (d : MatrixTest.{u} r n) : outer D χ d.val = D d := by
  rcases d with ⟨k|l,h⟩
  · have e : k.first = ⟨.rotate k,h⟩ := Subtype.ext
      (congrArg Test.rotate (rotation_fst (k:=k) h))
    have e' : second k.point k.field = 1 := Subtype.ext h
    change complexLift.{u} (χ (second k.point k.field)).val • D k.first = _
    rw [e,e',map_one,Units.val_one,map_one,one_smul]
  have e : l.first = ⟨.derive l,h⟩ := Subtype.ext
    (congrArg Test.derive (line_fst (l:=l) h))
  have h' : lineAt l χ = fun _ ↦ 1 := by
    funext t
    have ht : second (l.path t) (l.field t) = 1 := Subtype.ext (h t)
    rw [lineAt,ht,map_one,Units.val_one]
  change D l.first + complexLift.{u} (deriv (lineAt l χ) 0) • LinearMap.id = _
  rw [e,h',deriv_const,map_zero,zero_smul,add_zero]

def simpleGL (D : GLAction.{u} r n V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule Coefficient.{u} V,
    (∀ d, ∀ x ∈ U, D d x ∈ U) → U = ⊥ ∨ U = ⊤

def relatedGL (D : GLAction.{u} r n V) (E : GLAction.{u} r n W) : Prop :=
  ∃ f : V ≃ₗ[Coefficient.{u}] W, ∀ d x, f (D d x) = E d (f x)

theorem simpleGL.outer (h : simpleGL D) (χ : torus r →* ℂˣ) :
    irreducible (HC.outer D χ) :=
  ⟨h.1,fun U hu ↦ h.2 U fun d x hx ↦ by rw [← outer_first D χ d]; exact hu _ _ hx⟩

theorem related.restrict (h : related (outer D χ) (outer E η)) : relatedGL D E := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun d x ↦ by rw [← outer_first D χ d,← outer_first E η d,hf]⟩

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- JrAutoHCDerivative
section


/-! # A one-parameter character is determined by its derivative -/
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
namespace HC
variable {r : Bool}

variable {V W : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
  [AddCommGroup W] [Module Coefficient.{u} W]
  {D : GLAction.{u} r n V} {E : GLAction.{u} r n W}
  {χ η : torus r →* ℂˣ}

theorem related.deriv_eq (h : related (outer D χ) (outer E η)) (hn : Nontrivial V)
    (l : Line.{u} r n) : deriv (lineAt l χ) 0 = deriv (lineAt l η) 0 := by
  obtain ⟨f,hf⟩ := h
  have eh (x : V) : f (D l.first x) = E l.first (f x) := by
    rw [← outer_first D χ l.first,← outer_first E η l.first,hf]
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have hn' : f x ≠ 0 := fun he ↦ hx (f.injective (he.trans (map_zero f).symm))
  have hu := hf (.derive l) x
  simp only [outer,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_add,map_smul,eh] at hu
  exact complexLift.injective ((smul_left_injective _ hn') (add_left_cancel hu))

theorem line_at_add (l : Line.{u} r n) (χ : torus r →* ℂˣ) (t u : ℝ) :
    lineAt l χ (t+u) = lineAt l χ t * lineAt l χ u := by
  have h : second (l.path (t+u)) (l.field (t+u)) =
      second (l.path t) (l.field t) * second (l.path u) (l.field u) :=
    Subtype.ext (congrArg Prod.snd (l.add t u))
  rw [lineAt,h,map_mul,Units.val_mul]
  rfl

theorem at_time (l : Line.{u} r n) (hχ : Continuous χ) (t : ℝ) :
    HasDerivAt (lineAt l χ) (lineAt l χ t * deriv (lineAt l χ) 0) t := by
  have hd := (derivative l χ hχ 0).hasDerivAt
  have he := (hd.const_mul (lineAt l χ t)).scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  simp only [id_eq,sub_self,mul_one,one_smul,Function.comp_def,← line_at_add,
    show ∀ u : ℝ, t + (u - t) = u from fun u ↦ by abel] at he
  exact he

theorem line_eq (l : Line.{u} r n) (hχ : Continuous χ) (hη : Continuous η)
    (h : deriv (lineAt l χ) 0 = deriv (lineAt l η) 0) (t : ℝ) : lineAt l χ t = lineAt l η t := by
  let f (u : ℝ) := lineAt l χ u / lineAt l η u
  have hn (u : ℝ) : lineAt l η u ≠ 0 := (η _).ne_zero
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    have he := (at_time l hχ u).div (at_time l hη u) (hn u)
    rw [h,show lineAt l χ u * deriv (lineAt l η) 0 * lineAt l η u -
      lineAt l χ u * (lineAt l η u * deriv (lineAt l η) 0) = 0 by ring,zero_div] at he
    exact he
  have he := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) t 0
  exact (div_eq_one_iff_eq (hn t)).mp (he.trans (by simp [f,line_start]))

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end
