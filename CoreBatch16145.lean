import CoreBatch16140


-- JrAutoTwistMaps
section


/-! # Twisting the source and target of a cuspidal intertwiner -/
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
abbrev twistSpace (X : IntegralSpace K n) (D : ClassChar K) : IntegralSpace K n :=
  ClassicalSpace.ordinary (X.read.twist D)

def twistMaps (X : IntegralSpace K n) (D : ClassChar K) :
    (X.V →ₗ[Coefficient.{u}] Form K n) ≃ₗ[Coefficient.{u}]
      ((twistSpace X D).V →ₗ[Coefficient.{u}] Form K n) :=
  LinearEquiv.arrowCongr (Unitarize.equiv X.read D) (Change.character D).pullback

variable {X : IntegralSpace K n} (D : ClassChar K) (T : X.V →ₗ[Coefficient.{u}] Form K n)

theorem eval_twist (x : X.V) :
    twistMaps X D T (Unitarize.equiv X.read D x) = (Change.character D).pullback (T x) := by
  unfold twistMaps
  exact congrArg (fun y : X.V ↦ (Change.character D).pullback (T y))
    ((Unitarize.equiv X.read D).symm_apply_apply x)

theorem finite_twist (g : FiniteGL K n) (x : X.V) :
    (twistSpace X D).minimal.space.action g (Unitarize.equiv X.read D x) =
      ((Change.character (n:=n) D).factor (1,g)).val •
        Unitarize.equiv X.read D (X.minimal.space.action g x) := by
  apply Subtype.ext
  exact (Change.character D).translate_pull x.val g

theorem tangent_twist (r : Arc K n) (x : X.V) :
    (twistSpace X D).minimal.direction r (Unitarize.equiv X.read D x) =
      Unitarize.equiv X.read D (X.minimal.direction r x) := by
  apply Subtype.ext
  exact uniqueDerivative ((twistSpace X D).minimal.derive r _).choose_spec
    ((Change.character D).derivative_pull r r (fun _ ↦ rfl)
      (X.minimal.derive r x).choose_spec)

theorem cusp_twist (h : CuspMap X T) : CuspMap (twistSpace X D) (twistMaps X D T) where
  left x := (h.left _).pull _ (elementary_character D).rational
  regular x := (h.regular _).pull (analytic_twist D)
  cusp x := by
    apply (StandardRadical.iff_cusp _ _).mp
    exact ((StandardRadical.iff_cusp _ _).mpr (h.cusp _)).move _ (elementary_character D).radical
  finite g y := by
    obtain ⟨x,rfl⟩ := (Unitarize.equiv X.read D).surjective y
    rw [finite_twist,map_smul,eval_twist,eval_twist,h.finite,Change.translate_pull]
    rfl
  compact k y := by
    obtain ⟨x,rfl⟩ := (Unitarize.equiv X.read D).surjective y
    change twistMaps X D T
      ((X.read.twist D).discrete.toMinimal.rotate k (Unitarize.equiv X.read D x)) = _
    rw [Unitarize.rotate,map_smul,eval_twist,eval_twist]
    rw [Change.shift_pull]
    exact congrArg (fun y : Form K n ↦ ((Change.character (n:=n) D).factor (k.val,1)).val •
      (Change.character D).pullback y) (h.compact k x)
  derived r y := by
    obtain ⟨x,rfl⟩ := (Unitarize.equiv X.read D).surjective y
    rw [tangent_twist,eval_twist,eval_twist]
    exact (Change.character D).derivative_pull r r (fun _ ↦ rfl) (h.derived r x)

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.cusp_twist

end


-- JrAutoImage
section


/-! # Nonzero cusp maps identify their irreducible images -/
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
variable {X : IntegralSpace K n} {T : X.V →ₗ[Coefficient.{u}] Form K n}

theorem image_invariant (t : CuspMap X T) : Invariant (LinearMap.range T) where
  finite := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,t.finite g x⟩
  compact := by
    rintro g hg _ ⟨x,rfl⟩
    exact ⟨_,t.compact ⟨g,hg⟩ x⟩
  tangent := by
    rintro r _ ⟨x,rfl⟩
    exact ⟨_,⟨_,rfl⟩,t.derived r x⟩

theorem preimage_dichotomy (t : CuspMap X T) {W : Piece K n} (hw : Invariant W) :
    W.comap T = ⊥ ∨ W.comap T = ⊤ := by
  apply X.minimal.joint
  · intro g x hx
    change T _ ∈ W
    rw [t.finite]
    exact hw.finite _ _ hx
  · intro k x hx
    change T _ ∈ W
    rw [t.compact]
    exact hw.compact _ k.prop _ hx
  rintro _ ⟨r,rfl⟩ x hx
  obtain ⟨u,hu,hd⟩ := hw.tangent r _ hx
  change T (X.minimal.direction r x) ∈ W
  rwa [uniqueDerivative (t.derived r x) hd]

theorem injective_map (t : CuspMap X T) (ht : T ≠ 0) : Function.Injective T := by
  have hb : Invariant (⊥ : Piece K n) := by
    constructor
    · rintro g _ (hx : _ = _)
      rw [hx,map_zero]; exact Submodule.zero_mem _
    · rintro g _ _ (hx : _ = _)
      rw [hx]; exact Submodule.zero_mem _
    intro r x hx
    rw [show x = 0 from hx]
    exact ⟨0,Submodule.zero_mem _,fun _ _ ↦ hasDerivAt_const _ _⟩
  rw [← LinearMap.ker_eq_bot]
  exact (preimage_dichotomy t hb).resolve_right (fun e ↦ ht (LinearMap.ker_eq_top.mp e))

def imageCusp (t : CuspMap X T) (ht : T ≠ 0) : IntegralSpace K n where
  V := LinearMap.range T
  positive := X.positive
  minimal := {
    toInvariant := image_invariant t
    nonzero := fun h ↦ ht (LinearMap.range_eq_bot.mp h)
    simple W hW hw := by
      have h : (W.comap T).map T = W := by
        rw [Submodule.map_comap_eq,inf_eq_right.mpr hW]
      rcases preimage_dichotomy t hw with e | e
      · left; rw [e,Submodule.map_bot] at h; exact h.symm
      right; rw [e,Submodule.map_top] at h; exact h.symm }
  left := by rintro _ ⟨x,rfl⟩; exact t.left x
  regular := by rintro _ ⟨x,rfl⟩; exact t.regular x
  vanishing := by rintro _ ⟨x,rfl⟩; exact t.cusp x

def imageIso (t : CuspMap X T) (ht : T ≠ 0) :
    X.V ≃ₗ[Coefficient.{u}] (imageCusp t ht).V :=
  LinearEquiv.ofInjective T (injective_map t ht)

theorem image_commutes (t : CuspMap X T) (ht : T ≠ 0) :
    Commutes X (imageCusp t ht) (imageIso t ht) where
  finite g x := Subtype.ext (t.finite g x)
  compact k x := Subtype.ext (t.compact k x)
  derived r x := Subtype.ext (uniqueDerivative (t.derived r x)
    ((imageCusp t ht).minimal.derive r (imageIso t ht x)).choose_spec)

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.injective_map
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.image_commutes

end


-- JrAutoFullLie
section


/-! # Central differentiation and the derived action -/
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
/-- The central line of every real tangent direction may be tested by
a continuous one-parameter subgroup, independently of the derived
direction. -/
structure ScalarLine (K : Type u) [Field K] [NumberField K] where
  path : ℝ → (realRing K)ˣ
  cont : Continuous path
  start : path 0 = 1
  add : ∀ s t, path (s+t) = path s * path t

def scalarValue (ω : Idelic K →* ℂˣ) (a : ScalarLine K) (t : ℝ) : ℂ :=
  (ω (1,coordinates (a.path t))).val

variable {X Y : IntegralSpace K n} {ω : Idelic K →* ℂˣ}

theorem scalar_start (ω : Idelic K →* ℂˣ) (a : ScalarLine K) : scalarValue ω a 0 = 1 := by
  unfold scalarValue
  rw [a.start,map_one,show ((1 : Ideles K),(1 : LocalWD.Infinity.components K)) =
    (1 : Idelic K) from rfl,map_one,Units.val_one]

theorem scalar_derivative (h : Central X.V ω) (a : ScalarLine K) :
    Differentiable ℝ (scalarValue ω a) := by
  apply SmoothTest.character _ (scalar_start _ _)
  · intro s t
    unfold scalarValue
    rw [a.add,map_mul,← Units.val_mul,← map_mul ω,Prod.mk_mul_mk,one_mul]
  exact Units.continuous_val.comp (h.continuous.comp
    (continuous_const.prodMk (coordinates_continuous.comp a.cont)))

def firstDerivative (a : ScalarLine K) (r : Arc K n) (x y : Form K n) : Prop :=
  ∀ d g, HasDerivAt
    (fun t ↦ (x ((d * r.path t) * Adelic.scalar n (a.path t)) g).down) (y d g).down 0

def lieAction (X : IntegralSpace K n) (ω : Idelic K →* ℂˣ)
    (a : ScalarLine K) (r : Arc K n) (x : X.V) : X.V :=
  complexLift.{u} (deriv (scalarValue ω a) 0) • x + X.minimal.direction r x

theorem derivative_formula (h : Central X.V ω) (a : ScalarLine K)
    (r : Arc K n) (x : X.V) :
    firstDerivative a r x.val (lieAction X ω a r x).val := by
  intro d g
  have e (t : ℝ) :
      (x.val ((d * r.path t) * Adelic.scalar n (a.path t)) g).down =
      scalarValue ω a t * (x.val (d * r.path t) g).down := by
    have he := h.action (a.path t) 1 x (d * r.path t,g)
    rw [map_one,Prod.mk_mul_mk,mul_one] at he
    exact congrArg ULift.down he
  simp_rw [e]
  have hc := ((scalar_derivative (X:=X) h a 0).hasDerivAt).mul
    ((X.minimal.derive r x).choose_spec d g)
  rw [scalar_start,one_mul,r.start,mul_one] at hc
  exact hc

def lieIntertwines (X Y : IntegralSpace K n) (e : X.V ≃ₗ[Coefficient.{u}] Y.V) : Prop :=
  ∀ (a : ScalarLine K) (r : Arc K n) (x y : X.V),
    firstDerivative a r x.val y.val → firstDerivative a r (e x).val (e y).val

theorem full_lie {e : X.V ≃ₗ[Coefficient.{u}] Y.V} (h : Commutes X Y e)
    (hx : Central X.V ω) (hy : Central Y.V ω) : lieIntertwines X Y e := by
  intro a r x y hd
  have he : y = lieAction X ω a r x := by
    apply Subtype.ext
    funext d g
    exact ULift.ext _ _ ((hd d g).unique (derivative_formula (X:=X) hx a r x d g))
  have hv : e y = lieAction Y ω a r (e x) := by
    rw [he,lieAction,map_add,map_smul,h.derived]
    rfl
  rw [hv]
  exact derivative_formula (X:=Y) hy a r (e x)

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.derivative_formula
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.full_lie

end


-- JrAutoShalika
section


/-! # A fixed unitary central character and the rank-one case -/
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
theorem line_le {X Y : IntegralSpace K 1} {ω : Idelic K →* ℂˣ}
    (h : Central X.V ω) (k : Central Y.V ω) : Y.V ≤ X.V := by
  obtain ⟨x,g,hx⟩ := nonzero_value X.minimal
  have ho : value x.val (1,1) ≠ 0 := by
    obtain ⟨u,hu⟩ := FormTests.scalar_one g.1
    obtain ⟨v,hv⟩ := FormTests.scalar_one g.2
    have ht := h.action u v x (1,1)
    rw [Prod.mk_mul_mk,one_mul,one_mul,← show g.1 = Adelic.scalar 1 u from hu,
      ← show g.2 = Adelic.scalar 1 v from hv] at ht
    intro he
    exact hx (ht.trans (by rw [he,mul_zero]))
  intro y hy
  let b := value y (1,1) / value x.val (1,1)
  let w := b • x
  have e : value w.val (1,1) = value y (1,1) := div_mul_cancel₀ _ ho
  have he : w.val = y := by
    funext a c
    obtain ⟨u,hu⟩ := FormTests.scalar_one a
    obtain ⟨v,hv⟩ := FormTests.scalar_one c
    have h' := h.action u v w (1,1)
    rw [e,← k.action u v ⟨y,hy⟩ (1,1),Prod.mk_mul_mk,one_mul,one_mul] at h'
    rw [hu,hv]
    exact h'
  exact he ▸ w.prop

/-- A fixed unitary central character, an admissible cusp space,
and the ordinary size and smoothness conditions. -/
structure UnitaryCusp (X : IntegralSpace K n) (ω : Idelic K →* ℂˣ) : Prop where
  character : Central X.V ω
  smooth : X.read.Smooth
  bounded : X.read.UniformBounds
  admissible : Admissibility X.minimal
  infinitesimal : X.read.Infinitesimal

/-- Shalika's multiplicity one theorem for two irreducible unitary
cuspidal subrepresentations, in the admissible module realization. -/
def Shalika.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ}, 1 < r →
    ∀ (X Y : IntegralSpace F r) (ω : Idelic F →* ℂˣ), (∀ z, ‖(ω z).val‖ = 1) →
    UnitaryCusp X ω → UnitaryCusp Y ω → ∀ (e : X.V ≃ₗ[Coefficient.{a}] Y.V),
    (∀ g x, e (X.minimal.space.action g x) = Y.minimal.space.action g (e x)) →
    (∀ k x, e (X.minimal.rotate k x) = Y.minimal.rotate k (e x)) →
    lieIntertwines X Y e → X.V = Y.V

variable {Z : UnitaryParameters.{u}} {X Y : IntegralSpace K n} {ω : Idelic K →* ℂˣ}

theorem unitary_cusp (U : Z.Laws) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1) :
    UnitaryCusp X ω :=
  ⟨h,X.read.smooth_of_central h,X.read.bounded_of_unitary h hu,
   integralAdmissible U X,X.read.infinitesimal⟩

theorem Shalika.equal (S : Shalika.{u}) (U : Z.Laws) (h : Central X.V ω)
    (k : Central Y.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    {e : X.V ≃ₗ[Coefficient.{u}] Y.V} (he : Commutes X Y e) : X.V = Y.V := by
  by_cases hn : 1 < n
  · exact S hn X Y ω hu (unitary_cusp (X:=X) U h hu) (unitary_cusp (X:=Y) U k hu) e
      he.finite he.compact (full_lie he h k)
  have eo : n = 1 := le_antisymm (le_of_not_gt hn) X.positive
  subst n
  exact le_antisymm (line_le (X:=Y) (Y:=X) k h) (line_le (X:=X) (Y:=Y) h k)

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.line_le
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Shalika.equal

end
