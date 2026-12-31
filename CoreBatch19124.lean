import CoreBatch19115
import CoreBatch19116
import CoreBatch10055
import CoreBatch10139
import CoreBatch10045
import CoreBatch18132


-- RedIRReciprocity
section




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

open Rankin


namespace Mirror

theorem reflected_hecke (X : IntegralSpace K n) (v : Place K) (a : Ix.{u} n → ℂ)
    (h : (functions X.read).hecke v a) :
    (functions (reflected X).read).hecke v (reflectedRoots X v a) :=
  twist_hecke (bar X.read.dual) (Modulus.power K (twistRate X)) v (units_power v (twistRate X)) _
    (conjugate_hecke X.read.dual v _ (dual_hecke X.read v a h))

theorem duality (h : RankinContinuation.{u}) (X : IntegralSpace K n)
    (hX : Admissibility X.minimal) (hY : Admissibility (reflected X).minimal)
    (S : Set (Place K)) (hS : S.Finite)
    (a : (Sᶜ : Set (Place K)) → Ix.{u} n → ℂ)
    (ha : ∀ v, (functions X.read).hecke v.val (a v)) :
    Rankin.Euler.Unitary (Rankin.Euler.centered a (Rankin.Euler.lengths S) (Incomplete.rate X)) :=
  h.reciprocal X (reflected X) hX hY (reflected_growth X) S hS a
    (fun v => reflectedRoots X v.val (a v)) ha (fun v => reflected_hecke X v.val (a v) (ha v))
    (reflects X S a (fun v => root_ne X.read v.val (a v) (ha v)))

end Mirror

theorem RankinContinuation.of_laws (h : RankinContinuation.{u})
    {Z : UnitaryParameters.{u}} (U : Z.Laws) : RankinSelberg.{u} :=
  h.rankin fun X hX => Mirror.duality h X hX (integralAdmissible U _)



end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRLevel
section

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

open Rankin


namespace Mirror
def dualLevel (J : FiniteLevel K n) : FiniteLevel K n where
  group v := (J.group v).comap Hermitian.dual.toMonoidHom
  opened v := by
    letI := (placeTopology v).top
    exact (J.opened v).preimage Hermitian.dual_continuous
  compact v := by
    letI := (placeTopology v).top
    have he : ((J.group v).comap Hermitian.dual.toMonoidHom : Set (LocalGL n v)) =
        Hermitian.dual '' (J.group v : Set (LocalGL n v)) := by
      ext g
      constructor
      · exact fun hg => ⟨_,hg,Hermitian.flip_twice g⟩
      rintro ⟨a,ha,rfl⟩
      change Hermitian.dual (Hermitian.dual a) ∈ J.group v
      exact (show Hermitian.dual (Hermitian.dual a) = a from Hermitian.flip_twice a).symm ▸ ha
    rw [he]
    exact (J.compact v).image Hermitian.dual_continuous
  outside := by
    filter_upwards [J.outside] with v hv
    rw [hv]
    ext g
    exact Hermitian.dual_range (panel v).O.subtype g

lemma dual_mem {J : FiniteLevel K n} {g : FiniteGL K n}
    (hg : g ∈ (dualLevel J).product) : Hermitian.dual g ∈ J.product := by
  apply Subgroup.mem_iInf.mpr
  intro v
  exact Subgroup.mem_iInf.mp hg v

def turn (k : Adelic.unitary K n) : Adelic.unitary K n := ⟨Hermitian.dual k.val,unitary_dual _ k.prop⟩

lemma turn_onto : Function.Surjective (turn (K:=K) (n:=n)) :=
  fun k => ⟨turn k,Subtype.ext (Hermitian.flip_twice k.val)⟩

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRSemi
section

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

open Rankin


namespace Mirror
instance pair : RingHomInvPair σ.{u} σ.{u} :=
  ⟨RingHom.ext σ_twice,RingHom.ext σ_twice⟩

variable {C V W : Type u} [Group C] [AddCommGroup V] [Module Coefficient.{u} V]
    [AddCommGroup W] [Module Coefficient.{u} W]
    {r : C →* Module.End Coefficient.{u} V} {s : C →* Module.End Coefficient.{u} W}
    {D U : Submodule Coefficient.{u} V} {T : Submodule Coefficient.{u} W}
    {e : V ≃ₛₗ[σ.{u}] W} {χ : C → Coefficient.{u}ˣ} {τ : C → C}

theorem semi_simple (hτ : Function.Surjective τ)
    (ht : ∀ a x, s a (e x) = (χ a).val • e (r (τ a) x))
    (h : SimplePart r D) : SimplePart s (D.map e.toLinearMap) := by
  constructor
  · obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
    intro he
    have hz : e x ∈ (⊥ : Submodule Coefficient.{u} W) := he ▸
      (show e x ∈ D.map e.toLinearMap from ⟨x,hx,rfl⟩)
    exact hne (e.injective ((Submodule.mem_bot _).mp hz |>.trans (map_zero e).symm))
  constructor
  · rintro a _ ⟨x,hx,rfl⟩
    change s a (e x) ∈ _
    rw [ht]
    exact (D.map e.toLinearMap).smul_mem _ ⟨_,h.2.1 _ x hx,rfl⟩
  intro E hE hS
  have he : E.comap e.toLinearMap ≤ D := by
    intro x hx
    obtain ⟨v,hv,hve⟩ := hE (show e x ∈ E from hx)
    exact (e.injective hve) ▸ hv
  have hp : Preserved r (E.comap e.toLinearMap) := by
    intro b x hx
    obtain ⟨a,rfl⟩ := hτ b
    change e (r (τ a) x) ∈ E
    apply (E.smul_mem_iff (χ a).ne_zero).mp
    rw [← ht]
    exact hS a _ hx
  have hb := Submodule.map_comap_eq_of_surjective (f:=e.toLinearMap) e.surjective E
  rcases h.2.2 _ he hp with hz|hd
  · rw [hz,Submodule.map_bot] at hb
    exact Or.inl hb.symm
  rw [hd] at hb
  exact Or.inr hb.symm

variable {V' W' : Type u} [AddCommGroup V'] [Module Coefficient.{u} V']
    [AddCommGroup W'] [Module Coefficient.{u} W']

def arrow (a : V ≃ₛₗ[σ.{u}] W) (b : V' ≃ₛₗ[σ.{u}] W') :
    (V →ₗ[Coefficient.{u}] V') →ₛₗ[σ.{u}] (W →ₗ[Coefficient.{u}] W') where
  toFun f := {
    toFun x := b (f (a.symm x))
    map_add' := by intros; simp only [map_add]
    map_smul' := by intros; simp only [map_smulₛₗ,map_smul,σ_twice,RingHom.id_apply]
  }
  map_add' f g := by
    ext x
    exact map_add b (f _) (g _)
  map_smul' c f := by
    ext x
    exact map_smulₛₗ b c _

lemma arrow_apply (a : V ≃ₛₗ[σ.{u}] W) (b : V' ≃ₛₗ[σ.{u}] W') (f : V →ₗ[Coefficient.{u}] V')
    (x : V) : arrow a b f (a x) = b (f x) := by
  change b (f (a.symm (a x))) = _
  rw [a.symm_apply_apply]

lemma arrow_left (a : V ≃ₛₗ[σ.{u}] W) (b : V' ≃ₛₗ[σ.{u}] W') (f : V →ₗ[Coefficient.{u}] V') :
    arrow a.symm b.symm (arrow a b f) = f := by
  ext x
  change b.symm (arrow a b f (a x)) = f x
  rw [arrow_apply,b.symm_apply_apply]

lemma finite_map {M N : Type u} [AddCommGroup M] [Module Coefficient.{u} M]
    [AddCommGroup N] [Module Coefficient.{u} N]
    (A : Submodule Coefficient.{u} M) (h : Module.Finite Coefficient.{u} A)
    (f : M →ₛₗ[σ.{u}] N) : Module.Finite Coefficient.{u} (A.map f) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp h).map f)

theorem semi_finite (hτ : Function.Surjective τ)
    (ht : ∀ a x, s a (e x) = (χ a).val • e (r (τ a) x))
    (hf : ∀ x ∈ U, e x ∈ T) (h : SimplePart r D)
    (hw : finiteMultiplicity (semi_simple hτ ht h).2.1 T) :
    finiteMultiplicity h.2.1 U := by
  let d := e.submoduleMap D
  let v := homs h.2.1 U
  let w := homs (semi_simple hτ ht h).2.1 T
  have hm : ∀ b : v, arrow d e b.val ∈ w := by
    intro b
    constructor
    · intro a z
      obtain ⟨x,rfl⟩ := d.surjective z
      let y : D := ⟨r (τ a) x.val,h.2.1 _ _ x.prop⟩
      have hh : (⟨s a (d x).val,(semi_simple hτ ht h).2.1 a _ (d x).prop⟩ :
          D.map e.toLinearMap) = (χ a).val • d y := by
        apply Subtype.ext
        exact ht a x.val
      rw [hh,map_smul,arrow_apply,arrow_apply,ht]
      exact congrArg (fun u ↦ (χ a).val • e u) (b.prop.1 (τ a) x)
    intro z
    exact hf _ (b.prop.2 (d.symm z))
  haveI := finite_map w hw (arrow d.symm e.symm)
  apply Submodule.finiteDimensional_of_le (S₂:=w.map (arrow d.symm e.symm))
  intro b hb
  exact ⟨_,hm ⟨b,hb⟩,arrow_left d e b⟩

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRTransport
section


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

open Rankin


namespace Mirror

def equivalence (X : ClassicalSpace K n) : X.V ≃ₛₗ[σ.{u}] (bar X).V :=
  LinearEquiv.ofBijective (onBar X) ⟨onBar_injective X,by
    intro y
    obtain ⟨x,hx,he⟩ := y.prop
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩

def flip (X : ClassicalSpace K n) : X.V ≃ₛₗ[σ.{u}] (bar X.dual).V :=
  (onDual X).trans (equivalence X.dual)

lemma flip_value (X : ClassicalSpace K n) (x : X.V) (p : Point K n) :
    value (flip X x).val p =
      σ (value x.val (Hermitian.dual p.1,Hermitian.dual p.2)) := by
  exact congrArg σ (one_mul (value x.val (Hermitian.dual p.1,Hermitian.dual p.2)))

lemma flip_translate (X : ClassicalSpace K n) (g : FiniteGL K n) (x : X.V) :
    (functions (bar X.dual)).action (Hermitian.dual g) (flip X x) =
      flip X ((functions X).action g x) := by
  apply Subtype.ext
  funext a b
  change value (flip X x).val (a,b * Hermitian.dual g) =
    value (flip X ((functions X).action g x)).val (a,b)
  rw [flip_value,flip_value]
  simp only [map_mul,show Hermitian.dual (Hermitian.dual g) = g from Hermitian.flip_twice g]
  rfl

def push (X : ClassicalSpace K n) (χ : ClassChar K) :
    X.V ≃ₛₗ[σ.{u}] ((bar X.dual).twist χ).V :=
  (flip X).trans (Unitarize.equiv (bar X.dual) χ)

lemma push_translate (X : ClassicalSpace K n) (χ : ClassChar K) (g : FiniteGL K n)
    (h : (Change.character (n:=n) χ).factor (1,Hermitian.dual g) = 1) (x : X.V) :
    (functions ((bar X.dual).twist χ)).action (Hermitian.dual g) (push X χ x) =
      push X χ ((functions X).action g x) := by
  apply Subtype.ext
  change translate (Hermitian.dual g) ((Change.character χ).pullback (flip X x).val) =
    (Change.character χ).pullback (flip X ((functions X).action g x)).val
  rw [Change.translate_pull,h,Units.val_one,one_smul,← flip_translate]
  rfl

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRAdmissible
section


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

open Rankin


namespace Mirror

lemma flip_rotate (X : ClassicalSpace K n) (k : Adelic.unitary K n) (x : X.V) :
    (bar X.dual).discrete.toMinimal.rotate (turn k) (flip X x) =
      flip X (X.discrete.toMinimal.rotate k x) := by
  apply Subtype.ext
  funext a b
  change value (flip X x).val (a * Hermitian.dual k.val,b) =
    value (flip X (X.discrete.toMinimal.rotate k x)).val (a,b)
  rw [flip_value,flip_value]
  simp only [map_mul,show Hermitian.dual (Hermitian.dual k.val) = k.val from Hermitian.flip_twice k.val]
  rfl

def phase (χ : ClassChar K) (k : Adelic.unitary K n) : Coefficient.{u}ˣ :=
  (Change.character (n:=n) χ).factor ((turn k).val,1)

def phaseInv (χ : ClassChar K) (k : Adelic.unitary K n) : Coefficient.{u}ˣ :=
  (Units.map σ.toMonoidHom (phase χ k))⁻¹

lemma push_rotate (X : ClassicalSpace K n) (χ : ClassChar K) (k : Adelic.unitary K n) (x : X.V) :
    ((bar X.dual).twist χ).discrete.toMinimal.rotate (turn k) (push X χ x) =
      (phase χ k).val • push X χ (X.discrete.toMinimal.rotate k x) := by
  unfold push
  rw [LinearEquiv.trans_apply,Unitarize.rotate,flip_rotate]
  rfl

lemma pull_rotate (X : ClassicalSpace K n) (χ : ClassChar K) (k : Adelic.unitary K n)
    (y : ((bar X.dual).twist χ).V) :
    X.discrete.toMinimal.rotate k ((push X χ).symm y) =
      (phaseInv χ k).val • (push X χ).symm
        (((bar X.dual).twist χ).discrete.toMinimal.rotate (turn k) y) := by
  obtain ⟨x,rfl⟩ := (push X χ).surjective y
  rw [push_rotate,LinearEquiv.symm_apply_apply,map_smulₛₗ,
    LinearEquiv.symm_apply_apply,smul_smul]
  change _ = ((Units.map σ.toMonoidHom (phase χ k))⁻¹.val *
    (Units.map σ.toMonoidHom (phase χ k)).val) • _
  rw [Units.inv_mul,one_smul]

lemma pull_fixed (X : ClassicalSpace K n) (χ : ClassChar K) (J : FiniteLevel K n) :
    ∃ L : FiniteLevel K n,
      ∀ y ∈ FixSpace ((functions ((bar X.dual).twist χ)).action.comp J.product.subtype),
        (push X χ).symm y ∈ FixSpace ((functions X).action.comp L.product.subtype) := by
  obtain ⟨M,hM⟩ := refine_level J χ
  refine ⟨dualLevel M,fun y hy g => ?_⟩
  obtain ⟨x,rfl⟩ := (push X χ).surjective y
  obtain ⟨hm,he⟩ := hM _ (dual_mem g.prop)
  have h := hy ⟨_,hm⟩
  change (functions ((bar X.dual).twist χ)).action (Hermitian.dual g.val)
    (push X χ x) = push X χ x at h
  rw [push_translate _ _ _ he] at h
  rw [LinearEquiv.symm_apply_apply]
  exact (push X χ).injective h

theorem admissible (X : ClassicalSpace K n) (χ : ClassChar K)
    (h : Admissibility X.discrete.toMinimal) :
    Admissibility ((bar X.dual).twist χ).discrete.toMinimal := by
  let Y : ClassicalSpace K n := (bar X.dual).twist χ
  refine ⟨Y.smooth,Y.compact_finite,?_⟩
  intro D hd hD J
  obtain ⟨M,hM⟩ := pull_fixed X χ J
  apply semi_finite turn_onto (pull_rotate X χ) hM hd
  exact h.types _ (semi_simple turn_onto (pull_rotate X χ) hd) (finite_map D hD (push X χ).symm.toLinearMap) M

end Mirror

theorem RankinContinuation.spherical (h : RankinContinuation.{u}) : SphericalDuality.{u} :=
  fun X hX => Mirror.duality h X hX (Mirror.admissible X.read _ hX)

theorem RankinContinuation.full (h : RankinContinuation.{u}) : RankinSelberg.{u} :=
  h.rankin h.spherical



end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIHCSymbol
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open BUFM.PositiveBG.SmoothTest
variable {D : Dir.{u} n → Module.End Coefficient.{u} V}

variable [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V]


open HarishChandra BUFM.Jacquet
variable {F : Submodule Coefficient.{u} V}

lemma universal_entry (r : Bool) (D : Dir.{u} n → Module.End Coefficient.{u} V)
    (a b : Ix.{u} n) :
    universal r D a b = ∑ s : Bool, (ULift.up (phase r s) : Coefficient.{u}) •
      infinitesimal D (tangent r (a,b,s))ᴴ := by
  rw [universal,Matrix.sum_apply,Fintype.sum_prod_type]
  simp only [tensor,LinearMap.comp_apply,blockEntry,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · apply Finset.sum_congr rfl
      intro s _
      simp [tangent,stdBasisMatrix]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro s _
      have h : (ULift.up (tangent r (a,j,s) a b) : Coefficient.{u}) = 0 :=
        ULift.ext _ _ (by simp [tangent,stdBasisMatrix,hj])
      rw [h,zero_smul]
    simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro s _
    have h : (ULift.up (tangent r (j,l,s) a b) : Coefficient.{u}) = 0 :=
      ULift.ext _ _ (by simp [tangent,stdBasisMatrix,hj])
    rw [h,zero_smul]
  simp

lemma universal_entry_stage (r : Bool) (D : Dir.{u} n → Module.End Coefficient.{u} V)
    (a b : Ix.{u} n) (k : ℕ) (x : V) (hx : x ∈ stage D F k) :
    universal r D a b x ∈ stage D F (k+1) := by
  rw [universal_entry,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro s _
  exact Submodule.smul_mem _ _ (stage_inf _ _ _ hx)

lemma Generators.universal_off (hg : Generators i D) (h : SmoothBounded B i)
    (hf : FiniteDimensional Coefficient.{u} F) (hk : Preserved B.compact F)
    (a b : Ix.{u} n) (hne : a ≠ b) (k : ℕ) (x : V) (hx : x ∈ stage D F k) :
    universal r D a b x ∈ drop D (upperOps D) F (k+1) := by
  rw [universal_entry,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro s _
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  let d : Dir.{u} n := (a,b,s)
  have hr := hg.drop_nondiagonal h hf hk (reverseDir n d) (Or.inl hne.symm) k x hx
  rcases adjoint_tangent r d with e|e
  · rw [e,hg.axis_exact h.injective]
    exact hr
  rw [e,map_neg,LinearMap.neg_apply,hg.axis_exact h.injective]
  exact Submodule.neg_mem _ hr

lemma Generators.universal_diag (hg : Generators i D) (h : SmoothBounded B i)
    (hf : FiniteDimensional Coefficient.{u} F) (hk : Preserved B.compact F)
    (a : Ix.{u} n) (k : ℕ) (x : V) (hx : x ∈ stage D F k) :
    universal r D a a x - radial D a x ∈ drop D (upperOps D) F (k+1) := by
  rw [universal_entry,Fintype.sum_bool,real_fixed,imag_skew,map_neg,
    hg.axis_exact h.injective,hg.axis_exact h.injective,
    show (ULift.up (phase r false) : Coefficient.{u}) = 1 from rfl,one_smul,
    LinearMap.add_apply,radial,add_sub_cancel_right,LinearMap.smul_apply,LinearMap.neg_apply]
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _
    (hg.drop_nondiagonal h hf hk (a,a,true) (Or.inr rfl) _ _ hx))

lemma Generators.principal (hg : Generators i D) (h : SmoothBounded B i)
    (hf : FiniteDimensional Coefficient.{u} F) (hk : Preserved B.compact F) :
    Principal D (upperOps D) (radial D) F (universal r D) :=
  ⟨universal_entry_stage r D, hg.universal_diag h hf hk,
    hg.universal_off h hf hk,hg.higher_scalar h⟩


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIHCFinite
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open BUFM.PositiveBG.SmoothTest
variable {D : Dir.{u} n → Module.End Coefficient.{u} V}

variable [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V]


open HarishChandra BUFM.Jacquet BUFM.PositiveBG.CuspidalTensor
variable {F : Submodule Coefficient.{u} V}

lemma Generators.exhaust (hg : Generators i D) (h : SmoothBounded B i)
    (hk : Preserved B.compact F) (hne : F ≠ ⊥) :
    (⨆ k, stage D F k) = ⊤ := by
  let P := ⨆ k, stage D F k
  have mem (v : V) : v ∈ P ↔ ∃ k, v ∈ stage D F k :=
    Submodule.mem_iSup_of_directed (stage D F) (stage.mono D F).directed_le
  have ha : Preserved B.compact P := by
    intro g x hx
    obtain ⟨k,hk'⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨k,hg.stage_preserved h hk k g _ hk'⟩
  have hb : ∀ p hp, ∀ x ∈ P, B.infinitesimal p hp x ∈ P := by
    intro p hp x hx
    obtain ⟨k,hk'⟩ := (mem x).mp hx
    obtain ⟨X,e⟩ := hg.realize h hp
    rw [e]
    exact (mem _).mpr ⟨k+1,stage_inf _ _ _ hk'⟩
  exact (B.simple _ ha hb).resolve_left fun he =>
    hne (eq_bot_iff.mpr ((le_iSup (stage D F) 0).trans he.le))

def Generates (D : Dir.{u} n → Module.End Coefficient.{u} V)
    (E : Submodule Coefficient.{u} V) : Prop :=
  ∀ L : Submodule Coefficient.{u} V, E ≤ L →
    (∀ d, ∀ x ∈ L, upperOps D d x ∈ L) → L = ⊤

def FirstOrder (D : Dir.{u} n → Module.End Coefficient.{u} V)
    (E : Submodule Coefficient.{u} V) : Prop :=
  ∀ X : CMats.{u} n, ∃ A : Module.End Coefficient.{u} E,
    ∃ U : Positive.{u} n → Module.End Coefficient.{u} E, ∀ x : E,
      infinitesimal D X x.val = (A x).val + ∑ d, upperOps D d (U d x).val

theorem Generators.finite_core (hg : Generators i D) (h : SmoothBounded B i)
    (x : V) (hx : x ≠ 0) :
    ∃ E : Submodule Coefficient.{u} V, FiniteDimensional Coefficient.{u} E ∧
      Preserved B.compact E ∧ x ∈ E ∧ FirstOrder D E ∧ Generates D E := by
  let F := translates B.compact (Submodule.span Coefficient.{u} {x})
  have hf : FiniteDimensional Coefficient.{u} F := B.translate_finite x
  have hk : Preserved B.compact F := translates_preserved _ _
  have hxF : x ∈ F := le_translates _ _ (Submodule.subset_span (mem_singleton _))
  have hn : F ≠ ⊥ := fun e => hx ((Submodule.mem_bot _).mp (e.le hxF))
  letI : CharZero Coefficient.{u} := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.charZero
  let m := Fintype.card (Ix.{u} n) * Fintype.card (Ix.{u} n)
  let E := stage D F m
  have ht := hg.triangular h hf hk
  have hp := hg.principal h hf hk
  have hb {k : ℕ} (hk : m < k) : stage D F k ≤ drop D (upperOps D) F k :=
    ht.bound (hp.powerSum ht) hk
  refine ⟨E,stage.finite D hf _,hg.stage_preserved h hk _,stage.base _ _ _ hxF,?_,?_⟩
  · intro X
    exact step_linear (T:=infinitesimal D X) fun y hy =>
      hb (Nat.lt_succ_self m) (stage_inf _ _ _ hy)
  intro L hL hu
  apply top_unique
  rw [← hg.exhaust h hk hn]
  apply iSup_le
  intro k
  induction k with
  | zero => exact (stage.base _ _ _).trans hL
  | succ k ih =>
    rcases le_or_gt (k+1) m with e|e
    · exact (stage.mono D F e).trans hL
    exact (hb e).trans (step.le ih (fun d y hy => hu d y (ih hy)))


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIGChart
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

abbrev Ambient.{a} (n : ℕ) := Vel.{a} n × Vel.{a} n

def view (g : group.{u} r n) : Ambient.{u} n := (read g,read g⁻¹)

lemma view_closed (r : Bool) (n : ℕ) : IsClosedEmbedding (view.{u} (r:=r) (n:=n)) := by
  let D := {p : CMats.{u} n × CMats.{u} n | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}
  have hc : IsClosed D :=
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)
  let H : GLc.{u} n ≃ₜ D :=
    { toFun := fun g => ⟨(g.val,g.inv),g.val_inv,g.inv_val⟩
      invFun := fun p => ⟨p.val.1,p.val.2,p.prop.1,p.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Units.continuous_val.prodMk Units.continuous_coe_inv).subtype_mk _
      continuous_invFun := Units.continuous_iff.mpr
        ⟨continuous_subtype_val.fst,continuous_subtype_val.snd⟩ }
  exact hc.isClosedEmbedding_subtypeVal.comp
    (H.isClosedEmbedding.comp (closed_group r n).isClosedEmbedding_subtypeVal)

def chart (r : Bool) (n : ℕ) : Chart (group.{u} r n) (Ambient.{u} n) where
  view := view
  closed := view_closed r n
  product p := (velProd n p.1.1 p.2.1,velProd n p.2.2 p.1.2)
  inverse p := (p.2,p.1)
  mul g h := by
    unfold view
    rw [_root_.mul_inv_rev]
    rfl
  inv g := by simp only [view,inv_inv]
  smooth_mul :=
    (((velProd n).contDiff.comp contDiff_fst.fst).clm_apply contDiff_snd.fst).prodMk
      (((velProd n).contDiff.comp contDiff_snd.snd).clm_apply contDiff_fst.snd)
  smooth_inv := contDiff_snd.prodMk contDiff_fst

abbrev TestSpace (r : Bool) (n : ℕ) := space (chart.{u} r n)

variable {p : ℝ → group.{u} r n} {X : CMats.{u} n}

def transport (h : Flow p X) : Axis (chart.{u} r n) where
  path := p
  start := h.start
  add := h.add
  smooth :=
    (contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => h.smooth j k).prodMk
      (contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => h.smoothInv j k)

lemma read_inverse (h : Flow p X) :
    HasDerivAt (fun t => read (p t)⁻¹) (-X : CMats.{u} n) 0 := by
  simp_rw [h.inv]
  have hd := h.deriv.scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg neg_zero.symm
  simpa only [neg_one_smul,Function.comp_def,id_eq] using hd

lemma field_right (h : Flow p X) (g : group.{u} r n) :
    (transport h).R.field (view g) =
      (show Vel.{u} n from g.val.val * X,show Vel.{u} n from -X * (g⁻¹).val.val) := by
  have hg : HasDerivAt (fun _ : ℝ => read g) (0 : CMats.{u} n) 0 :=
    hasDerivAt_const _ _
  have hg' : HasDerivAt (fun _ : ℝ => read g⁻¹) (0 : CMats.{u} n) 0 :=
    hasDerivAt_const _ _
  have h₁ := deriveMul hg h.deriv
  have h₂ := deriveMul (read_inverse h) hg'
  rw [zero_mul,zero_add] at h₁
  rw [mul_zero,add_zero] at h₂
  have hv := (transport h).R.velocity g
  change HasDerivAt (fun t => view (g*p t)) ((transport h).R.field (view g)) 0 at hv
  simp only [view,_root_.mul_inv_rev] at hv
  exact hv.unique (h₁.prodMk h₂)

lemma field_left (h : Flow p X) (g : group.{u} r n) :
    (transport h).L.field (view g) =
      (show Vel.{u} n from X * g.val.val,show Vel.{u} n from (g⁻¹).val.val * -X) := by
  have hg : HasDerivAt (fun _ : ℝ => read g) (0 : CMats.{u} n) 0 :=
    hasDerivAt_const _ _
  have hg' : HasDerivAt (fun _ : ℝ => read g⁻¹) (0 : CMats.{u} n) 0 :=
    hasDerivAt_const _ _
  have h₁ := deriveMul h.deriv hg
  have h₂ := deriveMul hg' (read_inverse h)
  rw [mul_zero,add_zero] at h₁
  rw [zero_mul,zero_add] at h₂
  have hv := (transport h).L.velocity g
  change HasDerivAt (fun t => view (p t*g)) ((transport h).L.field (view g)) 0 at hv
  simp only [view,_root_.mul_inv_rev] at hv
  exact hv.unique (h₁.prodMk h₂)


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIGData
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

def direction (r : Bool) (d : Dir.{u} n) : Axis (chart.{u} r n) :=
  transport (axis_flow r d)

def shearAxis (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ) (hz : Legal r z) :
    Axis (chart.{u} r n) := transport (shear_flow a b hab z hz)

lemma direction_shear (r : Bool) (d : Dir.{u} n) (h : d.1 ≠ d.2.1) :
    direction r d = shearAxis d.1 d.2.1 h (phase r d.2.2) (legal_phase _ _) := by
  have he : axis r d = shear d.1 d.2.1 h (phase r d.2.2) (legal_phase _ _) := by
    unfold axis;exact dif_neg h
  have ext {A B : Axis (chart.{u} r n)} (e : A.path = B.path) : A = B := by
    cases A; cases B; cases e; rfl
  exact ext he

def depth (a : Ix.{u} n) : ℝ := (a.down.val:ℝ)
def diagonalDir (r : Bool) (a : Ix.{u} n) (b : Bool) :=
  direction r (a,a,b)

def A (r : Bool) (n : ℕ) : Axis (chart.{u} r n) :=
  transport (diagonal_flow (fun a => (depth a:ℂ)) (fun a => Legal.real _ _))

lemma A_val (r : Bool) (n : ℕ) (t : ℝ) :
    ((A.{u} r n).path t).val.val = diagonal (fun j => Complex.exp (t * (depth j:ℂ))) := rfl

lemma shear_weight (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ) (hz : Legal r z) :
    Weight (A r n) (shearAxis a b hab z hz) (depth a - depth b) := by
  intro t s
  apply Subtype.ext
  apply Units.ext
  change ((A.{u} r n).path t).val.val * (shear a b hab z hz s).val.val =
    (shear a b hab z hz (Real.exp ((depth a - depth b)*t)*s)).val.val * ((A.{u} r n).path t).val.val
  rw [A_val]
  ext j k
  rw [Matrix.diagonal_mul,mul_diagonal,shear_entry,shear_entry]
  rw [mul_add,add_mul]
  congr 1
  · by_cases e : j = k
    · subst k
      simp
    simp [Matrix.one_apply,e]
  simp only [stdBasisMatrix,of_apply]
  split
  · next e =>
      obtain ⟨e₁,e₂⟩ := e
      subst a; subst b
      rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_sub]
      have h : Complex.exp (↑t * ↑(depth j)) =
          Complex.exp ((↑(depth j)-↑(depth k))*↑t) * Complex.exp (↑t * ↑(depth k)) := by
        rw [← Complex.exp_add];congr 1;ring
      rw [h];ring
  simp

lemma legal_conj {z : ℂ} (hz : Legal r z) : Legal r (conj z) := fun e => by rw [hz e,hz e]

def opposite (r : Bool) (i : Positive.{u} n) : Axis (chart.{u} r n) :=
  shearAxis i.val.2.1 i.val.1 (ne_of_gt i.property)
    (conj (phase r i.val.2.2)) (legal_conj (legal_phase _ _))

def cone (r : Bool) (n : ℕ) : Tests.Cone (chart.{u} r n) (Positive.{u} n) where
  radial := A _ _
  plus i := direction r i.val
  minus := opposite _
  height i := depth i.val.2.1 - depth i.val.1
  pos i := by
    have hi : i.val.1.down.val + 1 ≤ i.val.2.1.down.val := i.property
    rw [le_sub_iff_add_le,add_comm]
    unfold depth
    exact_mod_cast hi
  contracts i := by
    rw [direction_shear _ _ (ne_of_lt i.property),neg_sub]
    exact shear_weight _ _ _ _ _
  expands _ := shear_weight _ _ _ _ _


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

abbrev Position.{a} (n : ℕ) := Bool × Ix.{a} n × Ix.{a} n

def entry (d : Position.{u} n) : Ambient.{u} n →L[ℝ] ℂ :=
  let q : Vel.{u} n →L[ℝ] ℂ := (ContinuousLinearMap.proj d.2.2 : (Ix.{u} n → ℂ) →L[ℝ] ℂ).comp
    (ContinuousLinearMap.proj d.2.1)
  q.comp (if d.1 then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _)

lemma entries_ext (x y : Ambient.{u} n) (h : ∀ d, entry d x = entry d y) : x = y :=
  Prod.ext (funext fun j => funext fun k => h (false,j,k))
    (funext fun j => funext fun k => h (true,j,k))

lemma radius_ge (x : Ambient.{u} n) : ‖x‖^2 ≤ Tests.Cone.radius entry x := by
  let R := Tests.Cone.radius entry x
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : ∀ j, ‖entry j x‖ ≤ Real.sqrt R := fun j =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i => ‖entry i x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have h : ‖x‖ ≤ Real.sqrt R := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k => hu (false,j,k),
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k => hu (true,j,k)⟩
  exact (Real.le_sqrt (norm_nonneg _) hr).mp h

lemma radius_trace (g : group.{u} r n) :
    (Tests.Cone.radius entry (view g) : ℂ) =
      (g.val.val * g.val.valᴴ).trace + ((g⁻¹).val.val * (g⁻¹).val.valᴴ).trace := by
  simp only [Tests.Cone.radius,Position,Fintype.sum_prod_type,Fintype.sum_bool,
    Complex.ofReal_add,Complex.ofReal_sum,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [add_comm]
  rfl

lemma compact_inv (k : rotations.{u} r n) :
    (k.val⁻¹).val.val = k.val.val.valᴴ := by
  ext j l
  exact (compact_iff k.val.val).mp k.property l j

lemma radius_rotation (k : rotations.{u} r n) (g : group.{u} r n) :
    (Tests.Cone.radius entry (view (g*k.val)):ℂ) = (Tests.Cone.radius entry (view g):ℂ) := by
  rw [radius_trace,radius_trace,_root_.mul_inv_rev]
  change (g.val.val * k.val.val.val * (g.val.val * k.val.val.val)ᴴ).trace +
    ((k.val⁻¹).val.val * (g⁻¹).val.val * ((k.val⁻¹).val.val * (g⁻¹).val.val)ᴴ).trace = _
  have h₁ : k.val.val.val * (k.val⁻¹).val.val = 1 := k.val.val.val_inv
  have h₂ : (k.val⁻¹).val.valᴴ = k.val.val.val := by
    rw [compact_inv,conjTranspose_conjTranspose]
  rw [conjTranspose_mul,conjTranspose_mul,h₂,← compact_inv,
    ← mul_assoc _ (k.val⁻¹).val.val g.val.valᴴ,
    mul_assoc g.val.val _ (k.val⁻¹).val.val,h₁,mul_one]
  have he := trace_mul_cycle (k.val⁻¹).val.val (g⁻¹).val.val ((g⁻¹).val.valᴴ * k.val.val.val)
  rw [he,mul_assoc (g⁻¹).val.valᴴ _ (k.val⁻¹).val.val, h₁,mul_one,
    trace_mul_comm (g⁻¹).val.valᴴ]


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

abbrev Signs.{a} (n : ℕ) := Ix.{a} n → Bool

def bit (b : Bool) : ℝ := if b then -1 else 1

lemma bit_sq (b : Bool) : bit b * bit b = 1 := by cases b <;> simp [bit]
lemma bit_norm (b : Bool) : ‖bit b‖ = 1 := by cases b <;> simp [bit]

def signUnit (b : Bool) : ℂˣ :=
  ⟨bit b,bit b,by rw [← Complex.ofReal_mul,bit_sq,Complex.ofReal_one],
    by rw [← Complex.ofReal_mul,bit_sq,Complex.ofReal_one]⟩

def sign (r : Bool) (ε : Signs.{u} n) : group.{u} r n :=
  scaleGL (fun i => signUnit (ε i)) (fun _ => Legal.real _ _)

lemma sign_val (r : Bool) (ε : Signs.{u} n) :
    (sign r ε).val.val = diagonal (fun i => (bit (ε i):ℂ)) := rfl

lemma sign_square (r : Bool) (ε : Signs.{u} n) : sign r ε * sign r ε = 1 := by
  apply Subtype.ext
  apply Units.ext
  change (sign r ε).val.val * (sign r ε).val.val = 1
  rw [sign_val,diagonal_mul_diagonal]
  simp_rw [← Complex.ofReal_mul,bit_sq,Complex.ofReal_one]
  exact diagonal_one

lemma sign_inv (r : Bool) (ε : Signs.{u} n) : (sign r ε)⁻¹ = sign r ε :=
  inv_eq_of_mul_eq_one_right (sign_square _ _)

lemma sign_mem (r : Bool) (ε : Signs.{u} n) : sign r ε ∈ rotations.{u} r n := by
  apply (compact_iff _).mpr
  intro i j
  change ((sign r ε)⁻¹).val.val j i = conj ((sign r ε).val.val i j)
  rw [sign_inv,sign_val,diagonal_apply,diagonal_apply]
  by_cases e : i = j
  · subst j;simp
  simp [e,Ne.symm e]

lemma diag_comm {g h : group.{u} r n} {d e : Ix.{u} n → ℂ}
    (hg : g.val.val = diagonal d) (hh : h.val.val = diagonal e) : g*h = h*g := by
  apply Subtype.ext
  apply Units.ext
  change g.val.val * h.val.val = h.val.val * g.val.val
  rw [hg,hh,diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

lemma sign_shear (ε : Signs.{u} n) (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ)
    (hz : Legal r z) (t : ℝ) :
    shear a b hab z hz t * sign r ε =
      sign r ε * shear a b hab z hz ((bit (ε a) * bit (ε b))*t) := by
  apply Subtype.ext
  apply Units.ext
  change (shear a b hab z hz t).val.val * (sign r ε).val.val =
    (sign r ε).val.val * (shear a b hab z hz ((bit (ε a) * bit (ε b))*t)).val.val
  rw [sign_val]
  ext j k
  rw [mul_diagonal,Matrix.diagonal_mul,shear_entry,shear_entry,add_mul,mul_add]
  congr 1
  · by_cases e : j = k
    · subst k;simp
    simp [Matrix.one_apply,e]
  simp only [stdBasisMatrix,of_apply]
  split
  · next e =>
      rcases e with ⟨e₁,e₂⟩
      subst a;subst b
      push_cast
      have h : (bit (ε j):ℂ) * (bit (ε j):ℂ) = 1 := by
        rw [← Complex.ofReal_mul,bit_sq,Complex.ofReal_one]
      linear_combination -(bit (ε k):ℂ) * (t:ℂ) * z * h
  simp

lemma reversed_shear (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ)
    (hz : Legal r z) (t : ℝ) :
    ∃ k : group.{u} r n, k * shear a b hab z hz t = (shear a b hab z hz t)⁻¹ * k := by
  let ε : Signs.{u} n := fun j => decide (j=a)
  refine ⟨sign r ε,?_⟩
  rw [(shear_flow _ _ _ _ _).inv,sign_shear]
  simp [bit,ε,hab.symm]

lemma sign_axis (ε : Signs.{u} n) (r : Bool) (d : Dir.{u} n) :
    ∃ c : ℝ, ‖c‖ = 1 ∧ ∀ t, axis r d t * sign r ε = sign r ε * axis r d (c*t) := by
  by_cases h : d.1 = d.2.1
  · refine ⟨1,norm_one,fun t => ?_⟩
    rw [one_mul,axis,dif_pos h]
    exact diag_comm (dilation_val _ _ _) (sign_val _ _)
  refine ⟨bit (ε d.1) * bit (ε d.2.1),by rw [norm_mul,bit_norm,bit_norm,one_mul],fun t => ?_⟩
  simp only [axis,dif_neg h]
  exact sign_shear _ _ _ _ _ _ _


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open MeasureTheory.Measure

def reciprocal (g : group.{u} r n) : group.{u} r n :=
  ⟨⟨((g⁻¹).val.val)ᵀ,(g.val.val)ᵀ,by
        rw [← transpose_mul,show g.val.val * (g⁻¹).val.val = 1 from g.val.val_inv,transpose_one],by
        rw [← transpose_mul,show (g⁻¹).val.val * g.val.val = 1 from g.val.inv_val,transpose_one]⟩,
    fun e => Units.ext (Matrix.ext fun j k => legal_entry g⁻¹ k j e)⟩

lemma reciprocal_val (g : group.{u} r n) :
    (reciprocal g).val.val = ((g⁻¹).val.val)ᵀ := rfl

lemma reciprocal_inv (g : group.{u} r n) :
    ((reciprocal g)⁻¹).val.val = g.val.valᵀ := rfl

lemma reciprocal_invol (g : group.{u} r n) : reciprocal (reciprocal g) = g := by
  apply Subtype.ext
  apply Units.ext
  rw [reciprocal_val,reciprocal_inv,transpose_transpose]

lemma reciprocal_continuous (r : Bool) (n : ℕ) :
    Continuous (reciprocal.{u} (r:=r) (n:=n)) := by
  apply (view_closed r n).isEmbedding.continuous_iff.mpr
  have h := (view_closed.{u} r n).continuous
  exact (continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp ((continuous_apply j).comp h.snd)).prodMk
      (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp ((continuous_apply j).comp h.fst))

def involution (r : Bool) (n : ℕ) : group.{u} r n ≃ₜ* group.{u} r n where
  toFun := reciprocal
  invFun := reciprocal
  left_inv := reciprocal_invol
  right_inv := reciprocal_invol
  map_mul' a b := by
    apply Subtype.ext
    apply Units.ext
    rw [reciprocal_val,_root_.mul_inv_rev]
    exact transpose_mul _ _
  continuous_toFun := reciprocal_continuous _ _
  continuous_invFun := reciprocal_continuous _ _

variable [LocallyCompactSpace (group.{u} r n)] [SigmaCompactSpace (group.{u} r n)]

lemma modular_diagonal {g : group.{u} r n} {d : Ix.{u} n → ℂ}
    (hd : g.val.val = diagonal d) : modularCharacterFun g = 1 := by
  apply modular_one_of_inverse
  have he : involution r n g⁻¹ = g := by
    apply Subtype.ext
    apply Units.ext
    change (reciprocal g⁻¹).val.val = _
    rw [reciprocal_val,inv_inv,hd,diagonal_transpose]
  exact (modular_equiv (involution r n) g⁻¹).symm.trans (congrArg modularCharacterFun he)


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open MeasureTheory.Measure
def Neutral (r : Bool) [LocallyCompactSpace (group.{u} r n)] (M : CMats.{u} n) : Prop :=
  ∃ g : group.{u} r n, modularCharacterFun g = 1 ∧ g.val.val = M

variable [LocallyCompactSpace (group.{u} r n)] [SigmaCompactSpace (group.{u} r n)]

lemma Neutral.mul {M N : CMats.{u} n} (hM : Neutral r M) (hN : Neutral r N) :
    Neutral r (M*N) := by
  obtain ⟨g,hg,rfl⟩ := hM
  obtain ⟨k,hk,rfl⟩ := hN
  exact ⟨g*k,by rw [modularCharacterFun_map_mul,hg,hk,one_mul],rfl⟩

lemma Neutral.trans (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ) (hz : Legal r z) :
    Neutral r (transvection a b z) := by
  obtain ⟨k,hk⟩ := reversed_shear a b hab z hz 1
  exact ⟨_,modular_reversed hk,by rw [shear_val,Complex.ofReal_one,one_mul]⟩

lemma Neutral.diag (d : Ix.{u} n → ℂ) (h : ∀ j, Legal r (d j))
    (hd : (diagonal d).det ≠ 0) : Neutral r (diagonal d) := by
  rw [det_diagonal,Finset.prod_ne_zero_iff] at hd
  let g := scaleGL (fun j => Units.mk0 (d j) (hd j (Finset.mem_univ _))) h
  exact ⟨g,modular_diagonal (d:=d) rfl,rfl⟩

lemma Neutral.mapField {F : Type*} [Field F] (f : F →+* ℂ) (hf : ∀ z, Legal r (f z))
    (M : Matrix (Ix.{u} n) (Ix.{u} n) F) (hM : (f.mapMatrix M).det ≠ 0) :
    Neutral r (f.mapMatrix M) := by
  have hn : M.det ≠ 0 := fun h => hM ((f.map_det M).symm.trans
    ((congrArg f h).trans (map_zero _)))
  apply diagonal_transvection_induction_of_det_ne_zero
    (fun Y => Neutral r (f.mapMatrix Y)) M hn
  · intro d hd
    have he : f.mapMatrix (diagonal d) = diagonal (fun j => f (d j)) := by
      ext j k
      change f (diagonal d j k) = _
      by_cases h : j = k <;> simp [diagonal_apply,h]
    rw [he]
    apply Neutral.diag _ (fun _ => hf _)
    rw [← he]
    exact ((f.map_det _).symm.trans_ne ((map_ne_zero_iff f f.injective).mpr hd))
  · intro t
    have he : f.mapMatrix t.toMatrix = transvection t.i t.j (f t.c) := by
      change f.mapMatrix (1 + stdBasisMatrix t.i t.j t.c) = _
      rw [map_add,map_one,transvection]
      congr 1
      ext a b
      change f (stdBasisMatrix t.i t.j t.c a b) = _
      simp only [stdBasisMatrix,of_apply]
      split <;> simp
    rw [he]
    exact Neutral.trans _ _ t.hij _ (hf _)
  intro M N _ _ hM hN
  rw [map_mul]
  exact hM.mul hN

theorem unimodular (g : group.{u} r n) : modularCharacterFun g = 1 := by
  have hdet : g.val.val.det ≠ 0 := (GeneralLinearGroup.det g.val).ne_zero
  have ha : Neutral r g.val.val := by
    cases r
    · exact Neutral.mapField (RingHom.id ℂ) (fun _ e => by contradiction) g.val.val hdet
    let M := Matrix.of fun j k => (g.val.val j k).re
    have he : Complex.ofRealHom.mapMatrix M = g.val.val := by
      ext j k
      change ((g.val.val j k).re : ℂ) = g.val.val j k
      simpa [phase] using separate (legal_entry g j k)
    rw [← he] at hdet ⊢
    exact Neutral.mapField _ (Legal.real _) _ hdet
  obtain ⟨k,hk,he⟩ := ha
  exact (show k = g from Subtype.ext (Units.ext he)) ▸ hk


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

def field (X : CMats.{u} n) : Ambient.{u} n →L[ℝ] Ambient.{u} n :=
  (((velProd n).flip X).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((velProd n (-X)).comp (ContinuousLinearMap.snd ℝ _ _))

lemma opposite_field (r : Bool) (i : Positive.{u} n) (g : group.{u} r n) :
    (opposite r i).R.field (view g) = field (tangent r i.val)ᴴ (view g) := by
  rw [tangent,conjTranspose_stdBasisMatrix]
  exact field_right (shear_flow _ _ _ _ _) _

lemma linear_fields (r : Bool) (n : ℕ) :
    (cone.{u} r n).LinearFields := by
  intro i
  refine ⟨field (tangent r i.val) - field (tangent r i.val)ᴴ,fun g => ?_⟩
  rw [ContinuousLinearMap.sub_apply]
  exact congrArg₂ (· - ·) (field_right (axis_flow r i.val) g) (opposite_field r i g)

lemma field_sub (X Y : CMats.{u} n) (x : Ambient.{u} n) :
    field X x - field Y x = field (X-Y) x := by
  apply Prod.ext
  · exact (Matrix.mul_sub (Matrix.of x.1) X Y).symm
  · change -X * Matrix.of x.2 - -Y * Matrix.of x.2 = -(X-Y) * Matrix.of x.2
    rw [← sub_mul]
    congr 1
    abel

lemma compact_deriv {q : ℝ → rotations.{u} r n} {X : CMats.{u} n}
    (hq : HasDerivAt (fun t => read (q t).val) (show Vel.{u} n from X) 0) (hs : Xᴴ = -X)
    (g : group.{u} r n) :
    HasDerivAt (fun t => view (g * (q t).val)) (field X (view g)) 0 := by
  have hq' : HasDerivAt (fun t => read (q t).val⁻¹) (show Vel.{u} n from -X) 0 := by
    rw [← hs]
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    change HasDerivAt (fun t => ((q t).val⁻¹).val.val a b) _ _
    simp_rw [compact_inv,conjTranspose_apply]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hq b) a)
  have hg : HasDerivAt (fun _ : ℝ => read g) (0 : CMats.{u} n) 0 :=
    hasDerivAt_const _ _
  have hg' : HasDerivAt (fun _ : ℝ => read g⁻¹) (0 : CMats.{u} n) 0 :=
    hasDerivAt_const _ _
  have h₁ := deriveMul hg hq
  have h₂ := deriveMul hq' hg'
  rw [zero_mul,zero_add] at h₁
  rw [mul_zero,add_zero] at h₂
  simp only [view,_root_.mul_inv_rev]
  exact h₁.prodMk h₂

lemma radius_invariant (r : Bool) (i : Positive.{u} n) :
    (cone r n).deriv i (fun g => (Tests.Cone.radius entry (view g):ℂ)) = 0 := by
  let f := fun g : group.{u} r n => (Tests.Cone.radius entry (view g) : ℂ)
  letI : MeasurableSpace (group.{u} r n) := borel _
  letI : BorelSpace (group.{u} r n) := ⟨rfl⟩
  have hs : Tests.Smooth (chart r n) f := by
    simpa only [f,Tests.Cone.distanceSq,Tests.Cone.radius,map_zero,sub_zero] using
      ((linear_fields.{u} r n).distance entry 0).smooth
  obtain ⟨F,hF,hf⟩ := hs
  let X := tangent r i.val
  have hv := valid_tangent r i.val
  have ht : (X-Xᴴ)ᴴ = -(X-Xᴴ) := by simp only [conjTranspose_sub,conjTranspose_conjTranspose,neg_sub]
  obtain ⟨q,h₀,hq⟩ := compact_curve (hv.sub hv.conjTranspose) ht
  funext g
  have hd := ((hF.differentiable (by simp)) (view (g*(q 0).val))).hasFDerivAt.comp_hasDerivAt _
    (compact_deriv hq ht g)
  have hv' : ∀ g, F (view g) = f g := hf
  have hc : ∀ t, f (g*(q t).val) = f g := fun t => radius_rotation _ _
  simp only [Function.comp_def,hv',hc,h₀,mul_one] at hd
  have hz := hd.unique (hasDerivAt_const (0:ℝ) (f g))
  change (cone r n).deriv i f g = 0
  rw [Tests.Cone.deriv_formula _ _ hF hf]
  have he := congrArg₂ (· - ·) (field_right (axis_flow r i.val) g) (opposite_field r i g)
  exact (congrArg (fderiv ℝ F (view g)) (he.trans (field_sub X Xᴴ (view g)))).trans hz

theorem has_peak (r : Bool) (n : ℕ) : ∃ c, (cone.{u} r n).Peak c := by
  letI : MeasurableSpace (group.{u} r n) := borel _
  letI : BorelSpace (group.{u} r n) := ⟨rfl⟩
  exact (linear_fields r n).peak entries_ext radius_ge (radius_invariant r)


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end



end


-- RedIDModels
section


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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

open RealOrComplex

/-- The single-place statement directly on a pair of bounded smooth
Whittaker models, formulated on GL_n over the two archimedean fields. -/
def StandardModels.{a} : Prop :=
  ∀ (r : Bool) {m : ℕ}, 1 < m →
    ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
      (B : ModuleTest r m V) (i : V →ₗ[Coefficient.{a}] BoundedPair r m),
      SmoothBounded B i → Analytic.pairTranslation {g | upper g} RealOrComplex.character i →
      (∃ x g, (i x g).2 ≠ 0) → ∃ c : ℂ, ∀ x g, (i x g).1 = c * (i x g).2

theorem standard_models (A : StandardModels.{u}) : AdmissibleUniqueness.{u} := by
  intro F _ _ v m hm
  let s := base v
  have e : site s = v := InfinitePlace.mk_embedding _
  rw [← e]
  intro V _ _ B ha θ hθ P Q hP hQ hQ₀
  let i := pairMap hP hQ
  have hn : ∃ x g, (i x g).2 ≠ 0 := by
    by_contra! h
    apply hQ₀
    funext g
    exact LinearMap.ext fun x ↦ ULift.ext _ _ (h x g)
  have hh := smooth_pair hP hQ
  have hu : Analytic.pairTranslation {g | upper g} RealOrComplex.character (reframeMap i) := by
    intro b hb x t
    change i x (enter s m (b*t)) = _ • i x (enter s m t)
    rw [map_mul (enter s m),← enter_character s b]
    exact Prod.ext (hP.unipotent _ (enter_upper _ hb) _ x) (hQ.unipotent _ (enter_upper _ hb) _ x)
  obtain ⟨x,g,hg⟩ := hn
  have hg' : (reframeMap i x (atSite s m g)).2 ≠ 0 := by
    change (i x (enter s m (atSite s m g))).2 ≠ 0
    rwa [enter_left]
  have hi := hh.inj ⟨x,g,hg⟩
  obtain ⟨c,hc⟩ := A (realFlag s) hm _ _ (reframe_smooth ha hθ hi hh) hu ⟨x,_,hg'⟩
  refine ⟨complexLift.{u} c,?_⟩
  funext b
  apply LinearMap.ext
  intro y
  have h := hc y (atSite s m b)
  change (i y (enter s m (atSite s m b))).1 = c * (i y (enter s m (atSite s m b))).2 at h
  rw [enter_left] at h
  exact ULift.ext _ _ h

open LocalLanglands.SmoothDual

theorem from_models (hG : GelfandKazhdan.{u}) (A : StandardModels.{u})
    (rs : RankinSelberg.{u}) {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) :
    MatrixIndependence.{u} :=
  from_admissible hG (standard_models A) rs U

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end





end
