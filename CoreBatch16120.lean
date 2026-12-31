import CoreBatch16117
import CoreBatch00575
import CoreBatch10925


-- InfinityParameters
section



/-! # Archimedean parameters on the explicit cuspidal spaces -/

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

structure InfinityParameters.{a} where
  parameters : ∀ {K : Type a} [Field K] [NumberField K] {n : ℕ},
    ClassicalSpace K n → Emb K → ArchParameter n

namespace InfinityParameters
def theory (A : InfinityParameters.{u}) : AnalyticTheory.{u} where
  functions := classicalVectors
  parameters := A.parameters

/-- The multiplicity and genericity assertions are used only on the
given invariant spaces, with a continuous central character and scalar
commutant. The determinant formula concerns that same character. -/
structure Laws (A : InfinityParameters.{u}) : Prop where
  multiplicity : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    X.ScalarCommutant → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω →
    ∀ (U : Submodule Coefficient.{u} X.V)
      (hh : SimplePart X.discrete.toMinimal.toInvariant.rotate U),
    FiniteDimensional Coefficient.{u} U → ∀ L : FiniteLevel K n,
    finiteMultiplicity hh.2.1 (FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype))
  nonvanishing : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    X.ScalarCommutant → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → X.Nonvanishing
  conjugate : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (s : Emb K) (w : ℂˣ), (A.parameters X s).trace (LocalType.Logarithm.bar w) =
      (A.parameters X (mate s)).trace w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → ∀ s w,
      (ω (1,infiniteFactor s w)).val = LinearMap.det ((A.parameters X s).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (χ : ClassChar K) (s : Emb K) (w : ℂˣ), (A.parameters (X.twist χ) s).trace w =
      twistAt χ s w * (A.parameters X s).trace w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : ClassicalSpace K n) (f : K ≃ₐ[ℚ] L)
    (hf : ∀ b, f b = algebraMap K L b) (s : Emb L) (w : ℂˣ),
    (A.parameters (X.transport f hf) s).trace w =
      (A.parameters X (s.comp f.toAlgHom)).trace w


variable {A : InfinityParameters.{u}}

theorem Laws.admissible (h : A.Laws) (X : ClassicalSpace K n) (hi : ∀ x : X.V, ZeroMeans x.val) :
    Admissibility X.discrete.toMinimal := by
  obtain ⟨ω,hω⟩ := X.central
  exact ⟨X.smooth,X.compact_finite,h.multiplicity X X.scalar hi ω hω⟩

theorem Laws.promote (h : A.Laws) : A.theory.Laws where
  admissible := fun X ↦ h.admissible X
  coefficient X hi := by
    obtain ⟨ω,hω⟩ := ClassicalSpace.central X
    exact ClassicalSpace.whittaker X (h.nonvanishing X (ClassicalSpace.scalar X) hi ω hω)
  conjugate X := h.conjugate X
  central X := by
    obtain ⟨ω,hω⟩ := ClassicalSpace.central X
    exact ⟨ω,hω,h.determinant X ω hω⟩
  tensor X := h.tensor X
  places X := h.places X

end InfinityParameters

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- Unitarize
section



/-! # Unitarizing a cuspidal space by its central character -/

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

namespace Unitarize
variable {X : ClassicalSpace K n} {ω : Idelic K →* ℂˣ}

def root (n : ℕ) : ℂˣ →* ℂˣ := powAbs (- (n : ℝ)⁻¹)

theorem root_norm (hn : 0 < n) (z : ℂˣ) :
    ‖(((root n z) ^ n * z).val)‖ = 1 := by
  rw [Units.val_mul,Units.val_pow_eq_pow_val,norm_mul,norm_pow]
  change ‖((‖z.val‖ ^ (-(n:ℝ)⁻¹) : ℝ) : ℂ)‖ ^ n * ‖z.val‖ = 1
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_neg (norm_nonneg _),inv_pow,
    Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne',
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.ne_zero)]

def character (n : ℕ) (C : ClassChar K) : ClassChar K where
  fin := (root n).comp C.fin
  inf := (root n).comp C.inf
  cont := (cont_powAbs _).comp C.cont
  arch := (cont_powAbs _).comp C.arch
  principal t := by
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul,C.principal,map_one]

def twist (X : ClassicalSpace K n) (h : Central X.V ω) : ClassChar K :=
  character n (h.split X.discrete)

def newCentral (n : ℕ) (ω : Idelic K →* ℂˣ) : Idelic K →* ℂˣ :=
  ((root n).comp ω) ^ n * ω

theorem unitary (X : ClassicalSpace K n) (ω : Idelic K →* ℂˣ) (g : Idelic K) :
    ‖(newCentral n ω g).val‖ = 1 := by
  rw [newCentral,MonoidHom.mul_apply,MonoidHom.pow_apply,MonoidHom.comp_apply]
  exact root_norm X.positive _

theorem det_scalar {R : Type u} [CommRing R] (z : Rˣ) :
    GeneralLinearGroup.det (scalar n z) = z ^ n := by
  apply Units.ext
  change Matrix.det (Matrix.scalar (Ix.{u} n) z.val) = _
  rw [Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ]
  simp [Ix]

theorem factor (h : Central X.V ω) (a : (realRing K)ˣ) (z : Ideles K) :
    ((Change.character (n:=n) (twist X h)).factor (scalar n a,scalar n z)).val =
      complexLift.{u} ((root n (ω (z,coordinates a))) ^ n).val := by
  change complexLift.{u} (root n (ω (1,coordinates (GeneralLinearGroup.det (scalar n a)))) *
    root n (ω (GeneralLinearGroup.det (scalar n z),1))).val = _
  rw [det_scalar,det_scalar,map_pow,←map_mul,←map_mul,Prod.mk_mul_mk,one_mul,mul_one]
  rw [show (z ^ n,coordinates a ^ n) = ((z,coordinates a) : Idelic K) ^ n from rfl,
    map_pow,map_pow]

theorem central (h : Central X.V ω) :
    Central (X.twist (twist X h)).V (newCentral n ω) where
  continuous := by
    have ht : Continuous ((root n).comp ω) := (cont_powAbs _).comp h.continuous
    change Continuous (fun x ↦ (((root n).comp ω) x) ^ n * ω x)
    exact (ht.pow n).mul h.continuous
  action a z x g := by
    obtain ⟨y,hy,he⟩ := x.prop
    let c := Change.character (n:=n) (twist X h)
    change c.pullback y = x.val at he
    rw [← he]
    change (c.factor (g * (scalar n a,scalar n z))).val *
        value y (g * (scalar n a,scalar n z)) =
      _ * ((c.factor g).val * value y g)
    rw [map_mul,Units.val_mul,factor h,h.action a z ⟨y,hy⟩ g]
    rw [newCentral,MonoidHom.mul_apply,MonoidHom.pow_apply,MonoidHom.comp_apply,
      Units.val_mul,map_mul]
    ac_rfl

theorem whittaker (X : ClassicalSpace K n) (χ : ClassChar K)
    (hv : ClassicalSpace.Nonvanishing (X.twist χ)) : X.Nonvanishing := by
  let c := Change.character (n:=n) χ
  refine FormTests.PeriodData.Forms.untwist (s:=X.periods) (t:=ClassicalSpace.periods (X.twist χ))
    c.factor ?_ ?_ hv
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change Units.map complexLift.{u}.toMonoidHom
      (χ.inf (coordinates (GeneralLinearGroup.det x)) * χ.fin (GeneralLinearGroup.det y)) = 1
    rw [hx.determinant,hy.determinant,map_one,map_one,map_one,one_mul,map_one]
  intro y
  obtain ⟨x,hx,he⟩ := y.prop
  refine ⟨⟨x,hx⟩,fun b ↦ ?_⟩
  rw [← he]
  rfl

/-- The group at every place can be made smaller. Almost all of the
factors remain the prescribed integral subgroup. -/
def meet (J L : FiniteLevel K n) : FiniteLevel K n where
  group v := J.group v ⊓ L.group v
  opened v := by
    letI := (placeTopology v).top
    exact (J.opened v).inter (L.opened v)
  compact v := by
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    exact (J.compact v).inter_right ((L.group v).isClosed_of_isOpen (L.opened v))
  outside := by
    filter_upwards [J.outside,L.outside] with v hv hw
    rw [hv,hw,inf_idem]

theorem mem_meet {J L : FiniteLevel K n} {g : FiniteGL K n}
    (hg : g ∈ (meet J L).product) : g ∈ J.product ∧ g ∈ L.product := by
  refine ⟨Subgroup.mem_iInf.mpr fun v ↦ ?_,Subgroup.mem_iInf.mpr fun v ↦ ?_⟩
  · exact (show projection v n g ∈ J.group v ⊓ L.group v from Subgroup.mem_iInf.mp hg v).1
  · exact (show projection v n g ∈ J.group v ⊓ L.group v from Subgroup.mem_iInf.mp hg v).2

theorem refine_level (J : FiniteLevel K n) (χ : ClassChar K) :
    ∃ L : FiniteLevel K n, ∀ g ∈ L.product, g ∈ J.product ∧
        (Change.character (n:=n) χ).factor (1,g) = 1 := by
  have he : IsLocallyConstant (fun g : FiniteGL K n ↦ χ.fin (GeneralLinearGroup.det g)) :=
    χ.smooth.comp_continuous FormTests.gl_det
  obtain ⟨L,hL⟩ := IntegralFamily.basis
    {g : FiniteGL K n | χ.fin (GeneralLinearGroup.det g) =
      χ.fin (GeneralLinearGroup.det (1 : FiniteGL K n))}
    ((IsLocallyConstant.iff_eventually_eq _).mp he 1)
  refine ⟨meet J L,fun g hg ↦ ⟨(mem_meet hg).1,?_⟩⟩
  have eg : χ.fin (GeneralLinearGroup.det g) = χ.fin (GeneralLinearGroup.det (1 : FiniteGL K n)) :=
    hL g (mem_meet hg).2
  change Units.map complexLift.{u}.toMonoidHom
    (χ.inf (atDet (1 : Factor K n)) * χ.fin (GeneralLinearGroup.det g)) = 1
  rw [eg,map_one,map_one,map_one,map_one,one_mul,map_one]

def equiv (X : ClassicalSpace K n) (χ : ClassChar K) :
    X.V ≃ₗ[Coefficient.{u}] (X.twist χ).V :=
  (Change.character χ).pullback.submoduleMap X.V

theorem rotate (X : ClassicalSpace K n) (χ : ClassChar K) (k : Adelic.unitary K n) (x : X.V) :
    (X.twist χ).discrete.toMinimal.toInvariant.rotate k (equiv X χ x) =
      ((Change.character (n:=n) χ).factor (k.val,1)).val •
        equiv X χ (X.discrete.toMinimal.toInvariant.rotate k x) := by
  apply Subtype.ext
  exact (Change.character χ).shift_pull x.val k.val

theorem fixed (X : ClassicalSpace K n) (χ : ClassChar K) (J : FiniteLevel K n) :
    ∃ L : FiniteLevel K n, ∀ x ∈ FixSpace (X.discrete.toMinimal.space.action.comp J.product.subtype),
      equiv X χ x ∈ FixSpace ((X.twist χ).discrete.toMinimal.space.action.comp L.product.subtype) := by
  obtain ⟨L,hL⟩ := refine_level J χ
  refine ⟨L,fun x hx g ↦ ?_⟩
  obtain ⟨hm,he⟩ := hL _ g.prop
  have hb : translate g.val x.val = x.val := congrArg Subtype.val (hx ⟨g.val,hm⟩)
  apply Subtype.ext
  change translate g.val ((Change.character χ).pullback x.val) =
    (Change.character χ).pullback x.val
  rw [Change.translate_pull,he,Units.val_one,one_smul]
  exact congrArg (Change.character χ).pullback hb

end Unitarize

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG

end
end


-- UnitaryLaws
section


/-! # Transporting finite multiplicity through a scalar twist -/
noncomputable section
namespace BUFM.PositiveBG.CuspidalTensor.Multiplicity
open Module LinearMap Jacquet Jacquet.UnitaryForm
universe u
variable {k C V W : Type u} [Field k] [Group C]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {r : C →* Module.End k V} {s : C →* Module.End k W}
    {D U : Submodule k V} {T : Submodule k W}
    {e : V ≃ₗ[k] W} {χ : C → kˣ}

theorem simple_twist
    (ht : ∀ a x, s a (e x) = (χ a).val • e (r a x))
    (h : SimplePart r D) : SimplePart s (D.map e.toLinearMap) := by
  constructor
  · obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
    intro he
    have hz : e x ∈ (⊥ : Submodule k W) := he ▸
      (show e x ∈ D.map e.toLinearMap from ⟨x,hx,rfl⟩)
    exact hne (e.injective ((Submodule.mem_bot k).mp hz |>.trans (map_zero e).symm))
  constructor
  · rintro a _ ⟨x,hx,rfl⟩
    change s a (e x) ∈ _
    rw [ht]
    exact (D.map e.toLinearMap).smul_mem _ ⟨_,h.2.1 a x hx,rfl⟩
  intro E hE hS
  have he : E.comap e.toLinearMap ≤ D := by
    intro x hx
    obtain ⟨v,hv,hve⟩ := hE (show e x ∈ E from hx)
    exact (e.injective hve) ▸ hv
  have hp : Preserved r (E.comap e.toLinearMap) := by
    intro a x hx
    change e (r a x) ∈ E
    apply (E.smul_mem_iff (χ a).ne_zero).mp
    rw [← ht]
    exact hS a _ hx
  have hb := Submodule.map_comap_eq_of_surjective (f:=e.toLinearMap) e.surjective E
  rcases h.2.2 _ he hp with hz|hd
  · rw [hz,Submodule.map_bot] at hb
    exact Or.inl hb.symm
  rw [hd] at hb
  exact Or.inr hb.symm

theorem finite_twist
    (ht : ∀ a x, s a (e x) = (χ a).val • e (r a x))
    (hf : ∀ x ∈ U, e x ∈ T) (h : SimplePart r D)
    (hw : finiteMultiplicity (simple_twist ht h).2.1 T) :
    finiteMultiplicity h.2.1 U := by
  let d := e.submoduleMap D
  let f := d.arrowCongr e
  let v := homs h.2.1 U
  let w := homs (simple_twist ht h).2.1 T
  have hm : ∀ b : v, f b.val ∈ w := by
    intro b
    constructor
    · intro a z
      obtain ⟨x,rfl⟩ := d.surjective z
      let y : D := ⟨r a x.val,h.2.1 a _ x.prop⟩
      have hh : (⟨s a (d x).val,(simple_twist ht h).2.1 a _ (d x).prop⟩ :
          D.map e.toLinearMap) = (χ a).val • d y := by
        apply Subtype.ext
        exact ht a x.val
      rw [hh,map_smul]
      have he (x : D) : f b.val (d x) = e (b.val x) := by
        change e (b.val (d.symm (d x))) = _
        rw [d.symm_apply_apply]
      rw [he,he,ht]
      exact congrArg (fun u ↦ (χ a).val • e u) (b.prop.1 a x)
    intro z
    exact hf _ (b.prop.2 (d.symm z))
  haveI : FiniteDimensional k w := hw
  let j : v →ₗ[k] w := (f.toLinearMap.comp v.subtype).codRestrict w hm
  apply FiniteDimensional.of_injective j
  intro a b he
  apply Subtype.ext
  exact f.injective (congrArg Subtype.val he)

end BUFM.PositiveBG.CuspidalTensor.Multiplicity
end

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



namespace Unitarize
open scoped BigOperators

theorem determinant {a b : ArchParameter n} (η : ℂˣ →* ℂ)
    (he : ∀ w, b.trace w = η w * a.trace w) (w : ℂˣ) :
    LinearMap.det (b.act w) = η w ^ n * LinearMap.det (a.act w) := by
  obtain ⟨e,hh⟩ := match_characters (character_multiset
    (fun i ↦ η * (a.terms i).χ) (fun i ↦ (b.terms i).χ) (by
      intro z
      simp only [MonoidHom.mul_apply,← Finset.mul_sum]
      change η z * total a.terms z = total b.terms z
      rw [a.sum,b.sum,he]))
  rw [← b.product,← a.product,← Equiv.prod_comp e (fun i ↦ (b.terms i).χ w)]
  have hm (i) : (b.terms (e i)).χ w = η w * (a.terms i).χ w :=
    DFunLike.congr_fun (hh i) w
  simp only [hm,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem arch_conjugation (s : Emb K) (w : ℂˣ) :
    infiniteFactor s (LocalType.Logarithm.bar w) = infiniteFactor (mate s) w := by
  apply Subtype.ext
  funext t
  apply Units.ext
  change ((atWeil s (LocalType.Logarithm.bar w)).val t).val = ((atWeil (mate s) w).val t).val
  rw [weil_entries,weil_entries,Infinity.twice]
  change (if t = s then conj w.val else 1) * (if t = mate s then conj (conj w.val) else 1) = _
  rw [starRingEnd_self_apply,mul_comm]

theorem twistAt_nonzero (χ : ClassChar K) (s : Emb K) (w : ℂˣ) :
    twistAt χ s w ≠ 0 := (χ.inf (infiniteFactor s w)).ne_zero

end Unitarize


namespace InfinityParameters

/-- Analytic inputs on the unitary cuspidal spectrum. The parameter
assignment itself is defined on all spaces. Its scalar twist law and
transport under a field isomorphism are unrestricted. -/
structure UnitaryLaws (A : InfinityParameters.{u}) : Prop where
  multiplicity : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    X.ScalarCommutant → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
    ∀ (U : Submodule Coefficient.{u} X.V)
      (hh : SimplePart X.discrete.toMinimal.toInvariant.rotate U),
    FiniteDimensional Coefficient.{u} U → ∀ L : FiniteLevel K n,
    finiteMultiplicity hh.2.1 (FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype))
  nonvanishing : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    X.ScalarCommutant → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) → X.Nonvanishing
  conjugate : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
    ∀ (s : Emb K) (w : ℂˣ), (A.parameters X s).trace (LocalType.Logarithm.bar w) =
      (A.parameters X (mate s)).trace w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) → ∀ s w,
      (ω (1,infiniteFactor s w)).val = LinearMap.det ((A.parameters X s).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (χ : ClassChar K) (s : Emb K) (w : ℂˣ), (A.parameters (X.twist χ) s).trace w =
      twistAt χ s w * (A.parameters X s).trace w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : ClassicalSpace K n) (f : K ≃ₐ[ℚ] L)
    (hf : ∀ b, f b = algebraMap K L b) (s : Emb L) (w : ℂˣ),
    (A.parameters (X.transport f hf) s).trace w =
      (A.parameters X (s.comp f.toAlgHom)).trace w





variable {A : InfinityParameters.{u}}
open Unitarize

theorem UnitaryLaws.all (p : A.UnitaryLaws) : A.Laws where
  multiplicity {K} _ _ {n} X _ _ ω h D hd hf J := by
    let χ := Unitarize.twist X h
    let Y : ClassicalSpace _ _ := X.twist χ
    obtain ⟨L,hL⟩ := Unitarize.fixed X χ J
    let g := Y.discrete.toMinimal.toInvariant.rotate
    let a := fun k : Adelic.unitary K n ↦ (Change.character χ).factor (k.val,1)
    have ht : ∀ k x, g k (equiv X χ x) =
        (a k).val • equiv X χ (X.discrete.toMinimal.toInvariant.rotate k x) :=
      Unitarize.rotate X χ
    haveI := hf
    exact finite_twist ht hL hd (p.multiplicity Y Y.scalar Y.integrals _
      (Unitarize.central h) (Unitarize.unitary X ω) _ (simple_twist ht hd)
      (by infer_instance) L)
  nonvanishing X _ _ ω h := by
    let χ := Unitarize.twist X h
    let Y : ClassicalSpace _ _ := X.twist χ
    exact Unitarize.whittaker X χ (p.nonvanishing Y Y.scalar Y.integrals _
      (Unitarize.central h) (Unitarize.unitary X ω))
  conjugate X s w := by
    obtain ⟨ω,h⟩ := ClassicalSpace.central X
    let χ := Unitarize.twist X h
    have ht := p.conjugate (X.twist χ) _ (Unitarize.central h) (Unitarize.unitary X ω) s w
    have he : twistAt χ s (LocalType.Logarithm.bar w) = twistAt χ (mate s) w :=
      congrArg (fun a ↦ (χ.inf a).val) (arch_conjugation s w)
    rw [p.tensor,p.tensor,he] at ht
    exact mul_left_cancel₀ (twistAt_nonzero _ _ _) ht
  determinant X ω h s w := by
    let χ := Unitarize.twist X h
    have ht := p.determinant (X.twist χ) _ (Unitarize.central h) (Unitarize.unitary X ω) s w
    rw [Unitarize.determinant (twistAt χ s) (p.tensor X χ s)] at ht
    rw [newCentral,MonoidHom.mul_apply,MonoidHom.pow_apply,MonoidHom.comp_apply,
      Units.val_mul,Units.val_pow_eq_pow_val] at ht
    exact mul_left_cancel₀ (pow_ne_zero _ (twistAt_nonzero χ s w)) ht
  tensor := p.tensor
  places := p.places

end InfinityParameters


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ClassTransport
section


/-! # Scalar twists and change of the ground field on actual spaces of forms -/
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


namespace Unitarize

theorem equal_spaces {X Y : ClassicalSpace K n} (h : X.V = Y.V) : X = Y := by
  cases X
  cases Y
  simp only [Constituent.mk.injEq]
  exact h

def times (C D : ClassChar K) : ClassChar K where
  fin := C.fin * D.fin
  inf := C.inf * D.inf
  cont := C.cont.mul D.cont
  arch := C.arch.mul D.arch
  principal x := by
    rw [MonoidHom.mul_apply,MonoidHom.mul_apply,mul_mul_mul_comm,C.principal,D.principal,mul_one]

theorem combine {X : ClassicalSpace K n} {C D E : ClassChar K}
    (hf : ∀ z, C.fin z * D.fin z = E.fin z)
    (ha : ∀ z, C.inf z * D.inf z = E.inf z) :
    (X.twist C).twist D = X.twist E := by
  let c := Change.character (n:=n) C
  let d := Change.character (n:=n) D
  let e := Change.character (n:=n) E
  have hp (x : Form K n) : d.pullback (c.pullback x) = e.pullback x := by
    funext a b
    change (d.factor (a,b)).val * ((c.factor (a,b)).val * x a b) =
      (e.factor (a,b)).val * x a b
    rw [← mul_assoc,mul_comm (d.factor _).val,← Units.val_mul]
    have he : c.factor (a,b) * d.factor (a,b) = e.factor (a,b) := by
      let f := Units.map complexLift.{u}.toMonoidHom
      change f (C.inf (atDet a) * C.fin (GeneralLinearGroup.det b)) *
        f (D.inf (atDet a) * D.fin (GeneralLinearGroup.det b)) =
        f (E.inf (atDet a) * E.fin (GeneralLinearGroup.det b))
      rw [←map_mul,mul_mul_mul_comm,ha,hf]
    rw [he]
  apply equal_spaces
  change d.image (c.image X.V) = e.image X.V
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(hp x).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨c.pullback x,⟨x,hx,rfl⟩,hp x⟩

theorem twice_twist (X : ClassicalSpace K n) (C D : ClassChar K) :
    (X.twist C).twist D = X.twist (times C D) :=
  combine (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem transition (X : ClassicalSpace K n) (C D : ClassChar K) :
    (X.twist C).twist (times C.inverse D) = X.twist D := by
  apply combine
  · intro z
    change C.fin z * ((C.fin z)⁻¹ * D.fin z) = D.fin z
    rw [mul_inv_cancel_left]
  intro z
  change C.inf z * ((C.inf z)⁻¹ * D.inf z) = D.inf z
  rw [mul_inv_cancel_left]

variable [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b)

def restrictInfinity : LocalWD.Infinity.components L →* LocalWD.Infinity.components K where
  toFun z := ⟨fun s ↦ z.val (toField f s),fun s ↦ by
    dsimp only
    rw [toField_mate]
    exact z.prop _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def restrictFinite : Ideles L →* Ideles K :=
  Units.map (pullEquiv (placeMap f hf) (CuspidalModel.components f hf)).toRingHom.toMonoidHom

theorem continuous_finite : Continuous (restrictFinite f hf) := by
  have ht := adele_continuous (CuspidalModel.components f hf)
  apply Units.continuous_iff.mpr
  exact ⟨ht.comp Units.continuous_val,ht.comp Units.continuous_coe_inv⟩

omit [Algebra K L] in
theorem continuous_infinity : Continuous (restrictInfinity f) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun s ↦ (continuous_apply (toField f s)).comp continuous_subtype_val

def reindex (C : ClassChar K) : ClassChar L where
  fin := C.fin.comp (restrictFinite f hf)
  inf := C.inf.comp (restrictInfinity f)
  cont := C.cont.comp (continuous_finite f hf)
  arch := C.arch.comp (continuous_infinity f)
  principal z := by
    let x : Kˣ := Units.map f.symm.toRingEquiv.toRingHom.toMonoidHom z
    have he : restrictFinite f hf (SinglePlace.Induction.diagonal L z) =
        SinglePlace.Induction.diagonal K x := by
      apply Units.ext
      have ht := atFinite_field f hf (f.symm z.val)
      rw [f.apply_symm_apply] at ht
      exact ht
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,he]
    exact C.principal x

omit [Algebra K L] in
theorem field_iff (s : Emb L) (t : Emb K) :
    toField f t = s ↔ t = s.comp f.toAlgHom := by
  have hi : toField f (s.comp f.toAlgHom) = s := by
    apply AlgHom.ext
    intro b
    change s (f (f.symm b)) = _
    rw [f.apply_symm_apply]
  constructor
  · intro h
    rw [←h]
    apply AlgHom.ext
    intro b
    change t b = t (f.symm (f b))
    rw [f.symm_apply_apply]
  intro h
  rw [h,hi]


theorem twistAt_reindex (C : ClassChar K) (s : Emb L) (w : ℂˣ) :
    twistAt (reindex f hf C) s w = twistAt C (s.comp f.toAlgHom) w := by
  have ht : restrictInfinity f (infiniteFactor s w) =
      infiniteFactor (s.comp f.toAlgHom) w := by
    apply Subtype.ext
    funext t
    apply Units.ext
    change ((atWeil s w).val (toField f t)).val =
      ((atWeil (s.comp f.toAlgHom) w).val t).val
    rw [weil_entries,weil_entries,field_iff,field_iff]
    rfl
  exact congrArg (fun a ↦ (C.inf a).val) ht

theorem reindex_twist (X : ClassicalSpace K n) (C : ClassChar K) :
    (X.twist C).transport f hf = (X.transport f hf).twist (reindex f hf C) := by
  let a := Change.isomorphism (n:=n) f hf
  let c := Change.character (n:=n) C
  let b := Change.character (n:=n) (reindex f hf C)
  have he (g : Factor L n) (z : FiniteGL L n) :
      c.factor (a.arch g,a.fin z) = b.factor (g,z) := by
    let F := (pullEquiv (placeMap f hf) (CuspidalModel.components f hf)).toRingHom
    change Units.map complexLift.{u}.toMonoidHom
        (C.inf (coordinates (GeneralLinearGroup.det (GeneralLinearGroup.map (restriction f) g))) *
          C.fin (GeneralLinearGroup.det (GeneralLinearGroup.map F z))) = _
    rw [determinant_map,determinant_map]
    rfl
  have hp (x : Form K n) : a.pullback (c.pullback x) = b.pullback (a.pullback x) := by
    funext g z
    change (1 : Coefficient.{u}) * ((c.factor (a.arch g,a.fin z)).val * x (a.arch g) (a.fin z)) =
      (b.factor (g,z)).val * (1 * x (a.arch g) (a.fin z))
    rw [he,one_mul,one_mul]
  apply equal_spaces
  change a.image (c.image X.V) = b.image (a.image X.V)
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨a.pullback x,⟨x,hx,rfl⟩,(hp x).symm⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨c.pullback x,⟨x,hx,rfl⟩,hp x⟩

end Unitarize

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- UnitarySpectrum
section


/-! # Recognizing unitary twists and scaling archimedean parameters -/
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



namespace Unitarize
def OnUnitarySpectrum (X : ClassicalSpace K n) :=
  ∃ ω : Idelic K →* ℂˣ, Central X.V ω ∧ ∀ z, ‖(ω z).val‖ = 1

def normalizeBy (X : ClassicalSpace K n) : ClassChar K :=
  twist X (ClassicalSpace.central X).choose_spec

theorem normalized (X : ClassicalSpace K n) :
    OnUnitarySpectrum (X.twist (normalizeBy X)) :=
  ⟨_,central (ClassicalSpace.central X).choose_spec,unitary X _⟩

theorem coordinate_back (b : LocalWD.Infinity.components K) :
    coordinates (fromInfinite b) = b := by
  apply Subtype.ext
  funext s
  exact Units.ext rfl

theorem unique_central (X : ClassicalSpace K n) {ω η : Idelic K →* ℂˣ}
    (hω : Central X.V ω) (hη : Central X.V η) : ω = η := by
  obtain ⟨x,g,hg⟩ := nonzero_value X.discrete.toMinimal
  apply MonoidHom.ext
  rintro ⟨z,w⟩
  have h := (hω.action (fromInfinite w) z x g).symm.trans (hη.action (fromInfinite w) z x g)
  rw [coordinate_back] at h
  exact Units.ext (complexLift.{u}.injective (mul_right_cancel₀ hg h))

theorem twisted_central {X : ClassicalSpace K n} {ω : Idelic K →* ℂˣ}
    (h : Central X.V ω) (χ : ClassChar K) : Central (X.twist χ).V (χ.full ^ n * ω) where
  continuous := by
    change Continuous (fun x ↦ χ.full x ^ n * ω x)
    exact (χ.full_cont.pow n).mul h.continuous
  action a z x g := by
    obtain ⟨y,hy,he⟩ := x.prop
    let c := Change.character (n:=n) χ
    have hZ : (c.factor (scalar n a,scalar n z)).val =
        complexLift.{u} ((χ.full (z,coordinates a)) ^ n).val := by
      change complexLift.{u} (χ.inf (coordinates (GeneralLinearGroup.det (scalar n a))) *
        χ.fin (GeneralLinearGroup.det (scalar n z))).val =
        complexLift.{u} ((χ.fin z * χ.inf (coordinates a)) ^ n).val
      rw [det_scalar,det_scalar,map_pow,map_pow,map_pow,mul_pow,mul_comm]
    change c.pullback y = x.val at he
    rw [← he]
    change (c.factor (g * (scalar n a,scalar n z))).val *
        value y (g * (scalar n a,scalar n z)) =
      _ * ((c.factor g).val * value y g)
    rw [map_mul,Units.val_mul,hZ,h.action a z ⟨y,hy⟩ g]
    rw [MonoidHom.mul_apply,MonoidHom.pow_apply,Units.val_mul,map_mul]
    ac_rfl

theorem isUnitary_of_twist (X : ClassicalSpace K n) (χ : ClassChar K)
    (h : OnUnitarySpectrum X) (h' : OnUnitarySpectrum (X.twist χ)) :
    IsUnitary χ := by
  obtain ⟨ω,hω,h1⟩ := h
  obtain ⟨η,hη,h2⟩ := h'
  have he := unique_central (X.twist χ) hη (twisted_central hω χ)
  intro z
  have hz := h2 z
  rw [he,MonoidHom.mul_apply,MonoidHom.pow_apply,Units.val_mul,
    Units.val_pow_eq_pow_val,norm_mul,norm_pow,h1,mul_one] at hz
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one X.positive.ne').mp
  rw [hz,one_pow]

theorem continuous_twistAt (C : ClassChar K) (s : Emb K) : Continuous (twistAt C s) := by
  have h (t : Emb K) : Continuous (fun w : ℂˣ ↦ ((infiniteFactor s w).val t).val) := by
    change Continuous (fun w : ℂˣ ↦ ((atWeil s w).val t).val)
    simp only [weil_entries]
    have hz : Continuous (fun w : ℂˣ ↦ conj w.val) :=
      continuous_star.comp Units.continuous_val
    apply Continuous.mul
    · split_ifs
      · exact Units.continuous_val
      exact continuous_const
    split_ifs
    · exact hz
    exact continuous_const
  have hf : Continuous (infiniteFactor s) := by
    apply continuous_induced_rng.mpr
    refine continuous_pi fun t ↦ Units.continuous_iff.mpr ⟨h t,?_⟩
    simp only [Function.comp_def,Units.val_inv_eq_inv_val]
    exact (h t).inv₀ fun w ↦ ((infiniteFactor s w).val t).ne_zero
  exact Units.continuous_val.comp (C.arch.comp hf)


def scalarTensor (a : ArchParameter n) (η : ℂˣ →* ℂ) (he : Continuous η) :
    ArchParameter n where
  act :=
    { toFun := fun w ↦ η w • a.act w
      map_one' := by rw [map_one,map_one,one_smul]
      map_mul' w z := by
        rw [map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul] }
  continuous v l := by
    change Continuous fun w ↦ l (η w • a.act w v)
    simp only [map_smul,smul_eq_mul]
    exact he.mul (a.continuous v l)

theorem trace_scalarTensor (a : ArchParameter n) (η : ℂˣ →* ℂ) (he : Continuous η)
    (w : ℂˣ) : (scalarTensor a η he).trace w = η w * a.trace w := by
  change LinearMap.trace ℂ _ (η w • a.act w) = _
  rw [map_smul,smul_eq_mul]
  rfl

end Unitarize

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- UnitaryExtension
section



/-! # Extending the archimedean parameters to all central characters -/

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



namespace Unitarize

theorem transfer_unitary [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b)
    {X : ClassicalSpace K n} (h : OnUnitarySpectrum X) :
    OnUnitarySpectrum (X.transport f hf) := by
  obtain ⟨ω,hω,hu⟩ := h
  let C := hω.split X.discrete
  let χ := reindex f hf C
  have he (z : Ideles L) (w : LocalWD.Infinity.components L) : χ.full (z,w) =
      ω (restrictFinite f hf z,restrictInfinity f w) := by
    change ω (restrictFinite f hf z,1) * ω (1,restrictInfinity f w) = _
    rw [←map_mul,Prod.mk_mul_mk,mul_one,one_mul]
  refine ⟨χ.full,⟨χ.full_cont,?_⟩,?_⟩
  · intro a z x g
    obtain ⟨y,hy,ey⟩ := x.prop
    let d := Change.isomorphism (n:=n) f hf
    change d.pullback y = x.val at ey
    rw [← ey]
    let r := Units.map (restriction f).toMonoidHom a
    have ha : d.arch (scalar n a) = scalar n r := scalar_image (restriction f) a
    have hb : d.fin (scalar n z) = scalar n (restrictFinite f hf z) :=
      scalar_image (pullEquiv (placeMap f hf) (CuspidalModel.components f hf)).toRingHom z
    have hac : restrictInfinity f (coordinates a) = coordinates r := rfl
    change (1 : Coefficient.{u}) * y (d.arch (g.1 * scalar n a)) (d.fin (g.2 * scalar n z)) =
      _ * (1 * y (d.arch g.1) (d.fin g.2))
    rw [one_mul,one_mul,map_mul,map_mul,ha,hb,he,hac]
    exact hω.action r (restrictFinite f hf z) ⟨y,hy⟩ (d.arch g.1,d.fin g.2)
  rintro ⟨z,w⟩
  rw [he,hu]

end Unitarize


open Unitarize

/-- The only archimedean input is an assignment on the unitary spectrum. -/
structure UnitaryParameters.{a} where
  parameters : ∀ {K : Type a} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    OnUnitarySpectrum X → Emb K → ArchParameter n

namespace UnitaryParameters

def extend (A : UnitaryParameters.{u}) : InfinityParameters.{u} where
  parameters X s := scalarTensor (A.parameters (X.twist (normalizeBy X)) (normalized X) s)
    (twistAt (normalizeBy X).inverse s) (continuous_twistAt _ _)

structure Laws (A : UnitaryParameters.{u}) : Prop where
  multiplicity : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    X.ScalarCommutant → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
    ∀ (U : Submodule Coefficient.{u} X.V)
      (hh : SimplePart X.discrete.toMinimal.toInvariant.rotate U),
    FiniteDimensional Coefficient.{u} U → ∀ L : FiniteLevel K n,
    finiteMultiplicity hh.2.1 (FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype))
  nonvanishing : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    X.ScalarCommutant → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) → X.Nonvanishing

  conjugate : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (h : OnUnitarySpectrum X) (s : Emb K) (w : ℂˣ),
    (A.parameters X h s).trace (LocalType.Logarithm.bar w) =
      (A.parameters X h (mate s)).trace w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1) (s : Emb K) (w : ℂˣ),
      (ω (1,infiniteFactor s w)).val =
        LinearMap.det ((A.parameters X ⟨ω,h,hu⟩ s).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : ClassicalSpace K n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (χ : ClassChar K),
    IsUnitary χ → X.twist χ = Y → ∀ (s : Emb K) (w : ℂˣ),
      (A.parameters Y hy s).trace w = twistAt χ s w * (A.parameters X hx s).trace w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : ClassicalSpace K n) (Y : ClassicalSpace L n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.transport f hf = Y → ∀ (s : Emb L) (w : ℂˣ),
      (A.parameters Y hy s).trace w =
        (A.parameters X hx (s.comp f.toAlgHom)).trace w

variable {A : UnitaryParameters.{u}}


theorem Laws.recover (p : A.Laws) (X : ClassicalSpace K n) (D : ClassChar K)
    (hD : OnUnitarySpectrum (X.twist D)) (s : Emb K) (w : ℂˣ) :
    (A.parameters (X.twist D) hD s).trace w =
      twistAt D s w * (A.extend.parameters X s).trace w := by
  let C := normalizeBy X
  let χ := times C.inverse D
  have hi : OnUnitarySpectrum ((X.twist C).twist χ) := by
    rw [show (X.twist C).twist χ = X.twist D from transition X C D]
    exact hD
  have hu := isUnitary_of_twist _ χ (normalized X) hi
  have ht := p.tensor _ _ (normalized X) hD χ hu (transition X C D) s w
  rw [ht]
  change _ = _ * (scalarTensor (A.parameters (X.twist C) (normalized X) s)
    (twistAt C.inverse s) (continuous_twistAt _ _)).trace w
  have he : twistAt χ s w = twistAt C.inverse s w * twistAt D s w := rfl
  rw [trace_scalarTensor,he]
  ac_rfl

theorem Laws.restrict (p : A.Laws) (X : ClassicalSpace K n) (h : OnUnitarySpectrum X)
    (s : Emb K) (w : ℂˣ) :
    (A.extend.parameters X s).trace w = (A.parameters X h s).trace w := by
  let C := normalizeBy X
  have hu := isUnitary_of_twist X C h (normalized X)
  have ht := p.tensor _ _ h (normalized X) C hu rfl s w
  exact mul_left_cancel₀ (twistAt_nonzero C s w)
    ((p.recover X C (normalized X) s w).symm.trans ht)

theorem trace_congr {X Y : ClassicalSpace K n} (h : OnUnitarySpectrum X)
    (k : OnUnitarySpectrum Y) (e : X = Y) (s : Emb K) (w : ℂˣ) :
    (A.parameters X h s).trace w = (A.parameters Y k s).trace w := by
  subst Y
  rfl

theorem Laws.extended (p : A.Laws) : A.extend.UnitaryLaws where
  multiplicity := p.multiplicity
  nonvanishing := p.nonvanishing
  conjugate X ω h hu s w := by
    rw [p.restrict X ⟨ω,h,hu⟩,p.restrict X ⟨ω,h,hu⟩]
    exact p.conjugate _ _ _ _
  determinant X ω h hu s w := by
    have he : ∀ z, (A.extend.parameters X s).trace z =
        (1 : ℂˣ →* ℂ) z * (A.parameters X ⟨ω,h,hu⟩ s).trace z := by
      intro z
      rw [MonoidHom.one_apply,one_mul,p.restrict X ⟨ω,h,hu⟩]
    rw [Unitarize.determinant 1 he,MonoidHom.one_apply,one_pow,one_mul]
    exact p.determinant X ω h hu s w
  tensor X χ s w := by
    let D := normalizeBy (X.twist χ)
    have hd : OnUnitarySpectrum (X.twist (times χ D)) := by
      rw [← twice_twist]
      exact normalized _
    have he := p.recover X (times χ D) hd s w
    have eq : (A.parameters (X.twist (times χ D)) hd s).trace w =
        (A.parameters ((X.twist χ).twist D) (normalized (X.twist χ)) s).trace w := by
      exact trace_congr _ _ (twice_twist X χ D).symm s w
    have hh : twistAt (times χ D) s w = twistAt χ s w * twistAt D s w := rfl
    rw [eq,p.recover,hh] at he
    apply mul_left_cancel₀ (twistAt_nonzero D s w)
    exact he.trans (by ac_rfl)
  places X f hf s w := by
    let C := normalizeBy X
    let D := reindex f hf C
    let Y := X.transport f hf
    have hd : OnUnitarySpectrum (Y.twist D) := by
      rw [← show (X.twist C).transport f hf = Y.twist D from reindex_twist f hf X C]
      exact transfer_unitary f hf (normalized X)
    have he := p.places _ _ (normalized X) hd f hf (reindex_twist f hf X C) s w
    rw [p.recover,p.recover,show twistAt D s w = twistAt C (s.comp f.toAlgHom) w from
      twistAt_reindex f hf C s w] at he
    exact mul_left_cancel₀ (twistAt_nonzero _ _ _) he

theorem Laws.promote (p : A.Laws) : A.extend.Laws := p.extended.all

end UnitaryParameters


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ComplexTests
section


/-! # Recovering the modulus from the complex Weil tests -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open LocalWD.Infinity

/-- There are two contributions at each coordinate, including a real one. -/
theorem arch_square (x : LocalWD.Infinity.components K) :
    ∏ s, infiniteFactor s (x.val s) = x ^ 2 := by
  apply Subtype.ext
  funext t
  apply Units.ext
  let ev : LocalWD.Infinity.components K →* ℂ :=
    (Units.coeHom ℂ).comp ((Pi.evalMonoidHom _ t).comp (LocalWD.Infinity.components K).subtype)
  change ev (∏ s, infiniteFactor s (x.val s)) = ev (x ^ 2)
  rw [map_prod,map_pow]
  have he (s : Emb K) : ev (infiniteFactor s (x.val s)) =
      (if t = s then (x.val s).val else 1) *
        (if mate t = s then (x.val (mate s)).val else 1) := by
    change ((atWeil s (x.val s)).val t).val = _
    rw [weil_entries,x.property s]
    have iff : t = mate s ↔ mate t = s :=
      ⟨fun h ↦ by rw [h,LocalWD.Infinity.twice],fun h ↦ by rw [← h,LocalWD.Infinity.twice]⟩
    simp only [iff]
  simp only [he,Finset.prod_mul_distrib]
  simp [LocalWD.Infinity.twice,pow_two,show ev x = (x.val t).val by rfl]

theorem character_square {C D : ClassChar K}
    (hf : C.fin = D.fin) (ha : ∀ s w, twistAt C s w = twistAt D s w)
    (z : Idelic K) : C.full z ^ 2 = D.full z ^ 2 := by
  rcases z with ⟨a,x⟩
  change (C.fin a * C.inf x) ^ 2 = (D.fin a * D.inf x) ^ 2
  rw [hf,mul_pow,mul_pow,← map_pow C.inf,← map_pow D.inf,← arch_square,map_prod,map_prod]
  refine congrArg (D.fin a ^ 2 * ·) (Finset.prod_congr rfl fun s _ ↦ ?_)
  exact Units.ext (ha _ _)

theorem same_finite (X : ClassicalSpace K n) {C D : Ideles K →* ℂˣ}
    (h : X.discrete.toMinimal.space.central C)
    (h' : X.discrete.toMinimal.space.central D) : C = D := by
  obtain ⟨x,g,hg⟩ := nonzero_value X.discrete.toMinimal
  apply MonoidHom.ext
  intro a
  have h₀ := (h a x).symm.trans (h' a x)
  have he : complexLift.{u} (C a).val * value x.val g =
      complexLift.{u} (D a).val * value x.val g :=
    congrArg (fun y : X.V ↦ value y.val g) h₀
  exact Units.ext (complexLift.{u}.injective (mul_right_cancel₀ hg he))

variable {Z : UnitaryParameters.{u}}

theorem unitary_test (p : Z.Laws) (X : ClassicalSpace K n) (C : ClassChar K)
    (h : IsUnitary C)
    (ha : ∀ s w, twistAt C s w = ∏ i, ((Z.extend.parameters X s).terms i).χ w)
    (hf : X.discrete.toMinimal.space.central C.fin) : OnUnitarySpectrum X := by
  obtain ⟨ω,hω⟩ := X.central
  let D := hω.split X.discrete
  have he (z : Idelic K) : C.full z ^ 2 = D.full z ^ 2 := by
    apply character_square (same_finite X hf (hω.finite X.discrete)) _ z
    intro s w
    rw [ha,(Z.extend.parameters X s).product]
    exact (p.promote.determinant X ω hω s w).symm
  refine ⟨ω,hω,?_⟩
  rintro ⟨a,x⟩
  have hd : D.full (a,x) = ω (a,x) := by
    change ω (a,1) * ω (1,x) = _
    rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
  rw [← norm_pow,← Units.val_pow_eq_pow_val,← hd,← he,Units.val_pow_eq_pow_val,
    norm_pow,h,one_pow]

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CyclicSymmetries
section


/-! # Self-twists and field stabilizers on spaces of cusp forms -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

abbrev functions (X : ClassicalSpace K n) := X.discrete.toMinimal.space

variable (X : ClassicalSpace K n)

theorem maps_nonzero (e : X.V ≃ₗ[Coefficient.{u}] X.V) : e.toLinearMap ≠ 0 := by
  letI : Nontrivial X.V := (functions X).nonzero
  obtain ⟨x,hx⟩ := exists_ne (0 : X.V)
  intro h
  exact hx (e.injective ((DFunLike.congr_fun h x).trans (map_zero e).symm))

theorem twist_operator (C : ClassChar K) (h : X.twist C = X) :
    (functions X).intertwinesTwist C := by
  let d := Change.character (n:=n) C
  have hV : d.image X.V = X.V := congrArg Constituent.V h
  let T := d.pullback.ofSubmodules X.V X.V hV
  refine ⟨T.toLinearMap,maps_nonzero X T,fun g x ↦ ?_⟩
  have e : (d.factor (1,g)).val = complexLift.{u} (C.fin (GeneralLinearGroup.det g)).val := by
    change complexLift.{u} (C.inf (atDet (1 : Factor K n)) *
      C.fin (GeneralLinearGroup.det g)).val = _
    rw [map_one,map_one,one_mul]
  apply Subtype.ext
  exact (d.translate_pull x.val g).trans (congrArg (· • d.pullback (translate g x.val)) e)

/-- Pullback along the specified field automorphism. -/
def conjugate (s : K ≃ₐ[ℚ] K) : ClassicalSpace K n :=
  letI := s.toRingEquiv.toRingHom.toAlgebra
  X.transport s (fun _ ↦ rfl)

theorem stabilizer_operator (s : K ≃ₐ[ℚ] K) (h : conjugate X s = X) :
    (functions X).fixedBy s.symm := by
  letI := s.toRingEquiv.toRingHom.toAlgebra
  let d := Change.isomorphism (n:=n) s (fun _ ↦ rfl)
  have hV : d.image X.V = X.V := congrArg Constituent.V h
  let T := d.pullback.ofSubmodules X.V X.V hV
  refine ⟨T.symm.toLinearMap,maps_nonzero X T.symm,fun g x ↦ ?_⟩
  change T.symm ((functions X).action g x) =
    (functions X).action (d.fin g) (T.symm x)
  apply T.injective
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨y,rfl⟩ := T.surjective x
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  have he : (d.factor (1,g)).val = 1 := rfl
  exact (d.translate_pull y.val g).trans (by rw [he,one_smul]; rfl)


def distinctConjugates (L : Type u) [Field L] [NumberField L] [Algebra L K]
    (X : ClassicalSpace K n) : Prop :=
  ∀ s : K ≃ₐ[L] K, conjugate X (s.restrictScalars ℚ) = X → s = 1

set_option maxHeartbeats 970000 in
theorem free [Algebra L K]
    (h : ∀ s : K ≃ₐ[L] K, (functions X).fixedBy (s.restrictScalars ℚ) → s = 1) :
    distinctConjugates L X := by
  intro s hs
  have ht := stabilizer_operator X (s.restrictScalars ℚ) hs
  have eq : (s.restrictScalars ℚ).symm = s.symm.restrictScalars ℚ := rfl
  rw [eq] at ht
  have he : s⁻¹ = 1 := h s.symm ht
  exact inv_eq_one.mp he

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ClassicalConstituents
section




/-! # Recognizing global constituents using only their spaces of functions -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open PlaceRing.DirectArtin.FiniteComparison
variable {Z : UnitaryParameters.{u}}

abbrev classical (p : Z.Laws) := (Z.extend.theory.classes p.promote.promote).forms

abbrev chosen (p : Z.Laws) := (classical p).model p.promote.promote.rules

abbrev data (p : Z.Laws) (d : Fields.{u}) (Λ : correspondenceAt d) :=
  (withFiniteData d Λ (classical p).realizations).core

/-- The power sums of the spherical eigenvalues on actual spaces. -/
def separated.{a} : Prop :=
  ∀ {K I : Type a} [Field K] [NumberField K] [Fintype I]
    (d : I → ℕ) (π : ∀ i, ClassicalSpace K (d i)),
    Function.Injective (fun i ↦ (⟨d i,π i⟩ : Σ n, ClassicalSpace K n)) →
    ∀ S : Set (Place K), S.Finite →
    ∀ a : ∀ i, Place K → Ix.{a} (d i) → ℂ,
    (∀ i v, v ∉ S → (functions (π i)).hecke v (a i v)) →
    ∀ c : I → ℂ, (∀ v ∉ S, ∀ m : ℕ, 0 < m →
      ∑ i, c i * ∑ j, a i v j ^ m = 0) →
      ∀ i, c i = 0

theorem independent (p : Z.Laws) (h : separated.{u}) :
    HeckeIndependence (chosen p) := h

theorem recognize (p : Z.Laws) (X : ClassicalSpace K n)
    (h : (chosen p).centralUnit (K:=K) (n:=n) X) : OnUnitarySpectrum X := by
  obtain ⟨C,hc,harch,hfin⟩ := h
  exact unitary_test p X C hc harch hfin

theorem read_arch (p : Z.Laws) (X : ClassicalSpace K n) (h : OnUnitarySpectrum X)
    (s : Emb K) (w : ℂˣ) :
    total (((classical p).realizations.all K n).arch X s) w =
      (Z.parameters X h s).trace w :=
  ((Z.extend.parameters X s).sum w).trans (p.restrict X h s w)

theorem local_copy (p : Z.Laws) (X : ClassicalSpace K n) (v : Place K) :
    occursAt (functions X) v (((classical p).realizations.all K n).space X v) :=
  ⟨((classical p).realizations.all K n).simple X v,
    (chosen p).cusps.copies (n:=n) (K:=K) X v⟩

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
