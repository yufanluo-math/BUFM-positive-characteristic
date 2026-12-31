import CoreBatch10926
import CoreBatch16110
import CoreBatch10906
import CoreBatch10009
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension


-- RedIJoint
section




/-! # Smoothness reduces stability to the individual finite places -/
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
variable {D : Type u} {X : Space D K n}

open Jacquet Jacquet.UnitaryForm
open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice
open SinglePlace.Induction.CMNorm
namespace WhittakerProof
open BUFM.Jacquet.Whittaker

theorem almost_hyp (g : FiniteGL K n) :
    ∀ᶠ v in cofinite, projection v n g ∈ (panel v).hyp (Ix.{u} n) := by
  have he (h : FiniteGL K n) : ∀ᶠ v in cofinite,
      BUFM.Isobaric.Chamber.integral (panel v) (projection v n h) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ almost (h.val i j)
  filter_upwards [he g,he g⁻¹] with v hv hv'
  apply BUFM.Isobaric.Chamber.hyp_iff.mpr
  rw [← map_inv]
  exact ⟨hv,hv'⟩

theorem preserved (ha : X.Admissible) (M : Submodule (ULift.{u} ℂ) X.functions)
    (hm : ∀ v, Preserved (X.localAt v) M) : Preserved X.action M := by
  intro g x hx
  obtain ⟨L,hL⟩ := ha.smooth x
  have he : ∀ᶠ v in cofinite, projection v n g ∈ L.group v := by
    filter_upwards [L.outside,almost_hyp g] with v hv he
    rwa [hv]
  suffices ∀ S : Finset (Place K), ∀ b : FiniteGL K n,
      (∀ v ∉ S, projection v n b ∈ L.group v) → X.action b x ∈ M by
    let t := eventually_cofinite.mp he
    exact this t.toFinset g fun v hv ↦ by
      by_contra hn
      exact hv (t.mem_toFinset.mpr hn)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro b hb
    have he : b ∈ L.product := Subgroup.mem_iInf.mpr fun v ↦ hb v (by simp)
    rwa [hL b he]
  | @insert v S hv ih =>
    intro b hb
    let z := projection v n b
    let c := onePlace v n z
    have hc : ∀ w ∉ S, projection w n (c⁻¹ * b) ∈ L.group w := by
      intro w hw
      rw [map_mul,map_inv]
      rcases eq_or_ne w v with rfl | hw'
      · rw [show projection w n c = projection w n b from projection_slot w z,
          inv_mul_cancel]
        exact (L.group w).one_mem
      rw [show projection w n c = 1 from Units.ext (atOnePlace_ne hw' z.val),inv_one,one_mul]
      exact hb w (by simp [hw,hw'])
    have ht := hm v z _ (ih _ hc)
    change X.action c (X.action (c⁻¹ * b) x) ∈ M at ht
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at ht

def arch (a : X.Archimedean) : Set (Module.End (ULift.{u} ℂ) X.functions) :=
  Set.range a.compact ∪ a.operators

theorem centralizes (a : X.Archimedean) : Centralizes (arch a) X.localAt := by
  rintro T (⟨k,rfl⟩ | hT) v g y
  · exact (a.commute _ _ _).symm
  · exact a.differential T hT _ y

theorem joint (a : X.Archimedean) : Joint (arch a) X.localAt :=
  fun M hm ht ↦ a.joint M (preserved a.finite M hm)
    (fun k ↦ ht _ (Or.inl ⟨k,rfl⟩)) (fun T hh ↦ ht T (Or.inr hh))

end WhittakerProof
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIFinite
section


/-! # Reduction to multiplicity one at individual finite places -/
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
variable {D : Type u} {X : Space D K n}

open Jacquet Jacquet.UnitaryForm
open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice
open SinglePlace.Induction.CMNorm
namespace WhittakerProof
open BUFM.Jacquet.Whittaker

/-- The unipotent transformation law, for the nontrivial character at v
induced by the trace character of the adèles. -/
def transforms (v : Place K) {E : Type u} [AddCommGroup E] [Module (ULift.{u} ℂ) E]
    (r : LocalGL n v →* Module.End (ULift.{u} ℂ) E) (f : E →ₗ[ULift.{u} ℂ] ULift.{u} ℂ) :=
  ∀ g : LocalGL n v, (∀ i j, j < i → g.val i j = 0) → (∀ i, g.val i i = 1) →
    ∀ x, f (r g x) = (psiAt v (Multiplicative.ofAdd (firstSuperdiagonal g.val))).val * f x

/-- Local uniqueness on an irreducible smooth GL representation. -/
def FiniteUniqueness.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {m : ℕ}, 1 < m →
    ∀ (v : Place F) (U : LocalSpace (panel v) (Ix.{a} m)), U.simple →
    ∀ (f h : U.space →ₗ[ULift.{a} ℂ] ULift.{a} ℂ),
      transforms v U.r f → transforms v U.r h → h ≠ 0 → ∃ c : ULift.{a} ℂ, f = c • h

def tests (X : Space D K n) (v : Place K) :
    Set (X.functions →ₗ[ULift.{u} ℂ] ULift.{u} ℂ) := {f | transforms v (X.localAt v) f}

theorem functorial (X : Space D K n) : Functorial X.localAt (tests X) := by
  intro v T ht f hf g hg hd x
  rw [LinearMap.comp_apply, ht]
  exact hf g hg hd _

theorem local_uniqueness (U : FiniteUniqueness.{u}) (hn : 1 < n) (ha : X.Admissible) :
    UniqueOnSimple X.localAt (tests X) := by
  intro v M hM f hf k hk y hy z hz
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  let Y : LocalSpace (panel v) (Ix.{u} n) :=
    {space := M, module := M.module, r := hM.2.1.subaction}
  have hs : Y.simple := by
    refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hM.1,?_,Jacquet.irreducible_factor hM⟩
    intro w
    obtain ⟨N,hN⟩ := ha.at_place v w.val
    exact ⟨N,fun g hg ↦ Subtype.ext (hN g hg)⟩
  let p := f.comp M.subtype
  let q := k.comp M.subtype
  have hp : transforms v Y.r p := fun g hg hd w ↦ hf g hg hd w.val
  have hq : transforms v Y.r q := fun g hg hd w ↦ hk g hg hd w.val
  change p ⟨z,hz⟩ * q ⟨y,hy⟩ = q ⟨z,hz⟩ * p ⟨y,hy⟩
  by_cases hq₀ : q = 0
  · simp [hq₀]
  obtain ⟨c,hc⟩ := U hn v Y hs p q hp hq hq₀
  rw [hc,LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc, mul_left_comm c]

theorem simple_arch (U : FiniteUniqueness.{u}) (hn : 1 < n) (a : X.Archimedean)
    {f : X.functions →ₗ[ULift.{u} ℂ] ULift.{u} ℂ} (hf : ∀ v, f ∈ tests X v) (he : f ≠ 0) :
    SimpleQuotient (arch a) (kernel (tests X)) := by
  obtain ⟨_,hx,hp⟩ := exists_pure a.simple a.finite
  exact simple_kernel (separate X) (centralizes a) (joint a) (functorial X)
    (local_uniqueness U hn a.finite) hp hx hf he

end WhittakerProof
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIBSplit
section



/-! # Algebraic averaging and compact complete reducibility -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
open MeasureTheory
variable {V H : Type u} [AddCommGroup V] [Module C.{u} V]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    {A : Subalgebra C.{u} (Module.End C.{u} V)} {x : V} {M D E : Submodule C.{u} V}
    {r c : H →* Module.End C.{u} V}


open BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity

/-- Averaging the conjugacy orbit of a linear operator preserves its values
on any invariant subspace where it already intertwines the action. -/
theorem invariant_average (hb : Bounded r) (a : Module.End C.{u} V) :
    ∃ T : Module.End C.{u} V, Centralizes r T ∧
    (∀ x y, (∀ k, a (r k x) = r k y) → T x = y) ∧
    (∀ E : Submodule C.{u} V, Preserved r E → (∀ x, a x ∈ E) → ∀ x, T x ∈ E) ∧
    (∀ b : Module.End C.{u} V, Centralizes r b → (∀ x, a (b x) = b (a x)) →
      ∀ x, T (b x) = b (T x)) := by
  letI := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let L : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Set.univ,isCompact_univ⟩,by rw [interior_univ];exact Set.univ_nonempty⟩
  let μ := Measure.haarMeasure L
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀:=L)⟩
  letI : μ.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _
  obtain ⟨T,hT⟩ := average_exists μ hb a
  refine ⟨T, average_commute hT, ?_, ?_, ?_⟩
  · intro x y he
    apply dual_eq
    intro ℓ
    rw [hT]
    have e (k : H) : adjoint r a k x = y := by
      simp only [adjoint,Module.End.mul_apply,he]
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    simp [e]
  · intro E hE he x
    exact Mean.mem (hb.conjugate a x) (hT x) (fun k ↦ hE k _ (he _))
  intro b hc he
  exact average_other hT he (fun k x ↦ (hc k x).symm)

theorem compact_complement (hb : Bounded r) (hM : Preserved r M) :
    ∃ P : Module.End C.{u} V, Centralizes r P ∧ (∀ x, P x ∈ M) ∧ ∀ x ∈ M, P x = x := by
  obtain ⟨a,ha⟩ := (LinearMap.id (R:=C.{u}) (M:=M)).exists_extend
  obtain ⟨T,hT,he,hm,_⟩ := invariant_average hb (M.subtype.comp a)
  refine ⟨T,hT,hm _ hM (fun x ↦ (a x).prop),?_⟩
  intro x hx
  apply he
  intro k
  exact congrArg Subtype.val (DFunLike.congr_fun ha ⟨_,hM k _ hx⟩)

def compactSimple (r : H →* Module.End C.{u} V) : Set V :=
  {x | ∃ D, SimplePart r D ∧ FiniteDimensional C.{u} D ∧ x ∈ D}

theorem span_compactSimple (hb : Bounded r)
    (hf : ∀ x : V, FiniteDimensional C.{u} ↥(translates r (Submodule.span C.{u} {x}))) :
    Submodule.span C.{u} (compactSimple r) = ⊤ := by
  let W := Submodule.span C.{u} (compactSimple r)
  have hw : Preserved r W := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D,hD,hf',hd⟩ := hy
      exact Submodule.subset_span ⟨D,hD,hf',hD.2.1 k y hd⟩
    | zero => rw [map_zero];exact W.zero_mem
    | add y z _ _ h g => rw [map_add];exact W.add_mem h g
    | smul c y _ h => rw [map_smul];exact W.smul_mem c h
  obtain ⟨P,hp,hP,he⟩ := compact_complement hb hw
  have hk : Preserved r (LinearMap.ker P) := by
    intro k x hx
    rw [LinearMap.mem_ker,hp,show P x = 0 from hx,map_zero]
  apply top_unique
  intro x _
  by_contra hx
  let y := x-P x
  have hy : y ≠ 0 := fun e ↦ hx ((show x = P x from sub_eq_zero.mp e).symm ▸ hP x)
  have hy' : y ∈ LinearMap.ker P := by unfold y;rw [LinearMap.mem_ker,map_sub,he _ (hP _),sub_self]
  let U := translates r (Submodule.span C.{u} {y})
  have hU : U ≠ ⊥ := by
    intro e
    have hm : y ∈ U := le_translates _ _ (Submodule.subset_span (Set.mem_singleton _))
    rw [e,Submodule.mem_bot] at hm
    exact hy hm
  have hu : U ≤ LinearMap.ker P := translates_le hk ((Submodule.span_singleton_le_iff_mem _ _).mpr hy')
  obtain ⟨D,hd,hD,hf'⟩ := inside r hU (hf y) (translates_preserved _ _)
  obtain ⟨z,hz,hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD.1
  have hz' : z ∈ W := Submodule.subset_span ⟨D,hD,hf',hz⟩
  exact hz₀ ((he _ hz').symm.trans (hu (hd hz)))

end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedIBControl
section


/-! # Compact admission transferred to one commuting factor -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
open MeasureTheory
variable {V H : Type u} [AddCommGroup V] [Module C.{u} V]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    {A : Subalgebra C.{u} (Module.End C.{u} V)} {x : V} {M D E : Submodule C.{u} V}
    {r c : H →* Module.End C.{u} V}


open BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity

def Controlled (A : Subalgebra C.{u} (Module.End C.{u} V))
    (c : H →* Module.End C.{u} V) (x : V) : Prop :=
  ∃ Z : Submodule C.{u} V, FiniteDimensional C.{u} Z ∧
    ∀ T : Module.End C.{u} V, Centralizes c T →
    (∀ b : Module.End C.{u} V, Commutes A b → Centralizes c b → ∀ z, T (b z) = b (T z)) →
      T x ∈ Z

theorem control_all (hb : Bounded c)
    (hf : ∀ x : V, FiniteDimensional C.{u} ↥(translates c (Submodule.span C.{u} {x})))
    (he : ∀ D, SimplePart c D → FiniteDimensional C.{u} D → Detected A c D) :
    ∀ x, Controlled A c x := by
  intro x
  have hx : x ∈ Submodule.span C.{u} (compactSimple c) := by
    rw [span_compactSimple hb hf]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D,hD,hd,hy'⟩ := hy
    obtain ⟨Z,hZ,h⟩ := he _ hD hd
    exact ⟨Z,hZ,fun T ht ht' ↦ h T ht ht' _ hy'⟩
  | zero => exact ⟨⊥,inferInstance,fun T _ _ ↦ (Submodule.mem_bot _).mpr (map_zero T)⟩
  | add y z _ _ h g =>
    obtain ⟨Y,hY,hy⟩ := h
    obtain ⟨Z,hZ,hz⟩ := g
    exact ⟨Y ⊔ Z,inferInstance,fun T ht hc ↦ Submodule.mem_sup.mpr ⟨_,hy T ht hc,_,hz T ht hc,
      (map_add _ _ _).symm⟩⟩
  | smul a y _ h =>
    obtain ⟨Y,hY,hy⟩ := h
    exact ⟨Y,hY,fun T ht hc ↦ by rw [map_smul];exact Y.smul_mem _ (hy T ht hc)⟩

theorem Controlled.local_bound (h : Controlled A c x) (hb : Bounded r) (hs : Splits A c r) :
    ∃ Z : Submodule C.{u} V, FiniteDimensional C.{u} Z ∧
      ∀ a ∈ A, ∀ y, (∀ k, a (r k x) = r k y) → y ∈ Z := by
  obtain ⟨Z,hZ,hz⟩ := h
  refine ⟨Z,hZ,fun a ha y hy ↦ ?_⟩
  obtain ⟨P,hp,he,_,hc⟩ := invariant_average hb a
  have hu (b : Module.End C.{u} V) (h : Commutes A b) :
      ∀ z, P (b z) = b (P z) :=
    hc b (fun g z ↦ h _ (hs.1 g) z) (fun z ↦ (h _ ha z).symm)
  have hP : Centralizes c P := by
    intro k z
    obtain ⟨b,hc,hk⟩ := hs.2 k
    rw [hk,hk,hp,hu b hc]
  rw [← he x y hy]
  exact hz P hP fun b h _ ↦ hu b h

end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedIBTypes
section



/-! # Compact admissibility transferred to one commuting factor -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
open MeasureTheory
variable {V H : Type u} [AddCommGroup V] [Module C.{u} V]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    {A : Subalgebra C.{u} (Module.End C.{u} V)} {x : V} {M D E : Submodule C.{u} V}
    {r c : H →* Module.End C.{u} V}


open BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity

variable {J W : Type u} [Group J] [AddCommGroup W] [Module C.{u} W]

theorem local_finiteMultiplicity [IsAlgClosed C.{u}]
    (hD : Simple A D)
    (hc : ∀ x : V, Controlled A c x) (hb : Bounded r) (hs : Splits A c r)
    (j : W →ₗ[C.{u}] V) (hj : Function.Injective j) (hd : ∀ w, j w ∈ D)
    (σ : J →* Module.End C.{u} W)
    (hp : ∀ k, ∃ g, ∀ y : W, r k (j y) = j (σ g y))
    (ha : ∀ g, ∃ b ∈ A, ∀ y : W, b (j y) = j (σ g y))
    (E : Submodule C.{u} W) (hE : SimplePart σ E) (hf : FiniteDimensional C.{u} E) :
    finiteMultiplicity hE.2.1 ⊤ := by
  obtain ⟨y,hy,hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE.1
  let w : E := ⟨y,hy⟩
  let i : E →ₗ[C.{u}] V := j.comp E.subtype
  have hn : i w ≠ 0 := fun he ↦ hy₀ (hj (he.trans j.map_zero.symm))
  let L : Submodule C.{u} (E →ₗ[C.{u}] W) := homs hE.2.1 ⊤
  let ρ := part hE.2.1
  have hr (j : J) : ∃ b ∈ A, ∀ z : E, b (i z) = i (ρ j z) := by
    obtain ⟨b,hb,he⟩ := ha j
    exact ⟨b,hb,fun z ↦ he z.val⟩
  obtain ⟨Z,hZ,hz⟩ := (hc (i w)).local_bound hb hs
  let F : L →ₗ[C.{u}] V := j.comp ((ev w).comp L.subtype)
  have hF : ∀ f : L, F f ∈ Z := by
    intro f
    obtain ⟨a,h,a'⟩ := interpolate_on_type hD (simple_part hE) i hr hn (hd _)
      (j.comp f.val) (fun z ↦ hd (f.val z))
    apply hz a h
    intro k
    obtain ⟨g,he⟩ := hp k
    change a (r k (j w.val)) = r k (j (f.val w))
    rw [he w.val]
    exact (a' (ρ g w)).trans ((congrArg j (f.prop.1 g w)).trans (he _).symm)
  have hI : Function.Injective F := by
    intro f g e
    have hw : (f-g).val w ∈ (⊥ : Submodule C.{u} W) := by
      rw [Submodule.mem_bot]
      exact sub_eq_zero.mpr (hj e)
    have h' : Preserved σ (⊥ : Submodule C.{u} W) := by
      intro k x hx
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx,map_zero]
    have e' := whole_type hE h' (z:=w) hy₀ (f-g).prop hw
    apply sub_eq_zero.mp
    apply Subtype.ext
    exact LinearMap.ext fun z ↦ (Submodule.mem_bot _).mp (e'.2 z)
  exact FiniteDimensional.of_injective (V₂:=Z) (F.codRestrict Z hF)
    (fun _ _ h ↦ hI (congrArg (fun z : Z ↦ z.val) h))

end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedICIntegration
section







/-! # Separating closed subspaces and scalar integrals for compact group actions -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

scoped instance liftedNorm : NontriviallyNormedField C.{u} where
  dist_eq x y := dist_eq_norm_sub x.down y.down
  norm_mul x y := norm_mul x.down y.down
  non_trivial := ⟨ULift.up (2:ℂ),by change 1 < ‖(2:ℂ)‖;norm_num⟩

scoped instance liftSpace (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedSpace C.{u} E where
  norm_smul_le a x := norm_smul_le a.down x

open MeasureTheory
open scoped ComplexConjugate
variable {H V E : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [CompactSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [AddCommGroup V] [Module C.{u} V]
    {r : H →* Module.End C.{u} E} {ρ : H →* Module.End C.{u} V}

structure Motion (r : H →* Module.End C.{u} E) : Prop where
  strong : ∀ x, Continuous (fun k ↦ r k x)
  isometry : ∀ k x, ‖r k x‖ = ‖x‖

def Motion.linear (h : Motion r) (k : H) : E →L[ℂ] E :=
  ((r k).restrictScalars ℂ).mkContinuous 1 fun x ↦ by
    change ‖r k x‖ ≤ _
    rw [h.isometry,one_mul]

theorem separate {N : Submodule C.{u} E} (hn : IsClosed (N : Set E))
    {x : E} (hx : x ∉ N) :
    ∃ f : E →L[ℂ] ℂ, (∀ y ∈ N, f y = 0) ∧ f x ≠ 0 := by
  let U := N.restrictScalars ℂ
  letI : IsClosed (U : Set E) := hn
  let q : E →L[ℂ] E ⧸ U := U.mkQ.mkContinuous 1 fun y ↦ by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le _ _
  have hx' : q x ≠ 0 := fun e ↦ hx ((Submodule.Quotient.mk_eq_zero U).mp e)
  obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ _ hx'
  refine ⟨f.comp q,fun y hy ↦ ?_,?_⟩
  · change f (q y) = 0
    rw [show q y = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hy,map_zero]
  change f (q x) ≠ 0
  rw [hf]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx')

variable [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]

theorem in_closed {N : Submodule C.{u} E} (hn : IsClosed (N : Set E))
    {f : H → E} (hf : Integrable f μ) (he : ∀ k, f k ∈ N) : (∫ k, f k ∂μ) ∈ N := by
  by_contra h
  obtain ⟨ℓ,hℓ,hh⟩ := separate hn h
  apply hh
  rw [← ℓ.integral_comp_comm hf]
  simp only [hℓ _ (he _),integral_zero]

theorem integral_norm_positive [μ.IsOpenPosMeasure] {f : H → ℂ} (hf : Continuous f)
    (he : f 1 ≠ 0) : (∫ k, conj (f k) * f k ∂μ) ≠ 0 := by
  have hh : 0 < ∫ k, ‖f k‖ ^ 2 ∂μ :=
    (hf.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (.of_compactSpace _) (fun _ ↦ sq_nonneg _) (x:=1)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))
  simp_rw [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hh.ne'

theorem ave_bound {f : H → E} {b : ℝ} (h : ∀ k, ‖f k‖ ≤ b) :
    ‖∫ k, f k ∂μ‖ ≤ b := by
  simpa using norm_integral_le_of_norm_le_const (μ:=μ) (f:=f) (Filter.Eventually.of_forall h)

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICPaired
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false


open MeasureTheory
open scoped ComplexConjugate
variable {H V E : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [CompactSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [AddCommGroup V] [Module C.{u} V]
    {r : H →* Module.End C.{u} E} {ρ : H →* Module.End C.{u} V}

variable [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]

def pairing (r : H →* Module.End C.{u} E) (f : E →L[ℂ] ℂ) (x y : E) (k : H) : ℂ :=
  conj (f (r k⁻¹ x)) * f (r k⁻¹ y)

theorem pair_int (h : Motion r) (f : E →L[ℂ] ℂ) (x y : E) :
    Integrable (pairing r f x y) μ :=
  (((f.continuous.comp ((h.strong x).comp continuous_inv)).star).mul
    (f.continuous.comp ((h.strong y).comp continuous_inv))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

def averageDual (μ : Measure H) [IsProbabilityMeasure μ]
    (h : Motion r) (f : E →L[ℂ] ℂ) (x : E) : E →L[ℂ] ℂ := by
  let a : E →ₗ[ℂ] ℂ :=
    { toFun y := ∫ k, pairing r f x y k ∂μ
      map_add' := by
        intro y z
        rw [← integral_add (pair_int h f x y) (pair_int h f x z)]
        simp only [pairing,map_add,mul_add]
      map_smul' := by
        intro c y
        change (∫ k, pairing r f x (c • y) k ∂μ) = c • (∫ k, pairing r f x y k ∂μ)
        rw [← integral_smul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k ↦ by
          dsimp only [pairing]
          rw [show r k⁻¹ (c • y) = c • r k⁻¹ y from map_smul (h.linear k⁻¹) c y,
            map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  apply a.mkContinuous (‖f‖ * ‖x‖ * ‖f‖)
  intro y
  change ‖∫ k, pairing r f x y k ∂μ‖ ≤ _
  suffices hh : ∀ k, ‖pairing r f x y k‖ ≤ ‖f‖ * ‖x‖ * ‖f‖ * ‖y‖ by
    simpa using norm_integral_le_of_norm_le_const (μ:=μ) (f:=pairing r f x y) (Filter.Eventually.of_forall hh)
  intro k
  unfold pairing
  rw [norm_mul,RCLike.norm_conj,mul_assoc (‖f‖ * ‖x‖)]
  exact mul_le_mul (by simpa [h.isometry] using f.le_opNorm (r k⁻¹ x))
    (by simpa [h.isometry] using f.le_opNorm (r k⁻¹ y))
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem averageDual_symmetry [μ.IsMulLeftInvariant]
    (h : Motion r) (f : E →L[ℂ] ℂ) (x : E) (g : H) :
    averageDual μ h f x (r g⁻¹ x) = conj (averageDual μ h f x (r g x)) := by
  change (∫ k, pairing r f x (r g⁻¹ x) k ∂μ) = conj (∫ k, pairing r f x (r g x) k ∂μ)
  rw [← integral_mul_left_eq_self (pairing r f x (r g x)) g,← integral_conj]
  apply integral_congr_ae
  filter_upwards with k
  simp only [pairing,_root_.mul_inv_rev,map_mul,Module.End.mul_apply,starRingEnd_self_apply]
  rw [← Module.End.mul_apply (r g⁻¹),← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,mul_comm]

theorem averageDual_nonzero [μ.IsOpenPosMeasure] (h : Motion r)
    (f : E →L[ℂ] ℂ) (x : E) (hf : f x ≠ 0) : averageDual μ h f x x ≠ 0 := by
  change (∫ k, pairing r f x x k ∂μ) ≠ 0
  apply integral_norm_positive (μ:=μ) (f.continuous.comp ((h.strong x).comp continuous_inv))
  simpa using hf

theorem averageDual_vanish {N : Submodule C.{u} E} (hN : Preserved r N)
    (h : Motion r) (f : E →L[ℂ] ℂ) (hf : ∀ y ∈ N, f y = 0)
    (x y : E) (hy : y ∈ N) : averageDual μ h f x y = 0 := by
  change (∫ k, pairing r f x y k ∂μ) = 0
  simp only [pairing,hf _ (hN _ _ hy),mul_zero,integral_zero]

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICProject
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false


open MeasureTheory
open scoped ComplexConjugate
variable {H V E : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [CompactSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [AddCommGroup V] [Module C.{u} V]
    {r : H →* Module.End C.{u} E} {ρ : H →* Module.End C.{u} V}

variable [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]

def weight (r : H →* Module.End C.{u} E) (f : E →L[ℂ] ℂ) (x y : E) (k : H) : E :=
  f (r k⁻¹ x) • r k y

theorem weight_int (h : Motion r) (f : E →L[ℂ] ℂ) (x y : E) :
    Integrable (weight r f x y) μ :=
  ((f.continuous.comp ((h.strong x).comp continuous_inv)).smul
    (h.strong y)).integrable_of_hasCompactSupport (.of_compactSpace _)

def testWeight (μ : Measure H) (r : H →* Module.End C.{u} E)
    (f : E →L[ℂ] ℂ) (x y : E) : E := ∫ k, weight r f x y k ∂μ

theorem weight_bound (h : Motion r) (f : E →L[ℂ] ℂ) (x y : E) :
    ‖testWeight μ r f x y‖ ≤ ‖f‖ * ‖x‖ * ‖y‖ := by
  refine ave_bound (f:=weight r f x y) (μ:=μ) ?_
  intro k
  unfold weight
  rw [norm_smul,h.isometry]
  exact mul_le_mul_of_nonneg_right (by simpa [h.isometry] using f.le_opNorm (r k⁻¹ x))
    (norm_nonneg _)

def testFirst (μ : Measure H) [IsProbabilityMeasure μ] (h : Motion r)
    (f : E →L[ℂ] ℂ) (y : E) : E →L[C.{u}] E := by
  let a : E →ₗ[C.{u}] E :=
    { toFun x := testWeight μ r f x y
      map_add' := by
        intro x z
        unfold testWeight
        rw [← integral_add (weight_int h f x y) (weight_int h f z y)]
        simp only [weight,map_add,add_smul]
      map_smul' := by
        intro c x
        change (∫ k, weight r f (c • x) y k ∂μ) = c.down • (∫ k, weight r f x y k ∂μ)
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards with k
        unfold weight
        rw [map_smul,show c • r k⁻¹ x = c.down • r k⁻¹ x from rfl,
          map_smul,smul_eq_mul,mul_smul] }
  exact a.mkContinuous (‖f‖ * ‖y‖) fun x ↦ by
    rw [mul_right_comm]
    exact weight_bound h _ _ _ (μ:=μ)

def testSecond (μ : Measure H) [IsProbabilityMeasure μ] (h : Motion r)
    (f : E →L[ℂ] ℂ) (x : E) : E →L[C.{u}] E := by
  let a : E →ₗ[C.{u}] E :=
    { toFun y := testWeight μ r f x y
      map_add' := by
        intro y z
        unfold testWeight
        rw [← integral_add (weight_int h f x y) (weight_int h f x z)]
        simp only [weight,map_add,smul_add]
      map_smul' := by
        intro c y
        change (∫ k, weight r f x (c • y) k ∂μ) = c.down • (∫ k, weight r f x y k ∂μ)
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards with k
        unfold weight
        rw [map_smul,show c • r k y = c.down • r k y from rfl,smul_comm] }
  exact a.mkContinuous (‖f‖ * ‖x‖) fun y ↦ weight_bound h _ _ _ (μ:=μ)

theorem test_commutes [μ.IsMulLeftInvariant] (h : Motion r)
    (f : E →L[ℂ] ℂ) (x y : E) (g : H) :
    testWeight μ r f (r g x) y = r g (testWeight μ r f x y) := by
  change (∫ k, weight r f (r g x) y k ∂μ) = h.linear g (∫ k, weight r f x y k ∂μ)
  rw [← (h.linear g).integral_comp_comm (weight_int h f x y),
    ← integral_mul_left_eq_self (weight r f (r g x) y) g]
  apply integral_congr_ae
  filter_upwards with k
  simp only [weight,_root_.mul_inv_rev,map_mul,Module.End.mul_apply,map_smul]
  rw [← Module.End.mul_apply (r g⁻¹),← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  rfl

theorem test_nonzero [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant] (h : Motion r)
    (f : E →L[ℂ] ℂ) (x : E) (hf : f x ≠ 0) :
    let L := averageDual μ h f x
    L (testWeight μ r L x x) ≠ 0 := by
  let L := averageDual μ h f x
  change L (∫ k, weight r L x x k ∂μ) ≠ 0
  rw [← L.integral_comp_comm (weight_int h L x x)]
  have he (k : H) : L (weight r L x x k) = conj (L (r k x)) * L (r k x) := by
    rw [weight,map_smul,smul_eq_mul]
    exact congrArg (· * L (r k x)) (averageDual_symmetry h f x k)
  simp_rw [he]
  apply integral_norm_positive (μ:=μ) (f:=fun k ↦ L (r k x)) (L.continuous.comp (h.strong x))
  rw [map_one,Module.End.one_apply]
  exact averageDual_nonzero h f x hf

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICCore
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false


open MeasureTheory
open scoped ComplexConjugate
variable {H V E : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [CompactSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [AddCommGroup V] [Module C.{u} V]
    {r : H →* Module.End C.{u} E} {ρ : H →* Module.End C.{u} V}

variable [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]

open BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity
variable {i : V →ₗ[C.{u}] E}

structure Core (r : H →* Module.End C.{u} E)
    (ρ : H →* Module.End C.{u} V) (i : V →ₗ[C.{u}] E) : Prop extends Motion r where
  injective : Function.Injective i
  dense : DenseRange i
  equivariant : ∀ k y, i (ρ k y) = r k (i y)
  finite : ∀ y : V, FiniteDimensional C.{u} ↥(translates ρ (Submodule.span C.{u} {y}))
  types : ∀ D : Submodule C.{u} V, ∀ hD : SimplePart ρ D,
    FiniteDimensional C.{u} D → finiteMultiplicity hD.2.1 ⊤

theorem Core.bounded (h : Core r ρ i) : Bounded ρ := by
  intro y
  let D := translates ρ (Submodule.span C.{u} {y})
  haveI : FiniteDimensional C.{u} D := h.finite y
  have hy : y ∈ D := le_translates _ _ (Submodule.subset_span (Set.mem_singleton _))
  let z : H → D := fun k ↦ ⟨_,translates_preserved _ _ k y hy⟩
  refine ⟨⟨D,inferInstance,fun k ↦ (z k).prop⟩,fun ℓ ↦ ?_⟩
  let F : (E →L[ℂ] ℂ) → Module.Dual C.{u} D := fun f ↦
    { toFun x := ULift.up (f (i x.val))
      map_add' := fun x y ↦ by change ULift.up (f (i (x.val + y.val))) = _;rw [map_add,map_add];rfl
      map_smul' := fun c x ↦ by
        change ULift.up (f (i (c • x.val))) = _
        rw [map_smul,show c • i x.val = c.down • i x.val from rfl,map_smul]
        rfl }
  have hs (x : D) (he : ∀ f, F f x = 0) : x = 0 := by
    apply Subtype.ext
    apply h.injective
    by_contra! hn
    erw [map_zero] at hn
    obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ _ hn
    exact (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
      (hf.symm.trans (congrArg ULift.down (he f)))
  have hc (f) : Continuous fun k ↦ (F f (z k)).down := by
    change Continuous fun k ↦ f (i (ρ k y))
    simp_rw [h.equivariant]
    exact f.continuous.comp (h.strong _)
  exact all_coefficients z F hs hc (ℓ.comp D.subtype)

theorem Core.finite_test (h : Core r ρ i) (x : V) :
    ∃ Z : Submodule C.{u} E, FiniteDimensional C.{u} Z ∧ Z ≤ LinearMap.range i ∧
    ∀ P : Module.End C.{u} E, Centralizes r P →
      (∀ y, P (i y) ∈ LinearMap.range i) → P (i x) ∈ Z := by
  have hx : x ∈ Submodule.span C.{u} (compactSimple ρ) := by
    rw [span_compactSimple h.bounded h.finite]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D,hD,hf,hd⟩ := hy
    let L := homs hD.2.1 ⊤
    haveI : FiniteDimensional C.{u} L := h.types _ hD hf
    let w : D := ⟨y,hd⟩
    let Z := L.map (i.comp (ev w))
    refine ⟨Z,inferInstance,?_,?_⟩
    · rintro _ ⟨f,_,rfl⟩
      exact ⟨f w,rfl⟩
    intro P hp hP
    let j := LinearEquiv.ofInjective i h.injective
    let a := (P.comp (i.comp D.subtype)).codRestrict (LinearMap.range i) (fun z ↦ hP z.val)
    let T := j.symm.toLinearMap.comp a
    have he (z : D) : i (T z) = P (i z.val) := congrArg Subtype.val (j.apply_symm_apply (a z))
    refine ⟨T,⟨fun k z ↦ ?_,fun _ ↦ Submodule.mem_top⟩,he w⟩
    apply h.injective
    rw [he,h.equivariant,h.equivariant,he,hp]
  | zero =>
    refine ⟨⊥,inferInstance,bot_le,fun P _ _ ↦ ?_⟩
    rw [map_zero,map_zero,Submodule.mem_bot]
  | add y z _ _ hy hz =>
    obtain ⟨Y,hY,ey,gy⟩ := hy
    obtain ⟨Z,hZ,ez,gz⟩ := hz
    refine ⟨Y ⊔ Z,inferInstance,sup_le ey ez,fun P hP e ↦ ?_⟩
    rw [map_add,map_add]
    exact Submodule.mem_sup.mpr ⟨_,gy P hP e,_,gz P hP e,rfl⟩
  | smul c y _ hy =>
    obtain ⟨Y,hY,ey,gy⟩ := hy
    refine ⟨Y,hY,ey,fun P hP e ↦ ?_⟩
    rw [map_smul,map_smul]
    exact Y.smul_mem _ (gy P hP e)

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICDetect
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false


open MeasureTheory
open scoped ComplexConjugate
variable {H V E : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [CompactSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [AddCommGroup V] [Module C.{u} V]
    {r : H →* Module.End C.{u} E} {ρ : H →* Module.End C.{u} V}

variable [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]

open BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity
variable {i : V →ₗ[C.{u}] E}

theorem test_stays (h : Motion r) (f : E →L[ℂ] ℂ) (x : E)
    {M : Submodule C.{u} E} (hm : Preserved r M) (hc : IsClosed (M : Set E))
    {y : E} (hy : y ∈ M) : testWeight μ r f x y ∈ M := by
  apply in_closed hc (weight_int h f x y)
  exact fun k ↦ M.smul_mem (ULift.up.{u} (f (r k⁻¹ x))) (hm k _ hy)

theorem Core.test_mem [μ.IsMulLeftInvariant] (h : Core r ρ i)
    (f : E →L[ℂ] ℂ) (x : V) (y : E) : testWeight μ r f (i x) y ∈ LinearMap.range i := by
  obtain ⟨Z,hZ,hz,ht⟩ := h.finite_test x
  apply hz
  refine h.dense.induction_on (p:=fun b ↦ testWeight μ r f (i x) b ∈ Z) y
    ((Z.closed_of_finiteDimensional).preimage (testSecond μ h.toMotion f (i x)).continuous) ?_
  intro b
  refine ht (testFirst μ h.toMotion f (i b)).toLinearMap
    (fun k z ↦ test_commutes h.toMotion f z (i b) k) (fun t ↦ ?_)
  let U := translates ρ (Submodule.span C.{u} {b})
  haveI : FiniteDimensional C.{u} U := h.finite b
  have hb : b ∈ U := le_translates _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hp : Preserved r (U.map i) := by
    rintro k _ ⟨z,hz,rfl⟩
    exact ⟨ρ k z,translates_preserved _ _ k z hz,h.equivariant k z⟩
  have hm := test_stays (μ:=μ) h.toMotion f (i t) hp (U.map i).closed_of_finiteDimensional
    (show i b ∈ U.map i from ⟨b,hb,rfl⟩)
  exact (show U.map i ≤ LinearMap.range i from by rintro _ ⟨z,_,rfl⟩;exact ⟨z,rfl⟩) hm

theorem Core.detection_integral (μ : Measure H) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (h : Core r ρ i)
    {M N : Submodule C.{u} E} (hm : Preserved r M) (hc : IsClosed (M : Set E))
    (hn : Preserved r N) (hd : IsClosed (N : Set E)) (hle : M ⊓ LinearMap.range i ≤ N) :
    M ≤ N := by
  intro x hx
  by_contra he
  obtain ⟨f,hf,he'⟩ := separate hd he
  let L := averageDual μ h.toMotion f x
  have hs : testWeight μ r L x x ∈ N := by
    refine h.dense.induction_on (p:=fun t ↦ testWeight μ r L t x ∈ N) x
      (hd.preimage (testFirst μ h.toMotion L x).continuous) ?_
    exact fun t ↦ hle ⟨test_stays h.toMotion _ _ hm hc hx,h.test_mem _ t x⟩
  exact test_nonzero (μ:=μ) h.toMotion f x he'
    (averageDual_vanish hn h.toMotion f hf x _ hs)

theorem Core.detection (h : Core r ρ i)
    {M N : Submodule C.{u} E} (hm : Preserved r M) (hc : IsClosed (M : Set E))
    (hn : Preserved r N) (hd : IsClosed (N : Set E)) (hle : M ⊓ LinearMap.range i ≤ N) :
    M ≤ N := by
  letI := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let L : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Set.univ,isCompact_univ⟩,by rw [interior_univ];exact Set.univ_nonempty⟩
  let μ := Measure.haarMeasure L
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀:=L)⟩
  letI : μ.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _
  letI : μ.IsOpenPosMeasure := inferInstanceAs (Measure.haarMeasure L).IsOpenPosMeasure
  exact h.detection_integral μ hm hc hn hd hle

theorem Core.finite_vectors (h : Core r ρ i)
    {M : Submodule C.{u} E} (hm : Preserved r M) (hf : FiniteDimensional C.{u} M) :
    M ≤ LinearMap.range i := by
  have hp : Preserved r (M ⊓ LinearMap.range i) := by
    rintro k _ ⟨hy,⟨x,rfl⟩⟩
    exact ⟨hm k _ hy,ρ k x,h.equivariant k x⟩
  haveI : FiniteDimensional C.{u} ↥(M ⊓ LinearMap.range i : Submodule C.{u} E) :=
    Submodule.finiteDimensional_of_le inf_le_left
  exact (h.detection hm M.closed_of_finiteDimensional hp
    (Submodule.closed_of_finiteDimensional _) le_rfl).trans inf_le_right

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICAdmission
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false


open MeasureTheory
open scoped ComplexConjugate
variable {H V E : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [CompactSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [AddCommGroup V] [Module C.{u} V]
    {r : H →* Module.End C.{u} E} {ρ : H →* Module.End C.{u} V}

variable [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]

open BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity
variable {i : V →ₗ[C.{u}] E}

def CompactAdmissible (r : H →* Module.End C.{u} E) : Prop :=
  ∀ D, ∀ hD : SimplePart r D, FiniteDimensional C.{u} D → finiteMultiplicity hD.2.1 ⊤

theorem Core.admissible (h : Core r ρ i) : CompactAdmissible r := by
  intro D hD hf
  have hd : D ≤ LinearMap.range i := h.finite_vectors hD.2.1 hf
  let U := D.comap i
  let b : U →ₗ[C.{u}] D := (i.comp U.subtype).codRestrict _ (fun y ↦ y.prop)
  have hb : Function.Injective b := fun _ _ e ↦ Subtype.ext (h.injective
    (congrArg (fun z : D ↦ z.val) e))
  have hs : Function.Surjective b := by
    intro z
    obtain ⟨x,hx⟩ := hd z.prop
    exact ⟨⟨x,show i x ∈ D from hx.symm ▸ z.prop⟩,Subtype.ext hx⟩
  have hu : SimplePart ρ U := by
    refine ⟨?_,?_,?_⟩
    · intro e
      obtain ⟨z,hz,hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD.1
      obtain ⟨x,hx⟩ := hs ⟨z,hz⟩
      have ex : x.val = 0 := (Submodule.mem_bot _).mp (e.le x.prop)
      apply hz₀
      exact (congrArg (fun z : D ↦ z.val) hx).symm.trans
        ((congrArg i ex).trans (map_zero _))
    · intro k y hy
      change i (ρ k y) ∈ D
      rw [h.equivariant]
      exact hD.2.1 _ _ hy
    intro N hn hp
    have he : N.map i ≤ D := by
      rintro _ ⟨y,hy,rfl⟩
      exact hn hy
    have hi : Preserved r (N.map i) := by
      rintro k _ ⟨y,hy,rfl⟩
      exact ⟨ρ k y,hp k _ hy,h.equivariant _ _⟩
    rcases hD.2.2 _ he hi with e|e
    · left
      apply Submodule.map_injective_of_injective h.injective
      rw [e,Submodule.map_bot]
    right
    apply le_antisymm hn
    intro y hy
    obtain ⟨x,hx,hxy⟩ : i y ∈ N.map i := e.symm ▸ (show i y ∈ D from hy)
    exact h.injective hxy ▸ hx
  haveI : FiniteDimensional C.{u} U := FiniteDimensional.of_injective b hb
  let A := homs hD.2.1 ⊤
  let B := homs hu.2.1 ⊤
  haveI : FiniteDimensional C.{u} B := h.types _ hu inferInstance
  let j := LinearEquiv.ofInjective i h.injective
  have hf' (f : A) : LinearMap.range f.val ≤ LinearMap.range i := by
    apply h.finite_vectors _ (Module.Finite.range _)
    rintro k _ ⟨z,rfl⟩
    exact ⟨_,f.prop.1 k z⟩
  let T (f : A) := j.symm.toLinearMap.comp
    ((f.val.comp b).codRestrict (LinearMap.range i) (fun x ↦ hf' f ⟨b x,rfl⟩))
  have et (f : A) (x : U) : i (T f x) = f.val (b x) :=
    congrArg Subtype.val (j.apply_symm_apply ⟨_,hf' f ⟨b x,rfl⟩⟩)
  have ht (f : A) : T f ∈ B := by
    refine ⟨fun k y ↦ ?_,fun _ ↦ Submodule.mem_top⟩
    apply h.injective
    rw [et,h.equivariant,et,← f.prop.1]
    exact congrArg f.val (Subtype.ext (h.equivariant _ _))
  let F : A →ₗ[C.{u}] B :=
    { toFun f := ⟨T f,ht f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        apply h.injective
        change i (T (f+g) x) = i (T f x + T g x)
        rw [map_add,et,et,et];rfl
      map_smul' := by
        intro c f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        apply h.injective
        change i (T (c • f) x) = i (c • T f x)
        rw [map_smul,et,et];rfl }
  apply FiniteDimensional.of_injective (V₂:=B) F
  intro f g he
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := hs y
  rw [← et,← et]
  exact congrArg (fun a : B ↦ i (a.val z)) he

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICIrreducible
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false


open MeasureTheory
open scoped ComplexConjugate
variable {H V E : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [CompactSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [AddCommGroup V] [Module C.{u} V]
    {r : H →* Module.End C.{u} E} {ρ : H →* Module.End C.{u} V}

variable [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]

open BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity
variable {i : V →ₗ[C.{u}] E}

theorem deriv_closed {M : Submodule C.{u} E} (hc : IsClosed (M : Set E))
    {a : ℝ → E} {b : E} (h : HasDerivAt a b 0) (hm : ∀ t, a t ∈ M) : b ∈ M := by
  refine hc.mem_of_tendsto h.tendsto_slope_zero ?_
  exact Filter.Eventually.of_forall fun t ↦
    (M.restrictScalars ℝ).smul_mem (t⁻¹) (M.sub_mem (hm _) (hm _))

theorem Core.decide (h : Core r ρ i) {M : Submodule C.{u} E}
    (hm : Preserved r M) (hc : IsClosed (M : Set E))
    (he : M.comap i = ⊥ ∨ M.comap i = ⊤) : M = ⊥ ∨ M = ⊤ := by
  rcases he with h₀|h₁
  · left
    apply eq_bot_iff.mpr
    have hb : Preserved r (⊥ : Submodule C.{u} E) := by
      intro k y hy
      rw [Submodule.mem_bot] at hy ⊢
      rw [hy,map_zero]
    refine h.detection hm hc hb (Submodule.closed_of_finiteDimensional _) ?_
    rintro _ ⟨hy,⟨z,rfl⟩⟩
    have hz : z ∈ M.comap i := hy
    rw [h₀,Submodule.mem_bot] at hz
    rw [hz,map_zero,Submodule.mem_bot]
  right
  apply top_unique
  intro x _
  exact h.dense.induction_on (p:=fun z ↦ z ∈ M) x hc (fun y ↦
    show y ∈ M.comap i from by rw [h₁];exact Submodule.mem_top)

variable {G I : Type u} [Group G]

def Irreducible (π : G →* Module.End C.{u} E) : Prop :=
  ∀ M, Preserved π M → IsClosed (M : Set E) → M = ⊥ ∨ M = ⊤

theorem from_derivatives {π : G →* Module.End C.{u} E}
    (a : H →* G) (h : Core (π.comp a) ρ i)
    (b : I → ℝ → G) (d : I → Module.End C.{u} V)
    (hb : ∀ j x, HasDerivAt (fun t ↦ π (b j t) (i x)) (i (d j x)) 0)
    (hj : ∀ M, Preserved ρ M → (∀ j, ∀ x ∈ M, d j x ∈ M) → M = ⊥ ∨ M = ⊤) :
    Irreducible π := by
  intro M hm hc
  apply h.decide (fun k ↦ hm (a k)) hc
  apply hj
  · intro k x hx
    rw [Submodule.mem_comap,h.equivariant]
    exact hm _ _ hx
  intro j x hx
  exact deriv_closed hc (hb j x) fun t ↦ hm (b j t) _ hx

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICTaylor
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false



open BoundedContinuousFunction
open scoped BoundedContinuousFunction
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {G : Type*} [TopologicalSpace G]

theorem quadratic_error {f g d : ℝ → D} {M : ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (h' : ∀ t, HasDerivAt g (d t) t)
    (hm : ∀ t, ‖d t‖ ≤ M) (t : ℝ) :
    ‖f t - f 0 - t • g 0‖ ≤ M * ‖t‖ * ‖t‖ := by
  have he (s : ℝ) : ‖g s - g 0‖ ≤ M * ‖s‖ := by
    simpa only [sub_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ ↦ (h' a).hasDerivWithinAt) (fun a _ ↦ hm a) convex_univ
      (Set.mem_univ (0:ℝ)) (Set.mem_univ s)
  have hf (s : ℝ) : HasDerivAt (fun a ↦ f a - a • g 0) (g s - g 0) s := by
    simpa using (h s).sub ((hasDerivAt_id' s).smul_const (g 0))
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hm 0)
  have hb (s : ℝ) (hs : s ∈ Metric.closedBall 0 ‖t‖) : ‖g s - g 0‖ ≤ M * ‖t‖ :=
    (he s).trans (mul_le_mul_of_nonneg_left (by simpa using hs) hM)
  have h₀ : 0 ∈ Metric.closedBall (0:ℝ) ‖t‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have ht : t ∈ Metric.closedBall (0:ℝ) ‖t‖ := by simp
  simpa only [sub_zero,zero_smul,sub_right_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ ↦ (hf s).hasDerivWithinAt)
      hb (convex_closedBall _ _) h₀ ht

theorem norm_derivative {f : ℝ → G →ᵇ D} {g : G →ᵇ D} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ x, ∃ u v : ℝ → D, u 0 = g x ∧
      (∀ t, HasDerivAt (fun s ↦ f s x) (u t) t) ∧
      (∀ t, HasDerivAt u (v t) t) ∧ (∀ t, ‖v t‖ ≤ M)) :
    HasDerivAt f g 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun t : ℝ ↦ M * ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_norm : Continuous fun t : ℝ ↦ M * ‖t‖).tendsto 0)
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with t ht'
  rw [zero_add,BoundedContinuousFunction.norm_le (by positivity)]
  intro x
  obtain ⟨u,v,hu,hf,hg,hv⟩ := h x
  change ‖f t x - f 0 x - t • g x‖ ≤ c * ‖t‖
  rw [← hu]
  exact (quadratic_error hf hg hv t).trans (mul_le_mul_of_nonneg_right (le_of_lt ht') (norm_nonneg _))

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICBounded
section



/-! # Closing a dense infinitesimal realization in bounded functions -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false



open scoped BoundedContinuousFunction
variable {G H V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [AddCommGroup V] [Module C.{u} V]

abbrev BSpace (G : Type u) [TopologicalSpace G] := G →ᵇ (ℂ × ℂ)

def shift (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    G →* Module.End C.{u} (BSpace G) where
  toFun g :=
    { toFun f := f.compContinuous ⟨fun x ↦ x*g,continuous_id.mul continuous_const⟩
      map_add' := by intros;ext <;> rfl
      map_smul' := by intros;ext <;> rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply BoundedContinuousFunction.ext
    intro g
    change f (g*1) = f g
    rw [mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply BoundedContinuousFunction.ext
    intro a
    change f (a*(g*h)) = f (a*g*h)
    rw [mul_assoc]

@[simp] theorem shift_eval (g : G) (f : BSpace G) (x : G) : shift G g f x = f (x*g) := rfl

theorem shift_norm (g : G) (f : BSpace G) : ‖shift G g f‖ = ‖f‖ := by
  have hh (g : G) (z : BSpace G) : ‖shift G g z‖ ≤ ‖z‖ := by
    rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
    exact fun x ↦ z.norm_coe_le_norm (x*g)
  refine le_antisymm (hh g f) ?_
  have h := hh g⁻¹ (shift G g f)
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one] at h
  exact h

theorem shift_isometry (g : G) : Isometry (shift G g) := by
  apply Isometry.of_dist_eq
  intro f b
  rw [dist_eq_norm,dist_eq_norm,← map_sub,shift_norm]

variable {i : V →ₗ[C.{u}] BSpace G}

def completion (i : V →ₗ[C.{u}] BSpace G) : Submodule ℂ (BSpace G) :=
  (LinearMap.range i).topologicalClosure.restrictScalars ℂ

instance complete (i : V →ₗ[C.{u}] BSpace G) : CompleteSpace (completion i) :=
  (LinearMap.range i).isClosed_topologicalClosure.completeSpace_coe

def embed (i : V →ₗ[C.{u}] BSpace G) : V →ₗ[C.{u}] completion i where
  toFun x := ⟨i x,(LinearMap.range i).le_topologicalClosure ⟨x,rfl⟩⟩
  map_add' x y := Subtype.ext (map_add i x y)
  map_smul' c x := Subtype.ext (map_smul i c x)

theorem dense_embed (i : V →ₗ[C.{u}] BSpace G) : DenseRange (embed i) := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp
    (show z.val ∈ closure (Set.range i) from z.prop) ε hε
  exact ⟨embed i x,⟨x,rfl⟩,hx⟩

structure Integrated (i : V →ₗ[C.{u}] BSpace G) : Prop where
  stable : ∀ g x, shift G g (i x) ∈ completion i
  strong : ∀ x, Continuous fun g ↦ shift G g (i x)

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICAction
section


/-! # Closing a dense infinitesimal realization in bounded functions -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false



open scoped BoundedContinuousFunction
variable {G H V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [AddCommGroup V] [Module C.{u} V]

variable {i : V →ₗ[C.{u}] BSpace G}

theorem Integrated.closed (h : Integrated i) (g : G) (z : completion i) :
    shift G g z.val ∈ completion i := by
  refine (dense_embed i).induction_on
    (p:=fun y ↦ shift G g y.val ∈ completion i) z ?_ (h.stable g)
  exact (LinearMap.range i).isClosed_topologicalClosure.preimage
    ((shift_isometry g).continuous.comp continuous_subtype_val)

def Integrated.action (h : Integrated i) : G →* Module.End C.{u} (completion i) where
  toFun g :=
    { toFun z := ⟨_,h.closed g z⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (shift G g) x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (shift G g) c x.val) }
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun a ↦ (a : Module.End C.{u} (BSpace G)) x.val) (map_one (shift G)))
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun f ↦ (f : Module.End C.{u} (BSpace G)) x.val)
      (map_mul (shift G) a b))

theorem Integrated.motion (h : Integrated i) : Motion (E:=completion i) h.action := by
  refine ⟨fun z ↦ ?_,fun g z ↦ shift_norm g z.val⟩
  apply continuous_induced_rng.mpr
  change Continuous (fun g ↦ shift G g z.val)
  rw [continuous_iff_continuousAt]
  intro b
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp
    (show z.val ∈ closure (Set.range i) from z.prop) _ hδ
  filter_upwards [Metric.tendsto_nhds.mp ((h.strong x).tendsto b) _ hδ] with g hg
  apply lt_of_le_of_lt (dist_triangle (shift G g z.val) (shift G g (i x)) (shift G b z.val))
  have h' := dist_triangle (shift G g (i x)) (shift G b (i x)) (shift G b z.val)
  rw [(shift_isometry b).dist_eq,dist_comm (i x)] at h'
  rw [(shift_isometry g).dist_eq]
  linarith

instance complete_smul (i : V →ₗ[C.{u}] BSpace G) : ContinuousSMul ℝ (completion i) :=
  ⟨continuous_induced_rng.mpr (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩

theorem Integrated.derivative (h : Integrated i) (p : ℝ → G) (x y : V)
    (hd : HasDerivAt (fun t ↦ shift G (p t) (i x)) (i y) 0) :
    HasDerivAt (fun t ↦ h.action (p t) (embed i x)) (embed i y) 0 := by
  refine (hasDerivAt_iff_tendsto_slope_zero (𝕜:=ℝ) (F:=completion i) (x:=0)
    (f:=fun t ↦ h.action (p t) (embed i x)) (f':=embed i y)).mpr ?_
  exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hd.tendsto_slope_zero

/-- The only property of a smooth globalization used below. Its dense
image extends equivariantly into the space of pairs of bounded functions. -/
structure Extension (i : V →ₗ[C.{u}] BSpace G) where
  E : Type u
  [topology : TopologicalSpace E]
  [additive : AddCommGroup E]
  [module : Module C.{u} E]
  core : V →ₗ[C.{u}] E
  dense : DenseRange core
  evaluation : E →ₗ[C.{u}] BSpace G
  continuous : Continuous evaluation
  agree : ∀ x, evaluation (core x) = i x
  orbit : G →* Module.End C.{u} E
  strong : ∀ x, Continuous fun g ↦ orbit g x
  equivariant : ∀ g x, evaluation (orbit g x) = shift G g (evaluation x)

theorem Extension.integrates (A : Extension i) : Integrated i := by
  letI := A.topology
  letI := A.additive
  letI := A.module
  constructor
  · intro g x
    rw [← A.agree,← A.equivariant]
    refine A.dense.induction_on (p:=fun z ↦ A.evaluation z ∈ completion i)
      (A.orbit g (A.core x)) ((LinearMap.range i).isClosed_topologicalClosure.preimage A.continuous)
      (fun z ↦ ?_)
    dsimp only
    rw [A.agree]
    exact (embed i z).prop
  intro x
  simp_rw [← A.agree,← A.equivariant]
  exact A.continuous.comp (A.strong _)

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end


-- RedICFunctionals
section


/-! # Closing a dense infinitesimal realization in bounded functions -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity.Analytic
open scoped Classical
open Filter Topology Module UnitaryForm
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false



open scoped BoundedContinuousFunction
variable {G H V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [AddCommGroup V] [Module C.{u} V]

variable {i : V →ₗ[C.{u}] BSpace G}

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set G} {ψ : G → ℂ}

def Equivariant (U : Set G) (ψ : G → ℂ) (π : G →* Module.End C.{u} E)
    (f : E →L[ℂ] ℂ) : Prop := ∀ b ∈ U, ∀ x, f (π b x) = ψ b * f x

/-- One-dimensionality for continuous eigenfunctionals on irreducible
admissible isometric Banach representations. -/
def FunctionalUniqueness (a : H →* G) (U : Set G) (ψ : G → ℂ) : Prop :=
  ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (π : G →* Module.End C.{u} F), Motion π → Irreducible π → CompactAdmissible (π.comp a) →
    ∀ f g : F →L[ℂ] ℂ, Equivariant U ψ π f → Equivariant U ψ π g → g ≠ 0 →
      ∃ c : ℂ, ∀ x, f x = c * g x

def pairTranslation (U : Set G) (ψ : G → ℂ) (i : V →ₗ[C.{u}] BSpace G) : Prop :=
  ∀ b ∈ U, ∀ x t, i x (b*t) = ψ b • i x t

def valueAt (i : V →ₗ[C.{u}] BSpace G) (b : G) : (completion i) →L[ℂ] (ℂ × ℂ) :=
  (BoundedContinuousFunction.evalCLM ℂ b).comp (completion i).subtypeL

theorem first_equivariant (h : Integrated i) (hu : pairTranslation U ψ i)
    (L : (ℂ × ℂ) →L[ℂ] ℂ) : Equivariant (E:=completion i) U ψ h.action (L.comp (valueAt i 1)) := by
  intro b hb z
  have e : valueAt i b z = ψ b • valueAt i 1 z := by
    refine (dense_embed i).induction_on
      (p:=fun w ↦ valueAt i b w = ψ b • valueAt i 1 w) z
      (isClosed_eq (valueAt i b).continuous (continuous_const.smul (valueAt i 1).continuous))
      (fun x ↦ ?_)
    simpa only [mul_one] using hu b hb x 1
  change L (z.val (1*b)) = ψ b * L (z.val 1)
  change z.val b = ψ b • z.val 1 at e
  rw [one_mul,e,map_smul,smul_eq_mul]

theorem functional_pair {a : H →* G}
    (A : FunctionalUniqueness a U ψ) (h : Integrated i)
    (hir : Irreducible (E:=completion i) h.action) (ha : CompactAdmissible (E:=completion i) (h.action.comp a))
    (hu : pairTranslation U ψ i) (hn : ∃ x g, (i x g).2 ≠ 0) :
    ∃ c : ℂ, ∀ x g, (i x g).1 = c * (i x g).2 := by
  let f := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (valueAt i 1)
  let g := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (valueAt i 1)
  have hg : g ≠ 0 := by
    intro e
    obtain ⟨x,b,hb⟩ := hn
    have t := DFunLike.congr_fun e (h.action b (embed i x))
    change (i x (1*b)).2 = 0 at t
    rw [one_mul] at t
    exact hb t
  obtain ⟨c,hc⟩ := A (F:=completion i) h.action h.motion hir ha f g
    (first_equivariant h hu _) (first_equivariant h hu _) hg
  refine ⟨c,fun x b ↦ ?_⟩
  have e := hc (h.action b (embed i x))
  change (i x (1*b)).1 = c * (i x (1*b)).2 at e
  rwa [one_mul] at e

end BUFM.Jacquet.Whittaker.AtInfinity.Analytic
end

end
