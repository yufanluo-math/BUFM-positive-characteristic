import Lean
import Verify
import CoreBatch16109


-- CompactTypeMultiplicity
section





/-! # Admissibility from compact types at infinity -/

noncomputable section
namespace BUFM.PositiveBG.CuspidalTensor
open LinearMap Module Jacquet Jacquet.UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 405000
variable {k G V W : Type u} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {r : G →* Module.End k V} {s : G →* Module.End k W} {H : Subgroup G}
    {U : Submodule k V} {x : V}

namespace Multiplicity
variable {C : Type u} [Group C] {c : C →* Module.End k V}
    {D : Submodule k V}

theorem finite_type [Nontrivial V]
    (hf : ∀ x : V, FiniteDimensional k ↥(translates c (Submodule.span k {x}))) :
    ∃ D : Submodule k V, SimplePart c D ∧ FiniteDimensional k D := by
  let P (m : ℕ) := ∃ D : Submodule k V, D ≠ ⊥ ∧ Preserved c D ∧
    FiniteDimensional k D ∧ finrank k D = m
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have he : translates c (Submodule.span k {x}) ≠ ⊥ := by
    intro h
    have hm := le_translates c (Submodule.span k {x}) (Submodule.subset_span (Set.mem_singleton x))
    exact hx ((Submodule.mem_bot k).mp (h ▸ hm))
  have hp : ∃ m, P m := ⟨_,_,he,translates_preserved _ _,hf x,rfl⟩
  obtain ⟨D,hD,hpD,hfD,hd⟩ := Nat.find_spec hp
  refine ⟨D,⟨hD,hpD,?_⟩,hfD⟩
  intro S hSD hS
  by_cases hs : S = ⊥
  · exact Or.inl hs
  haveI : FiniteDimensional k S := Submodule.finiteDimensional_of_le hSD
  have hle := Nat.find_min' hp (m:=finrank k S) ⟨S,hs,hS,inferInstance,rfl⟩
  exact Or.inr (Submodule.eq_of_le_of_finrank_le hSD (hd.le.trans hle))

/-- Multiplicity of a compact type in a subspace, with the range condition
written in the ambient representation. -/
def homs (hc : Preserved c D) (U : Submodule k V) : Submodule k (D →ₗ[k] V) where
  carrier := {f | (∀ a (y : D), f ⟨c a y.val,hc a _ y.prop⟩ = c a (f y)) ∧ ∀ y, f y ∈ U}
  zero_mem' := ⟨fun _ _ ↦ by simp,fun _ ↦ U.zero_mem⟩
  add_mem' := by
    rintro f g ⟨hf,uf⟩ ⟨hg,ug⟩
    exact ⟨fun a y ↦ by rw [LinearMap.add_apply,hf,hg,LinearMap.add_apply,map_add],
      fun y ↦ U.add_mem (uf y) (ug y)⟩
  smul_mem' := by
    rintro b f ⟨hf,uf⟩
    exact ⟨fun a y ↦ by rw [LinearMap.smul_apply,hf,LinearMap.smul_apply,map_smul],
      fun y ↦ U.smul_mem b (uf y)⟩

theorem whole_type (hD : SimplePart c D) (hU : Preserved c U)
    {z : D} (hz : z.val ≠ 0) {f : D →ₗ[k] V} (hf : f ∈ homs hD.2.1 ⊤)
    (h : f z ∈ U) : f ∈ homs hD.2.1 U := by
  let S := (U.comap f).map D.subtype
  have hSD : S ≤ D := by
    rintro _ ⟨y,_,rfl⟩
    exact y.prop
  have hS : Preserved c S := by
    rintro a _ ⟨y,hy,rfl⟩
    refine ⟨⟨c a y.val,hD.2.1 a _ y.prop⟩,?_,rfl⟩
    change f ⟨c a y.val,hD.2.1 a _ y.prop⟩ ∈ U
    rw [hf.1]
    exact hU a _ hy
  have hs : S ≠ ⊥ := by
    intro e
    have hm : z.val ∈ S := ⟨z,h,rfl⟩
    exact hz ((Submodule.mem_bot k).mp (e ▸ hm))
  have eq := (hD.2.2 S hSD hS).resolve_left hs
  refine ⟨hf.1,fun y ↦ ?_⟩
  obtain ⟨t,ht,he⟩ : y.val ∈ S := eq.symm ▸ y.prop
  have et : t = y := Subtype.ext he
  exact et ▸ (show f t ∈ U from ht)

def ev (z : D) : (D →ₗ[k] V) →ₗ[k] V where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translates_eval (hc : Preserved c D)
    (hr : ∀ g a y, r g (c a y) = c a (r g y)) (z : D) :
    translates r (Submodule.span k {z.val}) ≤ (homs hc ⊤).map (ev z) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,v,hv,rfl⟩
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  let f := (r g).comp D.subtype
  have hf : f ∈ homs hc ⊤ := ⟨fun a y ↦ hr g a y.val,fun _ ↦ Submodule.mem_top⟩
  refine ⟨b • f,(homs hc ⊤).smul_mem b hf,?_⟩
  rw [map_smul,map_smul]
  rfl

theorem finite_at_level (hD : SimplePart c D) (hU : Preserved c U)
    (hr : ∀ g a y, r g (c a y) = c a (r g y)) (z : D) (hz : z.val ≠ 0)
    (hf : FiniteDimensional k (homs hD.2.1 U)) :
    FiniteDimensional k ↥(translates r (Submodule.span k {z.val}) ⊓ U : Submodule k V) := by
  have hle : (translates r (Submodule.span k {z.val}) ⊓ U : Submodule k V) ≤
      (homs hD.2.1 U).map (ev z) := by
    rintro y ⟨hy,hu⟩
    obtain ⟨f,hf',rfl⟩ := translates_eval hD.2.1 hr z hy
    exact ⟨f,whole_type hD hU hz hf' hu,rfl⟩
  exact Submodule.finiteDimensional_of_le hle

def finiteMultiplicity (hc : Preserved c D) (U : Submodule k V) : Prop :=
  FiniteDimensional k (homs hc U)

theorem translates_finite [Nontrivial V]
    {I : Type u} (L : I → Subgroup G)
    (hr : ∀ g a y, r g (c a y) = c a (r g y))
    (hc : ∀ x : V, FiniteDimensional k ↥(translates c (Submodule.span k {x})))
    (ha : ∀ (U : Submodule k V) (h : SimplePart c U), FiniteDimensional k U →
      ∀ i, finiteMultiplicity h.2.1 (FixSpace (r.comp (L i).subtype))) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, FiniteDimensional k
      ↥(translates r (Submodule.span k {x}) ⊓ FixSpace (r.comp (L i).subtype) : Submodule k V) := by
  obtain ⟨U,hU,hf⟩ := finite_type hc
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.1
  refine ⟨x,hne,fun i ↦ finite_at_level hU ?_ hr ⟨x,hx⟩ hne (ha U hU hf i)⟩
  intro u y hy g
  exact (hr g.val u y).trans (congrArg (c u) (hy g))

end Multiplicity
end BUFM.PositiveBG.CuspidalTensor
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open Jacquet Jacquet.UnitaryForm
open CuspidalTensor.Multiplicity

/-- The finite-adelic action, the maximal compact action at infinity and
the operators of the complexified archimedean Lie algebra. We use their
joint irreducibility and multiplicities of compact types. -/
structure Space.Archimedean (X : Space D K n) where
  C : Type u
  [group : Group C]
  compact : C →* Module.End (ULift.{u} ℂ) X.functions
  operators : Set (Module.End (ULift.{u} ℂ) X.functions)
  joint : ∀ U : Submodule (ULift.{u} ℂ) X.functions, Preserved X.action U →
    Preserved compact U → (∀ T ∈ operators, ∀ x ∈ U, T x ∈ U) → U = ⊥ ∨ U = ⊤
  commute : ∀ g a x, X.action g (compact a x) = compact a (X.action g x)
  differential : ∀ T ∈ operators, ∀ g x, T (X.action g x) = X.action g (T x)
  smooth : ∀ x, ∃ L : FiniteLevel K n, ∀ g ∈ L.product, X.action g x = x
  compactFinite : ∀ x : X.functions,
    FiniteDimensional (ULift.{u} ℂ) ↥(translates compact (Submodule.span (ULift.{u} ℂ) {x}))
  admissible : ∀ (U : Submodule (ULift.{u} ℂ) X.functions) (h : SimplePart compact U),
    FiniteDimensional (ULift.{u} ℂ) U → ∀ L : FiniteLevel K n,
    finiteMultiplicity h.2.1 (FixSpace (X.action.comp L.product.subtype))

attribute [instance] Space.Archimedean.group

theorem Space.Archimedean.simple (a : X.Archimedean) : X.simpleWithCommutant := by
  intro U hu he
  exact a.joint U hu (fun c ↦ he _ (fun g x ↦ (a.commute g c x).symm))
    (fun T hT ↦ he T (a.differential T hT))

theorem Space.Archimedean.finite (a : X.Archimedean) : X.Admissible := by
  haveI := X.nonzero
  exact ⟨a.smooth,translates_finite (FiniteLevel.product (K:=K) (n:=n)) a.commute
    a.compactFinite a.admissible⟩

structure AtInfinity (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  Rep : Type u
  positive : Rep → 0 < n
  arch : Rep → Emb K → Fin n → LocalWD.Infinity.LocalType.Logarithm.Character
  conjugate : ∀ π s w, total (arch π s) (LocalWD.Infinity.LocalType.Logarithm.bar w) =
    total (arch π (mate s)) w
  domain : Type u
  π : Rep → Space domain K n

  archimedean : ∀ x, Nonempty (π x).Archimedean

def AtInfinity.forms (A : AtInfinity K n) : Forms K n where
  Rep := A.Rep
  positive := A.positive
  arch := A.arch
  conjugate := A.conjugate
  domain := A.domain
  π := A.π
  simple x := (A.archimedean x).some.simple
  adm x := (A.archimedean x).some.finite

structure CuspidalClasses.{a} where
  all : ∀ (K : Type a) [Field K] [NumberField K] (n : ℕ), AtInfinity K n

def CuspidalClasses.forms (A : CuspidalClasses.{u}) : GlobalForms.{u} :=
  ⟨fun K _ _ n ↦ (A.all K n).forms⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.CuspidalClasses.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.forms.realizations Z.forms.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.forms.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.IndependentAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromLoops.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_compact_types : Boston.Inertial.{u,u} :=
  torsion_from_based_loops d Λ Z.forms E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_compact_types : Boston.FiniteImage.{u,u} :=
  away_from_based_loops d Λ Z.forms E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_compact_types : Boston.FullResults.{u} :=
  statements_from_based_loops d Λ Z.forms E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_compact_types : Deformation.FullWittCorollary.{u} :=
  witt_from_based_loops d Λ Z.forms E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end


-- InertialTensors
section





/-! # One scalar extension over the completed maximal unramified field -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical TensorProduct nonZeroDivisors
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] cpBase
open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace InertialTensors
attribute [local instance] perfect_residue
variable (D : Package.{u}) (C : Crystal p)

/-- The completed unramified coefficient field. -/
abbrev Kzero (p : ℕ) [Fact p.Prime] := FractionRing (W₀ p)

abbrev witt : W₀ p →+* C.R := C.j.comp (inclusion p)

theorem witt_unit (b : (W₀ p)⁰) : IsUnit (witt C b.val) := by
  have hb : b.val ≠ 0 := nonZeroDivisors.ne_zero b.property
  obtain ⟨n,u,e⟩ := WittVector.exists_eq_pow_p_mul' b.val hb
  have hp : IsUnit (p : C.R) := by
    have hu : IsUnit (p : ℚ_[p]) := isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    simpa only [map_natCast] using hu.map (algebraMap ℚ_[p] C.R)
  rw [e,map_mul,map_pow,map_natCast]
  exact (hp.pow n).mul (u.isUnit.map (witt C))

def scalars₀ : Kzero p →+* C.R := IsLocalization.lift (witt_unit C)

theorem scalars₀_witt (a : W₀ p) :
    scalars₀ C (algebraMap (W₀ p) (Kzero p) a) = witt C a :=
  IsLocalization.lift_eq (witt_unit C) a

theorem fixed_scalars {g : G p} (hg : Inertia g) (a : Kzero p) :
    C.σ g (scalars₀ C a) = scalars₀ C a := by
  have e : (C.σ g).toRingEquiv.toRingHom.comp (scalars₀ C) = scalars₀ C := by
    apply IsLocalization.ringHom_ext (W₀ p)⁰
    ext1 b
    change C.σ g (scalars₀ C (algebraMap _ _ b)) = scalars₀ C (algebraMap _ _ b)
    rw [scalars₀_witt]
    change C.σ g (C.j (inclusion p b)) = _
    rw [C.galois,natural,inertia_witt hg]
    rfl
  exact DFunLike.congr_fun e a

theorem clear_scalars (z : Kzero p) :
    ∃ a b : W₀ p, b ≠ 0 ∧ witt C b * scalars₀ C z = witt C a := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=W₀ p) z
  have h : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have he : algebraMap (W₀ p) (Kzero p) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (W₀ p) (Kzero p))).mpr h
  refine ⟨a,b,h,?_⟩
  rw [← scalars₀_witt,← scalars₀_witt,← map_mul,mul_div_cancel₀ _ he]

/-- The subfield fixed by the inertia of the finite field extension L. -/
def relative (L : IntermediateField ℚ_[p] (A p)) : Subfield (D.atPrime p).V.Y where
  carrier := {x | ∀ g : G p, Inertia g → g ∈ L.fixingSubgroup →
    (D.atPrime p).ρ g x = x}
  zero_mem' := fun _ _ _ ↦ map_zero _
  one_mem' := fun _ _ _ ↦ map_one _
  add_mem' := fun {x y} hx hy g hi hl ↦ by rw [map_add,hx g hi hl,hy g hi hl]
  mul_mem' := fun {x y} hx hy g hi hl ↦ by rw [map_mul,hx g hi hl,hy g hi hl]
  neg_mem' := fun {x} hx g hi hl ↦ by rw [map_neg,hx g hi hl]
  inv_mem' := fun {x} hx g hi hl ↦ by rw [map_inv₀,hx g hi hl]

abbrev value : Kzero p →+* (D.atPrime p).V.Y :=
  (D.atPrime p).V.ι.comp (scalars₀ (D.F.crystal p))

theorem value_fixed (z : Kzero p) {g : G p} (hg : Inertia g) :
    (D.atPrime p).ρ g (value D z) = value D z := by
  rw [value,RingHom.comp_apply,(D.atPrime p).onC]
  exact congrArg (D.atPrime p).V.ι (fixed_scalars (D.F.crystal p) hg z)

def land (L : IntermediateField ℚ_[p] (A p)) : Kzero p →+* relative D L :=
  (value D).codRestrict _ fun z _g hg _hl ↦ value_fixed D z hg

def independent {k R M Y : Type*} [Field k] [CommRing R] [Field M] [Field Y]
    [Algebra k R] [Algebra k M] [Algebra k Y] (f : R →ₐ[k] Y) (j : M →ₐ[k] Y) : Prop :=
  Function.Injective (Algebra.TensorProduct.lift f j fun _ _ ↦ Commute.all _ _)

/-- Fontaine, Exposé II 4.2.4 on the crystalline subring, over the
completion of the maximal unramified extension of each finite local field.
The fixed field description is Exposé II 1.5.7 and Exposé III 5.1.5. -/
def comparison (L : IntermediateField ℚ_[p] (A p)) : Prop :=
  letI : Algebra (Kzero p) (D.F.crystal p).R := (scalars₀ (D.F.crystal p)).toAlgebra
  letI : Algebra (Kzero p) (D.atPrime p).V.Y := (value D).toAlgebra
  letI : Algebra (Kzero p) (relative D L) := (land D L).toAlgebra
  let f : (D.F.crystal p).R →ₐ[Kzero p] (D.atPrime p).V.Y :=
    ⟨(D.atPrime p).V.ι,fun _ ↦ rfl⟩
  let j : relative D L →ₐ[Kzero p] (D.atPrime p).V.Y :=
    ⟨(relative D L).subtype,fun _ ↦ rfl⟩
  independent f j

def injection : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (A p)),
    FiniteDimensional ℚ_[p] L → comparison D L

variable {D}

theorem common {L : IntermediateField ℚ_[p] (A p)} (h : comparison D L)
    {x : (D.atPrime p).V.Y} (hx : x ∈ relative D L)
    {a b : (D.F.crystal p).R} (hb : (D.atPrime p).V.ι b ≠ 0)
    (he : x * (D.atPrime p).V.ι b = (D.atPrime p).V.ι a) :
    ∃ z : Kzero p, value D z = x := by
  letI : Algebra (Kzero p) (D.F.crystal p).R := (scalars₀ (D.F.crystal p)).toAlgebra
  letI : Algebra (Kzero p) (D.atPrime p).V.Y := (value D).toAlgebra
  letI : Algebra (Kzero p) (relative D L) := (land D L).toAlgebra
  let f : (D.F.crystal p).R →ₐ[Kzero p] (D.atPrime p).V.Y :=
    ⟨(D.atPrime p).V.ι,fun _ ↦ rfl⟩
  let j : relative D L →ₐ[Kzero p] (D.atPrime p).V.Y :=
    ⟨(relative D L).subtype,fun _ ↦ rfl⟩
  obtain ⟨z,hz⟩ := ScalarDescent.scalar_of_tensor f j h
    (x:=⟨x,hx⟩) (a:=a) (b:=b) hb he
  exact ⟨z,congrArg Subtype.val hz⟩

theorem injection.fractions_at (h : injection D) (p : ℕ) [Fact p.Prime] :
    fractions (D.F.crystal p) := by
  intro L hL x hx
  have hfix : (D.atPrime p).V.ι x ∈ relative D L := by
    intro g hi hl
    rw [(D.atPrime p).onC]
    exact congrArg _ (hx g hi hl)
  obtain ⟨z,hz⟩ := common (h p L hL) hfix (a:=x) (b:=1)
    (by rw [map_one]; exact one_ne_zero) (by rw [map_one,mul_one])
  obtain ⟨a,b,hb,eq⟩ := clear_scalars (D.F.crystal p) z
  have he : scalars₀ (D.F.crystal p) z = x := (D.atPrime p).V.injective hz
  exact ⟨a,b,hb,he ▸ eq⟩

theorem injection.ratios (h : injection D) (hs : RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (hx : input D) (p : ℕ) [Fact p.Prime] :
    ((full D hs hf hx).atPrime p).algebraicRatios := by
  intro z a b hb e
  let H := (full D hs hf hx).atPrime p
  let L := IntermediateField.adjoin ℚ_[p] ({z} : Set (A p))
  have hL : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hz : z ∈ L := IntermediateField.mem_adjoin_simple_self _ _
  have fi : (H.canonical z).val ∈ relative D L := by
    intro g _hi hl
    change H.ρ g (H.canonical z).val = _
    rw [H.natural,(L.mem_fixingSubgroup_iff g).mp hl z hz]
  obtain ⟨y,hy⟩ := common (h p L hL) fi (a:=a) (b:=b) hb e
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro g hg
  apply H.canonical.injective
  apply Subtype.ext
  refine (H.natural g z).symm.trans ?_
  change (D.atPrime p).ρ g (H.canonical z).val = _
  exact (congrArg ((D.atPrime p).ρ g) hy.symm).trans ((value_fixed D y hg).trans hy)

end InertialTensors
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]
open Ground.Radicals Tilt.InertialTensors

structure FilteredInputs (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.CanonicalCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (T.family.order p).asPeriods hs hf
    let V₀ := (T.family.order p).asValuation hs hf
    separatePeriod T.family.base.rings.periods Y V₀

theorem FilteredInputs.canonical {C : Tilt.Package.{u}}
    {hs : RationalSen.tensorCriterion} {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p}
    {hx : Tilt.input C} (H : FilteredInputs (Tilt.full C hs hf hx)) (h : injection C) :
    CanonicalPeriods (Tilt.full C hs hf hx) :=
  ⟨H.criterion,h.ratios hs hf hx,H.lubinTate⟩

end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.CuspidalClasses.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.forms.realizations Z.forms.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.forms.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.FilteredInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.IndependentAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromLoops.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_inertial_tensors : Boston.Inertial.{u,u} :=
  torsion_from_compact_types d Λ Z E₁ L T U iC m₁ B P hs hf hx
    ⟨hΦ.1.fractions_at,hΦ.2⟩ (hP.canonical hΦ.1) hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_inertial_tensors : Boston.FiniteImage.{u,u} :=
  away_from_compact_types d Λ Z E₁ L T U iC m₁ B P hs hf hx
    ⟨hΦ.1.fractions_at,hΦ.2⟩ (hP.canonical hΦ.1) hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_inertial_tensors : Boston.FullResults.{u} :=
  statements_from_compact_types d Λ Z E₁ L T U iC m₁ B P hs hf hx
    ⟨hΦ.1.fractions_at,hΦ.2⟩ (hP.canonical hΦ.1) hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_inertial_tensors : Deformation.FullWittCorollary.{u} :=
  witt_from_compact_types d Λ Z E₁ L T U iC m₁ B P hs hf hx
    ⟨hΦ.1.fractions_at,hΦ.2⟩ (hP.canonical hΦ.1) hL hr
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end


-- SolutionGenerators
section





/-! # From numerical bounds and solution generators to the semistable comparison -/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)

/-- Generation by solution vectors only on the original coordinates. -/
def fills (S : Submodule k (R ⊗[K] V)) : Prop :=
  ∀ v : V, (1 : R) ⊗ₜ[K] v ∈ Submodule.span R (S : Set (R ⊗[K] V))

omit [Algebra k K] in
theorem fills.onto {S : Submodule k (R ⊗[K] V)} (hs : fills S) :
    Function.Surjective (beta S) := by
  apply LinearMap.range_eq_top.mp
  rw [beta,LinearMap.range_liftBaseChange,Submodule.range_subtype]
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul a v =>
    have ha := Submodule.smul_mem (Submodule.span R (S : Set (R ⊗[K] V))) a (hs v)
    rwa [smul_tmul',smul_eq_mul,mul_one] at ha

omit [Algebra k K] in
theorem fills.full [Nontrivial R] [FiniteDimensional K V] {S : Submodule k (R ⊗[K] V)}
    [FiniteDimensional k S] (hs : fills S) (hle : finrank k S ≤ finrank K V) :
    finrank k S = finrank K V ∧ Function.Bijective (beta S) := by
  letI : Module.Free k S := Module.Free.of_divisionRing k S
  obtain ⟨j,hj⟩ := (beta S).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs.onto)
  have hinj : Function.Injective j :=
    Function.LeftInverse.injective (show Function.LeftInverse (beta S) j from
      fun x ↦ DFunLike.congr_fun hj x)
  have he : finrank k S = finrank K V := le_antisymm hle (by
    simpa only [Module.finrank_baseChange] using LinearMap.finrank_le_finrank_of_injective hinj)
  have h' : finrank R (R ⊗[k] S) = finrank R (R ⊗[K] V) := by
    rw [Module.finrank_baseChange,Module.finrank_baseChange,he]
  let e : (R ⊗[k] S) ≃ₗ[R] (R ⊗[K] V) := LinearEquiv.ofFinrankEq _ _ h'
  exact ⟨he,OrzechProperty.injective_of_surjective_of_injective
    e.toLinearMap (beta S) e.injective hs.onto,hs.onto⟩

/-- Numerical inequalities and generation. No hypothesis on the
    kernel of the comparison map is made. -/
def numerical (p : ℕ) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    0 < finrank K V →
    ∀ (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Bijective ψ → (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    IsNilpotent (A : Module.End K V) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    let S := space h ψ A i l Λ f
    (FiniteDimensional k S ↔ inequalities v ψ A f) ∧
    (∀ _ : FiniteDimensional k S,
      finrank k S ≤ finrank K V ∧
      ∀ u : preserved ψ (⊤ : Submodule K V),
        (finrank k S = finrank K V → hodge f ⊤ = newton v ψ ⊤ u) ∧
        (hodge f ⊤ = newton v ψ ⊤ u → fills S))

theorem numerical.comparison_map [Nontrivial R] {p : ℕ} {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {Λ : ℤ → Set D} {v : K → ℚ} (H : numerical h p i l Λ v) :
    comparison h p i l Λ v := by
  intro V _ _ _ hd ψ A f hb hN hn hd' ha hz
  obtain ⟨hfin,hnum⟩ := H V hd ψ A f hb hN hn hd' ha hz
  refine ⟨hfin,?_,?_⟩
  · intro hs hu
    obtain ⟨hle,hfull⟩ := hnum hs
    exact ⟨fun eq ↦ (((hfull hu).2 eq).full hle).1,(hfull hu).1⟩
  · intro hw hu eq
    haveI hs := hfin.mpr hw
    obtain ⟨hle,hfull⟩ := hnum hs
    exact (((hfull hu).2 eq).full hle).2

end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)

open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent

open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

open FilteredTest.Operators

def NumericalCriterion : Prop :=
  ∀ {M M₀ : Type u} [Field M] [Field M₀] [Algebra ℚ_[p] M] [Algebra ℚ_[p] M₀]
    [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] M₀]
    (b : M →ₐ[ℚ_[p]] A p) (e : M₀ →ₐ[ℚ_[p]] M)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R) (σ : M₀ ≃ₐ[ℚ_[p]] M₀),
    (∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y) →
    ∀ hσ : (∀ x, copyOp (frobenius D) (Polynomial.C (j x)) = Polynomial.C (j (σ x))),
    letI := e.toRingHom.toAlgebra
    letI := (Polynomial.C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : Polynomial (ULift.{u} B.R) →ₐ[M₀] P.Y)
        (l : M →ₐ[M₀] P.Y), (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      FilteredTest.Operators.numerical (compatibility j σ hσ) p i l (step P W) (degree p)

theorem NumericalCriterion.toCriterion (H : NumericalCriterion P W) : CanonicalCriterion P W := by
  intro M M₀ _ _ _ _ _ _ b e j σ he hσ
  letI := e.toRingHom.toAlgebra
  letI := (Polynomial.C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  exact FilteredTest.Operators.numerical.comparison_map _ (H b e j σ he hσ i l hi hl)

end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]
open Ground.Radicals Tilt.InertialTensors

structure NumericalInputs (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.NumericalCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (T.family.order p).asPeriods hs hf
    let V₀ := (T.family.order p).asValuation hs hf
    separatePeriod T.family.base.rings.periods Y V₀

theorem NumericalInputs.filtered {T : Ground.Rings.{u}} (H : NumericalInputs T) :
    FilteredInputs T :=
  ⟨fun p _ ↦ Shared.NumericalCriterion.toCriterion _ _ (H.criterion p),H.lubinTate⟩

end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.CuspidalClasses.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.forms.realizations Z.forms.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.forms.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.IndependentAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromLoops.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_solution_generators : Boston.Inertial.{u,u} :=
  torsion_from_inertial_tensors d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP.filtered hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_solution_generators : Boston.FiniteImage.{u,u} :=
  away_from_inertial_tensors d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP.filtered hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_solution_generators : Boston.FullResults.{u} :=
  statements_from_inertial_tensors d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP.filtered hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_solution_generators : Deformation.FullWittCorollary.{u} :=
  witt_from_inertial_tensors d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP.filtered hL hr
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end


-- IndividualSums
section





noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 860000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 860000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


/- Equality at good places matches full cuspidal terms, retaining repetitions. -/
omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem match_cuspidal_terms {I₁ I₂ : Type u} [Fintype I₁] [Fintype I₂]
    {f : I₁ → X.Term K'} {g : I₂ → X.Term K'} (h : Euler.Factors X)
    (e : agreesAtGood (Finset.univ.val.map f) (Finset.univ.val.map g)) :
    ∃ a : I₁ ≃ I₂, ∀ i, g (a i) = f i := by
  have he := e.support_eq h
  have hc (z : X.Term K') : Fintype.card {i // f i = z} = Fintype.card {i // g i = z} := by
    have eq := congrArg (Multiset.count z) he
    rw [Multiset.count_map,Multiset.count_map] at eq
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [Finset.card,Finset.filter_val,eq_comm] using eq
  let q := fun z ↦ Fintype.equivOfCardEq (hc z)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight q).trans (Equiv.sigmaFiberEquiv g)),
    fun i ↦ (q (f i) ⟨i,rfl⟩).property⟩

/- Reorder the actual decomposition by a single linear equivalence,
including its monodromy equation at the place in question. -/
omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem join_at_place {I₁ I₂ : Type u} [Fintype I₁] [Fintype I₂]
    {f : I₁ → X.Term K'} {g : I₂ → X.Term K'} (h : Euler.Factors X)
    (e : agreesAtGood (Finset.univ.val.map f) (Finset.univ.val.map g))
    (t : Joined y g D) : Nonempty (Joined y f D) := by
  obtain ⟨a,ha⟩ := match_cuspidal_terms h e
  have hf : f = g ∘ a := (funext ha).symm
  subst f
  let b := LinearEquiv.piCongrLeft' ℂ (fun i ↦ Fin (g i).1 → ℂ) a.symm
  exact ⟨⟨t.iso.trans b,fun x i ↦ t.nil x (a i),fun σ x i ↦ t.weil σ x (a i)⟩⟩


/-- Comparison of Euler polynomials at almost all finite places of the
CM field. On the two sides of a split place the matrices are inverse
to one another up to transpose. At an inert place the inducing
character is existential and may vary with the comparison. -/
def weakPolynomials (P : SphericalTorus Q) (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂)
    (hQ : usualCharts Q) (d : localSource Q) (s : Multiset (X.Term K')) : Prop :=
  ∀ᶠ y : Place K' in cofinite,
    let v := Reduction.below K y
    if hs : Completions.SplitAt J v then
      let z := selectedPrime J v
      let G := pull E hs (sourceParameter T hQ hs (d.parts v)) z (above_selected J v)
      let M := G.r (LocalWeil.frob (reference z))⁻¹
      euler s y = if y = z then M.val.charpoly else M⁻¹.val.charpoly
    else ∃ a, P.represents v (d.parts v) a ∧ euler s y = standardPolynomial a

theorem weakPolynomials.agree {s t : Multiset (X.Term K')}
    (h : weakPolynomials P E T hQ d s) (k : weakPolynomials P E T hQ d t) : agreesAtGood s t := by
  filter_upwards [h,k] with y hy ky
  rw [Euler.product_equiv]
  dsimp only at hy ky
  by_cases hs : Completions.SplitAt J (Reduction.below K y)
  · rw [dif_pos hs] at hy ky
    exact hy.trans ky.symm
  rw [dif_neg hs] at hy ky
  obtain ⟨a,ha,ea⟩ := hy
  obtain ⟨b,hb,eb⟩ := ky
  exact ea.trans ((P.orbit _ ((localSetoid Q _).refl (d.parts (Reduction.below K y))) ha hb).same.symm.trans eb.symm)


/-- A local isobaric comparison. There is no restriction on the
arrangement of the cuspidal terms into strings at this place. -/
def individualList (P : SphericalTorus Q) (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂)
    (hQ : usualCharts Q) (d : localSource Q) (X : LocalWD.Catalogue.{u}) (y : Place K')
    (D : LocalWD.Parameter (reference y) n) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (g : I → X.Term K'),
    weakPolynomials P E T hQ d (Finset.univ.val.map g) ∧ Nonempty (Joined y g D)

abbrev shiftedTerms (Z₁ : Published.CuspidalModel.Centers Y A K') (b : Z₁.positions) :
    Y.packets.spectrum.catalogue.Term K' := ⟨Z₁.rank b.1,Z₁.row b⟩

theorem individualList.recover {Z₁ : Published.CuspidalModel.Centers Y A K'}
    (h : Euler.Factors Y.packets.spectrum.catalogue)
    (e : weakPolynomials P E T hQ d (Finset.univ.val.map (shiftedTerms Z₁)))
    (l : individualList P E T hQ d Y.packets.spectrum.catalogue y D) :
    Z₁.sumAt y D := by
  obtain ⟨I,F,g,eg,⟨R⟩⟩ := l
  obtain ⟨r⟩ := join_at_place h (e.agree eg) R
  exact ⟨r.iso,r.nil,r.weil⟩


omit [Nonempty (ULift.{u} (Fin n))] in
theorem standard_rank (a : Coordinate n) : (standardPolynomial a).natDegree = n := by
  have hm (z : ℂˣ) : (reciprocalFactor z).Monic :=
    (Polynomial.monic_X_sub_C z.val).mul (Polynomial.monic_X_sub_C z⁻¹.val)
  have hd (z : ℂˣ) : (reciprocalFactor z).natDegree = 2 := by
    rw [reciprocalFactor, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
      (Polynomial.monic_X_sub_C _).ne_zero,Polynomial.natDegree_X_sub_C,Polynomial.natDegree_X_sub_C]
  have hp : (∏ i, reciprocalFactor (a i)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ hm (a i))
  have hx : (Polynomial.X - 1 : Polynomial ℂ).Monic := by
    simpa using Polynomial.monic_X_sub_C (1 : ℂ)
  have hd₀ : (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : ℂ)
  rw [standardPolynomial, Polynomial.natDegree_mul (hx.pow _).ne_zero hp.ne_zero,
    Polynomial.natDegree_pow, hd₀, Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ hm (a i))]
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega


/-- At an inert place, the entire local comparison can be recovered
from an equality of ordinary polynomials and sphericality. -/
def inertList (P : SphericalTorus Q) (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂)
    (hQ : usualCharts Q) (d : localSource Q) (X : LocalWD.Catalogue.{u}) (y : Place K') : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (g : I → X.Term K'),
    weakPolynomials P E T hQ d (Finset.univ.val.map g) ∧
    (∀ i, ((termData (g i)).localAt y).unramified) ∧
    ∃ a, P.represents (Reduction.below K y) (d.parts (Reduction.below K y)) a ∧
      euler (Finset.univ.val.map g) y = standardPolynomial a

theorem inertList.full (hn : Normalized X)
    (h : inertList P E T hQ d X y) :
    ∃ D : LocalWD.Parameter (reference y) n,
        P.standard y (d.parts (Reduction.below K y)) D ∧
        individualList P E T hQ d X y D := by
  obtain ⟨I,F,g,hw,hu,a,ha,hp⟩ := h
  let s := (Finset.univ.val.map g).toList
  have he : (s : Multiset (X.Term K')) = Finset.univ.val.map g := Multiset.coe_toList _
  have hsph := unramified_assembled y s (by
    intro t ht
    have hm : t ∈ Finset.univ.val.map g := he ▸ (show t ∈ (s : Multiset (X.Term K')) from ht)
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hm
    exact hu i)
  have hd := (LinearLabels.assembled_factor y s).trans ((congrArg (fun t ↦ euler t y) he).trans hp)
  change ((LinearLabels.assemble y s).r (LocalWeil.frob (reference y))⁻¹).val.charpoly =
    standardPolynomial a at hd
  have hr : LinearLabels.degree s = n := by
    have hdeg := congrArg Polynomial.natDegree hd
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, standard_rank] at hdeg
  subst n
  exact ⟨_,⟨hsph,LinearLabels.semisimple_assembled hn y s,a,ha,hd⟩,
    I,F,g,hw,LinearLabels.joined_list y g s he⟩


theorem simultaneous_normalization (Y : Published.CuspidalData.{u}) :
    Normalized Y.packets.spectrum.catalogue := by
  intro F _ _ r π w
  exact Y.semisimple_at (N:=F) (n:=r) π w


/-- Infinity only needs one discrete family. Each finite comparison
may be made with a different list and a different cofinite set. -/
def placewiseLists (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (P : SphericalTorus Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) (d : localSource Q) : Prop :=
  (∃ Z : Published.CuspidalModel.Centers Y A K', Z.arch d.a ∧
     weakPolynomials P E Y.correspondence hQ d (Finset.univ.val.map (shiftedTerms Z))) ∧
    (∀ (v : Place K) (hs : Completions.SplitAt J v),
      individualList P E Y.correspondence hQ d Y.packets.spectrum.catalogue (selectedPrime J v)
        (SplitPair.pull E hs (sourceParameter Y.correspondence hQ hs (d.parts v)) _
          (above_selected J v))) ∧
    ∀ y : Place K', ¬ Completions.SplitAt J (Reduction.below K y) →
      HasFixed ((d.parts (Reduction.below K y)).r.comp (Q.B.K (Reduction.below K y)).subtype) →
      inertList P E Y.correspondence hQ d Y.packets.spectrum.catalogue y

theorem placewiseLists.common (h : Euler.Factors Y.packets.spectrum.catalogue)
    (s : placewiseLists Y A P E hQ d) : fromCenters Y A P E hQ d := by
  obtain ⟨⟨Z,hZ,he⟩,hs,hi⟩ := s
  refine ⟨Z,hZ,fun v hv ↦ (hs v hv).recover h he,?_⟩
  intro y hy hf
  obtain ⟨D,hD,t⟩ := (hi y hy hf).full (simultaneous_normalization Y)
  exact ⟨D,hD,t.recover h he⟩


end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end



end


-- IndependentTransfers
section





/-! # Separate transfer at infinity and at each finite place -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 1120000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 1120000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

/- The reindexed row is definitionally the same row after transport. -/
omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem move_center_sum {D₁ D₂ : LocalWD.Parameter (reference y) n}
    {Z : Published.CuspidalModel.Centers Y A K'}
    (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (h : Z.sumAt y D₁) (he : D₁.label = D₂.label) : Z.sumAt y D₂ := by
  obtain ⟨b,hN,hW⟩ := h
  let L : langlandsRows y (Z.discrete l.compatible m) D₁ :=
    ⟨Z.row,fun b ↦ A.twistedClass_twist l (Z.cusp b.1) (shift (Z.len b.1) b.2),
     b,hN,hW⟩
  let R := L.transport he
  have eq : R.row = L.row := by
    have aux {p q : Prop} (f : p → q → langlandsRows y (Z.discrete l.compatible m) D₂)
        (h : p ∧ q) (e : ∀ a b, (f a b).row = L.row) :
        (And.rec (motive := fun _ ↦ _) f h).row = L.row := by
      obtain ⟨a,b⟩ := h
      exact e a b
    dsimp only [R,langlandsRows.transport]
    apply aux
    exact fun _ _ ↦ rfl
  have hn := R.nil
  have hw := R.weil
  rw [eq] at hn hw
  exact ⟨R.iso,hn,hw⟩

theorem fromCenters.move {d' : localSource Q}
    (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (h : fromCenters Y A I₀.torus E hQ d)
    (hw : d.a = d'.a)
    (he : ∀ v, (d.parts v).Equivalent (d'.parts v)) :
    fromCenters Y A I₀.torus E hQ d' := by
  obtain ⟨Z,hZ,hs,hi⟩ := h
  refine ⟨Z,hw ▸ hZ,?_,?_⟩
  · intro v hv
    exact move_center_sum l m (hs v hv)
      ((pull_reflects E hv (above_selected J v) _ _).mpr
        (sourceParameter.of_equivalent (degreeOneLaw.isomorphic l.1) hQ hv (he v)))
  intro y hy hf
  obtain ⟨D,hD,t⟩ := hi y hy (fixed_of_equivalent (he _).symm hf)
  exact ⟨D,I₀.move_standard hD (he _),t⟩

/-- The descent only gives a weight with a weak infinity comparison.
In particular no list calculated at bad places occurs in this test. -/
def weakInfinity (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (P₁ : SphericalTorus Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  let X := Y.packets.spectrum.catalogue
  ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
  ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
  ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
  (∀ s, ActsAsConjugation s → ConjugateDual A π s) →
  (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
  ∃ d : localSource Q, (∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype)) ∧
    (∃ c, ActsAsConjugation c ∧ almostSpherical P₁ E Y.correspondence hQ d c π) ∧
    ∃ s : Multiset (X.Term K'), agreesAtGood s {⟨n,π⟩} ∧
      ∀ τ z, (s.map (infinitesimalFactor τ z)).prod = hcValue (d.a τ) z

def independentTransfers (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ I₀ : InertTransforms Q,
    (∀ i : Copy.Spectrum Q, placewiseLists Y A I₀.torus E hQ (localSource.ofCopy i.out)) ∧
      weakInfinity Y A I₀.torus E hQ

theorem independentTransfers.single
    (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (H : independentTransfers Y A E hQ) : sameCusps Y A E hQ := by
  obtain ⟨I₀,ha,hb⟩ := H
  have h : Euler.Factors Y.packets.spectrum.catalogue := (A.euler_laws l.compatible m).factors
  have hs (i : Copy.Spectrum Q) :
      fromCenters Y A I₀.torus E hQ (localSource.ofCopy i.out) := (ha i).common h
  let W := {d : localSource Q | fromCenters Y A I₀.torus E hQ d}
  refine ⟨I₀,W,?_,fun _ h ↦ h,?_⟩
  · exact fun i ↦ ⟨localSource.ofCopy i.out,hs i,fun _ _ ↦ rfl,Quotient.out_eq i⟩
  intro S ℓ hS U hU π hcm hw hπ hp
  obtain ⟨d,hf,hc,s,he,harch⟩ := hb hS U hU π hcm hw hπ hp
  have hz := agreesAtGood.archimedean h hw he d.dominant harch
  let V := d.scalar hz
  refine ⟨d,(hs V.index).move l m ?_ ?_,hf,hc⟩
  · exact funext fun τ ↦ funext fun i ↦ (hz τ i).symm
  intro v
  exact equivalent_on_class (V₁:=V.index.out) (V₂:=V) (Quotient.out_eq V.index)
    (chosen_occurs _ v) (d.occurs hz v)

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 7900000

namespace DefiniteCatalogue

open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}

variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical

variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}

open SatakeChoice Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def onIndividualLists (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), independentTransfers Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

def LocalAndIndividual (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) : Prop :=
  LocalClassification Y ∧ ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onIndividualLists Y A H

theorem LocalAndIndividual.restore (h : LocalAndIndividual Y A)
    (mu : HeckeIndependence A) : LocalAndTransfer Y A := by
  refine ⟨h.1,?_⟩
  intro E H F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h.2 E H J f n hn b).single h.1 (mu.traces h.1)

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.CuspidalClasses.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.forms.realizations Z.forms.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.forms.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndIndividual (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.IndependentAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromLoops.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_individual_lists : Boston.Inertial.{u,u} :=
  torsion_from_solution_generators d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP (hL.restore m₁) hr
    A S T₀ g c' a₀ r e M

theorem away_from_individual_lists : Boston.FiniteImage.{u,u} :=
  away_from_solution_generators d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP (hL.restore m₁) hr
    A S T₀ g c' a₀ r e M

theorem statements_from_individual_lists : Boston.FullResults.{u} :=
  statements_from_solution_generators d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP (hL.restore m₁) hr
    A S T₀ g c' a₀ r e M

theorem witt_from_individual_lists : Deformation.FullWittCorollary.{u} :=
  witt_from_solution_generators d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP (hL.restore m₁) hr
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end
