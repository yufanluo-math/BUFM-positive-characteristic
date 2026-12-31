import Lean
import Verify
import CoreBatch10886


-- GlobalQuotients
section





/-! # Global reciprocity on the quotient by the norm group -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}


namespace NormClasses

theorem one [IsGalois K L] : NormOf (1 : fullGroup K) (1 : fullGroup L) := by
  constructor
  · change IdeleBase.base K L 1 = ∏ σ : L ≃ₐ[K] L, ConjugateArtin.move (σ.restrictScalars ℚ) 1
    simp
  · intro s
    change (1 : ℂˣ) = ∏ _ : L ≃ₐ[K] L, (1 : ℂˣ)
    simp

theorem div [IsGalois K L] {a b : fullGroup K} {x y : fullGroup L}
    (hx : NormOf a x) (hy : NormOf b y) : NormOf (a/b) (x/y) := by
  constructor
  · change IdeleBase.base K L (a.1/b.1) =
      ∏ σ : L ≃ₐ[K] L, ConjugateArtin.move (σ.restrictScalars ℚ) (x.1/y.1)
    rw [map_div,hx.1,hy.1,← Finset.prod_div_distrib]
    simp only [map_div]
  · intro s
    change a.2.val _ / b.2.val _ = ∏ σ : L ≃ₐ[K] L,
      x.2.val (s.comp (σ.restrictScalars ℚ).toAlgHom) /
        y.2.val (s.comp (σ.restrictScalars ℚ).toAlgHom)
    rw [hx.2 s,hy.2 s,Finset.prod_div_distrib]

end NormClasses
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}


namespace NormClasses

def image (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : Subgroup (classes K) where
  carrier := {c | ∃ (a : fullGroup K) (b : fullGroup L), NormOf a b ∧ project K a = c}
  one_mem' := ⟨1,1,one,map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨a,x,hx,rfl⟩ ⟨b,y,hy,rfl⟩
    refine ⟨a / (1/b), x / (1/y), div hx (div one hy), ?_⟩
    simp
  inv_mem' := by
    rintro _ ⟨a,x,hx,rfl⟩
    exact ⟨1/a,1/x,div one hx,by simp⟩

theorem project_mem [IsGalois K L] (a : fullGroup K) :
    project K a ∈ image K L ↔ PrincipalNorm L a := by
  constructor
  · rintro ⟨b,y,hb,he⟩
    obtain ⟨w,hw⟩ := (QuotientGroup.eq (s:=(principal K).range) (a:=b) (b:=a)).mp he
    refine ⟨w,y,?_⟩
    rw [hw,mul_comm,← div_eq_mul_inv,div_div_cancel]
    exact hb
  · rintro ⟨w,y,h⟩
    exact ⟨a/principal K w,y,h,by rw [map_div,project_principal,div_one]⟩

end NormClasses
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}


namespace NormClasses

theorem discrete {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (h : IsOpen (H : Set G)) : DiscreteTopology (G ⧸ H) := by
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  apply (QuotientGroup.isQuotientMap_mk H).isOpen_preimage.mp
  convert h using 1
  ext x
  exact QuotientGroup.eq_one_iff x

theorem smoothQuotient {G T : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (h : IsOpen (H : Set G)) (e : (G ⧸ H) → T) :
    IsLocallyConstant (fun a : G ↦ e (QuotientGroup.mk' H a)) := by
  letI := discrete H h
  have hl : IsLocallyConstant e :=
    IsLocallyConstant.iff_isOpen_fiber.mpr (fun _ ↦ isOpen_discrete _)
  exact hl.comp_continuous (QuotientGroup.continuous_mk (N:=H))

end NormClasses
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}


namespace NormClasses


theorem fromQuotient {G T : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group T] (H : Subgroup G)
    (ho : IsOpen (H : Set G)) (e : (G ⧸ H) ≃* T) :
    ∃ r : G →* T, IsLocallyConstant r ∧ Function.Surjective r ∧
       (∀ a, r a = e (QuotientGroup.mk' H a)) ∧ ∀ a, r a = 1 ↔ a ∈ H := by
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' H),smoothQuotient H ho e,
    e.surjective.comp (QuotientGroup.mk'_surjective H),fun _ ↦ rfl,?_⟩
  intro a
  change e (QuotientGroup.mk' H a) = 1 ↔ _
  rw [← map_one e,e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff _

end NormClasses
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}


namespace NormClasses


def InQuotient {G T : Type u} [CommGroup G] [TopologicalSpace G] [Group T]
    (H : Subgroup G) (C : (G → T) → Prop) : Prop :=
  IsOpen (H : Set G) ∧
    ∃ e : (G ⧸ H) ≃* T, C (fun a ↦ e (QuotientGroup.mk' H a))

theorem InQuotient.pull {G T : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group T] {H : Subgroup G} {C : (G → T) → Prop}
    (h : InQuotient H C) :
    ∃ r : G →* T, IsLocallyConstant r ∧ Function.Surjective r ∧ C r ∧
       ∀ a, r a = 1 ↔ a ∈ H := by
  obtain ⟨ho,e,he⟩ := h
  obtain ⟨r,hl,hs,hq,hk⟩ := fromQuotient H ho e
  have hr : ⇑r = fun a ↦ e (QuotientGroup.mk' H a) := funext hq
  exact ⟨r,hl,hs,hr.symm ▸ he,hk⟩

end NormClasses
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}


namespace NormClasses

/-- Global class field theory in quotient form for a system of local reciprocity
maps. We use the geometric convention at every finite place. -/
structure ClassFieldTheorems (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  symbol : ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (Z : FieldView K L), commutative K L →
    InQuotient (T:=(L ≃ₐ[K] L)) (image K L) (fun e ↦
      ∀ (v : Place K) (x : (panel v).Fˣ) (σ : GK K),
        projection (GK K) σ = P.contribution v x →
        e (project K (finitePart K (slot v x))) =
          Step.restriction Z σ)
  existence : ∀ (D : Subgroup (classes K)), D.FiniteIndex → IsOpen (D : Set (classes K)) →
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L), commutative K L ∧ D = image K L

end NormClasses
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}


namespace NormClasses


set_option maxHeartbeats 720000

theorem ClassFieldTheorems.artin [IsGalois K L] (H : ClassFieldTheorems P K)
    (Z : FieldView K L) (hc : commutative K L) :
    ∃ r, Artin P Z r ∧ ∀ a, r (project K a) = 1 ↔ PrincipalNorm L a := by
  obtain ⟨r,hl,hr,hq,hk⟩ := (H.symbol L Z hc).pull
  exact ⟨r,⟨hl,hr,hq⟩,fun a ↦ (hk _).trans (project_mem a)⟩

end NormClasses
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}


namespace NormClasses


set_option maxHeartbeats 490000
theorem ClassFieldTheorems.normGroups (H : ClassFieldTheorems P K) (hP : P.SingleField) :
    NormSubgroups K := by
  constructor
  · intro L _ _ _ _ Z ha
    obtain ⟨r,hr,hk⟩ := H.artin Z ha
    exact ⟨r,hr.prime_tests ha hP.norm,hk⟩
  · intro D hi hc
    letI := hi
    obtain ⟨L,f,n,b,h,ha,rfl⟩ := H.existence D hi
      (D.isOpen_of_isClosed_of_finiteIndex hc)
    exact ⟨L,f,n,b,h,ha,fun a ↦ project_mem a⟩

end NormClasses
end Global
end Infinity

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : LocalDictionaries d.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ.flags W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ.flags W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.SingleLabelData (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_global_quotients : Boston.Inertial.{u,u} :=
  torsion_from_crystalline_residues d Λ W E₁ L T U iC m₁
    (fun K _ _ ↦ (B K).normGroups d.fields.test) P hs hf hx
    hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem away_from_global_quotients : Boston.FiniteImage.{u,u} :=
  away_from_crystalline_residues d Λ W E₁ L T U iC m₁
    (fun K _ _ ↦ (B K).normGroups d.fields.test) P hs hf hx
    hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem statements_from_global_quotients : Boston.FullResults.{u} :=
  statements_from_crystalline_residues d Λ W E₁ L T U iC m₁
    (fun K _ _ ↦ (B K).normGroups d.fields.test) P hs hf hx
    hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem witt_from_global_quotients : Deformation.FullWittCorollary.{u} :=
  witt_from_crystalline_residues d Λ W E₁ L T U iC m₁
    (fun K _ _ ↦ (B K).normGroups d.fields.test) P hs hf hx
    hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- ProjectiveBetti
section





/-! # Both Fermat fibres from the diagonal group modulo homotheties -/

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 68000
open SinglePlace.Middle Diamond
namespace ProjectiveBetti
variable {K α W E : Type u} [Field K] [Field E] [Fintype α] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ}

def constant (α : Type u) (m : ℕ) (K : Type u) [Field K] :
    rootsOfUnity m K →* (α → rootsOfUnity m K) where
  toFun z _ := z
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev GroupModScalars (α : Type u) (m : ℕ) (K : Type u) [Field K] :=
  (α → rootsOfUnity m K) ⧸ (constant α m K).range

abbrev project (α : Type u) (m : ℕ) (K : Type u) [Field K] :=
  QuotientGroup.mk' (constant α m K).range

theorem scalar_value (j : K →+* E) (t : α → ZMod m) (z : rootsOfUnity m K) :
    Diamond.value (label j t) (constant α m K z) =
      Dwork.DualPair.Integral.Diagonal.eigenvalue j (∑ i, t i) z := by
  have e := Ground.Projective.FermatRank.ScalarChange.scalar t z
  change j (Diamond.value (label (RingHom.id K) t) (fun _ ↦ z)) = _
  rw [e]
  rfl

end ProjectiveBetti
end BUFM.PositiveBG.RealCohomology.Descent
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 68000
open SinglePlace.Middle Diamond
namespace ProjectiveBetti
variable {K α W E : Type u} [Field K] [Field E] [Fintype α] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ}

theorem neutral {t : α → ZMod m} (j : K →+* E) (h : ∑ i, t i = 0) :
    (constant α m K).range ≤ (label j t).ker := by
  rintro _ ⟨z,rfl⟩
  apply Units.ext
  change Diamond.value (label j t) (constant α m K z) = 1
  rw [scalar_value,h]
  change j (z.val.val ^ (0:ZMod m).val) = 1
  rw [ZMod.val_zero,pow_zero,map_one]

theorem neutral_iff (j : K →+* E) (hz : IsPrimitiveRoot ξ m) (t : α → ZMod m) :
    (constant α m K).range ≤ (label j t).ker ↔ ∑ i, t i = 0 := by
  refine ⟨fun h ↦ ?_,neutral j⟩
  apply injective_of_differences (separates j.injective hz)
  ext z
  rw [← scalar_value]
  have hc : label j t (constant α m K z) = 1 := h ⟨z,rfl⟩
  change (label j t (constant α m K z)).val = j (z.val.val ^ (0:ZMod m).val)
  rw [hc,Units.val_one,ZMod.val_zero,pow_zero,map_one]

def character (j : K →+* E) (t : α → ZMod m) (ht : ∑ i, t i = 0) :
    GroupModScalars α m K →* Eˣ :=
  QuotientGroup.lift _ (label j t) (neutral j ht)

end ProjectiveBetti
end BUFM.PositiveBG.RealCohomology.Descent
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 68000
open SinglePlace.Middle Diamond
namespace ProjectiveBetti
variable {K α W E : Type u} [Field K] [Field E] [Fintype α] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ}

theorem characters [CharZero E] [IsAlgClosed E] (j : K →+* E) (hz : IsPrimitiveRoot ξ m) :
    Function.Bijective (fun t : {a : α → ZMod m // ∑ i, a i = 0} ↦ character j t.1 t.2) := by
  constructor
  · intro t u e
    apply Subtype.ext
    apply label_injective j hz
    exact MonoidHom.ext fun z ↦ DFunLike.congr_fun e (project α m K z)
  · intro χ
    obtain ⟨t,ht⟩ := (label_bijective j hz).surjective (χ.comp (project α m K))
    have hs : ∑ i, t i = 0 := by
      apply (neutral_iff j hz t).mp
      rw [ht]
      intro x hx
      change χ (project α m K x) = 1
      have e : project α m K x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      rw [e,map_one]
    refine ⟨⟨t,hs⟩,MonoidHom.ext fun z ↦ ?_⟩
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (constant α m K).range z
    exact DFunLike.congr_fun ht x

end ProjectiveBetti
end BUFM.PositiveBG.RealCohomology.Descent
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 68000
open SinglePlace.Middle Diamond
namespace ProjectiveBetti
variable {K α W E : Type u} [Field K] [Field E] [Fintype α] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ}

def pull (a : GroupModScalars α m K →* Matrix W W ℤ) :=
  a.comp (project α m K)

theorem weight_pull (a : GroupModScalars α m K →* Matrix W W ℤ)
    (j : K →+* E) (t : α → ZMod m) (ht : ∑ i, t i = 0) :
    Diamond.weight (linear (bettiAt E (pull a))) (label j t) =
      Diamond.weight (linear (bettiAt E a)) (character j t ht) := by
  apply Submodule.ext
  intro x
  constructor
  · intro hx z
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (constant α m K).range z
    exact hx y
  · exact fun hx y ↦ hx (project α m K y)

theorem nonprojective (a : GroupModScalars α m K →* Matrix W W ℤ)
    (j : K →+* E) (hz : IsPrimitiveRoot ξ m) (t : α → ZMod m) (ht : ∑ i, t i ≠ 0) :
    Diamond.weight (linear (bettiAt E (pull a))) (label j t) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hn
  apply ht
  apply (neutral_iff j hz t).mp
  intro z h
  have e : project α m K z = 1 := (QuotientGroup.eq_one_iff _).mpr h
  have hy := hx z
  change linear (bettiAt E a) (project α m K z) x = _ at hy
  rw [e,map_one,Module.End.one_apply] at hy
  apply Units.ext
  apply smul_left_injective E hn
  exact hy.symm.trans (one_smul E x).symm

end ProjectiveBetti
end BUFM.PositiveBG.RealCohomology.Descent
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 68000
open SinglePlace.Middle Diamond
namespace ProjectiveBetti
variable {K α W E : Type u} [Field K] [Field E] [Fintype α] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ}

def dimensions (a : GroupModScalars α m K →* Matrix W W ℤ) (j : K →+* E) : Prop :=
  ∀ (t : α → ZMod m) (ht : ∑ i, t i = 0),
    finrank E (Diamond.weight (linear (bettiAt E a)) (character j t ht)) =
      if ∀ i, t i ≠ 0 then 1 else 0

theorem dimensions.iff (a : GroupModScalars α m K →* Matrix W W ℤ) (j : K →+* E)
    (hz : IsPrimitiveRoot ξ m) :
    dimensions a j ↔ Ranks (bettiAt E (pull a)) (label j) survives := by
  constructor
  · intro h t
    by_cases ht : ∑ i, t i = 0
    · rw [weight_pull a j t ht,h t ht]
      simp only [survives,ht,and_true]
    · rw [nonprojective a j hz t ht,finrank_bot,if_neg (show ¬survives t from fun u ↦ ht u.2)]
  · intro h t ht
    rw [← weight_pull a j t ht,h t]
    simp only [survives,ht,and_true]

end ProjectiveBetti
end BUFM.PositiveBG.RealCohomology.Descent
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 68000
open SinglePlace.Middle Diamond
namespace ProjectiveBetti
variable {K α W E : Type u} [Field K] [Field E] [Fintype α] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ}

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

/-- A polarized Betti lattice with the projective Fermat action. -/
structure Lattice (K α : Type u) [Field K] [Fintype α] (m : ℕ) [NeZero m] where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  Q : GL W ℤ
  skew : Q.valᵀ = -Q.val
  action : GroupModScalars α m K →* Matrix W W ℤ
  cup : ∀ z, (action z)ᵀ * Q.val * action z = Q.val
  j : K →+* ℂ
  ranks : dimensions action (std.symm.toRingHom.comp j)

attribute [instance] Lattice.fin Lattice.dec

end ProjectiveBetti
end BUFM.PositiveBG.RealCohomology.Descent
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 68000
open SinglePlace.Middle Diamond
namespace ProjectiveBetti
variable {K α W E : Type u} [Field K] [Field E] [Fintype α] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ}

variable {β : Type} [Fintype β]

def coordinates (e : α ≃ β) (m : ℕ) (K : Type u) [Field K] :
    (β → rootsOfUnity m K) →* (α → rootsOfUnity m K) where
  toFun z := z ∘ e
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype α] [NeZero m] [Fintype β] in
theorem coordinates_surjective (e : α ≃ β) :
    Function.Surjective (coordinates e m K) := by
  intro z
  exact ⟨z ∘ e.symm,by funext i; exact congrArg z (e.symm_apply_apply i)⟩

omit [NeZero m] in
theorem value_relabel (e : α ≃ β) (j : K →+* E) (t : β → ZMod m)
    (z : β → rootsOfUnity m K) :
    Diamond.value (label j (t ∘ e)) (coordinates e m K z) = Diamond.value (label j t) z := by
  change j (∏ i : α, Dwork.DualPair.Integral.Diagonal.eigenvalue
    (RingHom.id K) (t (e i)) (z (e i))) = j (∏ i, Dwork.DualPair.Integral.Diagonal.eigenvalue
    (RingHom.id K) (t i) (z i))
  exact congrArg j (Equiv.prod_comp e (fun i ↦
    Dwork.DualPair.Integral.Diagonal.eigenvalue (RingHom.id K) (t i) (z i)))

end ProjectiveBetti
end BUFM.PositiveBG.RealCohomology.Descent
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 68000
open SinglePlace.Middle Diamond
namespace ProjectiveBetti
variable {K α W E : Type u} [Field K] [Field E] [Fintype α] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ}

variable {β : Type} [Fintype β]

theorem dimensions.relabel {a : GroupModScalars α m K →* Matrix W W ℤ}
    {j : K →+* E} (h : dimensions a j) (hz : IsPrimitiveRoot ξ m) (e : α ≃ β) :
    Ranks (bettiAt E ((pull a).comp (coordinates e m K))) (label j) survives := by
  intro t
  have he : Diamond.weight (linear (bettiAt E ((pull a).comp (coordinates e m K)))) (label j t) =
      Diamond.weight (linear (bettiAt E (pull a))) (label j (t ∘ e)) := by
    apply Submodule.ext
    intro x
    constructor
    · intro hx z
      obtain ⟨w,rfl⟩ := coordinates_surjective e z
      rw [value_relabel]
      exact hx w
    · intro hx z
      rw [← value_relabel e j t z]
      exact hx (coordinates e m K z)
  have hp : survives (t ∘ e) ↔ survives t := by
    unfold survives
    change (∀ i, t (e i) ≠ 0) ∧ (∑ i, t (e i)) = 0 ↔ _
    rw [Equiv.sum_comp e, e.surjective.forall]
  rw [he,(dimensions.iff a j hz).mp h (t ∘ e),if_congr hp rfl rfl]

end ProjectiveBetti
end BUFM.PositiveBG.RealCohomology.Descent
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}


open LinePaths.GeometricLine.Base.GeometricPoint



open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

abbrev onFinite (L : ProjectiveBetti.Lattice (AlgebraicClosure K) (ULift.{u} (Fin m)) m) :=
  (pull L.action).comp (ProjectiveBetti.coordinates Equiv.ulift m (AlgebraicClosure K))


structure Reversal (m : ℕ) [NeZero m] (K : Type u) [Field K] where
  L : ProjectiveBetti.Lattice (AlgebraicClosure K) (ULift.{u} (Fin m)) m
  J : Matrix L.W L.W ℤ
  flip : ∀ z, onFinite L z * J = J * onFinite L (z ∘ Fin.rev)
  involution : J * J = 1
  cup : Jᵀ * L.Q.val * J = L.Q.val

def Reversal.betti (X : Reversal m K) : Betti m K where
  W := X.L.W
  Q := X.L.Q
  skew := X.L.skew
  a := (onFinite X.L).comp (diagonals m (AlgebraicClosure K)).subtype
  J := X.J
  flip z := X.flip z.val
  inv := X.involution
  cup z := X.L.cup (ProjectiveBetti.project _ _ _
    (ProjectiveBetti.coordinates Equiv.ulift m (AlgebraicClosure K) z.val))
  perm := X.cup

def Reversal.ranked (X : Reversal m K) (hω : IsPrimitiveRoot ω m) :
    RealLabels.RankedFermat X.betti where
  a := onFinite X.L
  restrict _ := rfl
  j := X.L.j
  ranks := X.L.ranks.relabel (Betti.chosen_primitive hω) Equiv.ulift

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}


open LinePaths.GeometricLine.Base.GeometricPoint



open PlaceRing.DirectArtin

open Descent.ProjectiveBetti
inductive EvenProjective (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (U : Circles Y.betti (s₀.line K m).pr)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.NodalPresentation (Y.ranked hω) U)
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) U)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ T : EvenCovariant (s₀.line K m) U p,
          let X := T.full.system ((hd.deck hω ho).geometric ho)
          (((hd.deck hω ho).geometric ho).prime X).integral.action.smoothTrace (s₀.line K m).sections hω ∧
          (((hd.deck hω ho).geometric ho).prime X).integral.action.completedComparison P M (s₀.line K m).sections hω (Fintype.card ι))

theorem EvenProjective.restrict (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    EvenProjective P s₀ M m K ι ht dim ho he →
    EvenCompletedData P s₀ M m K ι ht dim ho he := by
  rintro ⟨Y,U,hω,hd,h,H⟩
  exact .sheaves Y.betti U hω (Y.ranked hω) hd h H

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}


open LinePaths.GeometricLine.Base.GeometricPoint



open PlaceRing.DirectArtin

open Descent.ProjectiveBetti
def EvenFromProjectiveBetti (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenProjective Q.family.inertiaSystem s₀ M m K ι ht dim ho he


theorem EvenFromProjectiveBetti.restrict {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromProjectiveBetti s₀ M) :
    EvenOverCompletions s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenProjective.restrict _ _ _ _ _ _ _ _ _ _ hQ.2⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover


open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint


open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}


open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil


open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

structure OnProjective (e : ι ≃ Index D.r) (N : Type u) [Field N] where
  L : ProjectiveBetti.Lattice N (Slots (labels D e)) D.m
  i : ι
  C : GL L.W ℤ

def OnProjective.ops (Y : OnProjective e N) (hz : IsPrimitiveRoot ζ D.m) : Operators e hz where
  W := Y.L.W
  J := Y.L.Q
  skew := Y.L.skew
  a := ProjectiveBetti.pull Y.L.action
  cup z := Y.L.cup (ProjectiveBetti.project _ _ _ z)
  j := Y.L.j
  ranks := (dimensions.iff _ _ (anchor_primitive hz)).mp Y.L.ranks
  i := Y.i
  C := Y.C

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover


open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint


open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}


open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil


open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti
inductive OddProjective (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ F : OddCovariant (s₀.line L D.m) R (Y.ops hz) Q 2, F.full.fermatFibre.atFermat ∧
      let X := F.full.covers.levels
      ((hp.turn.comparison X).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ F : OddCovariant (s₀.line L D.m) R (Y.ops hz) Q ℓ, F.full.fermatFibre.atFermat ∧
          let T := F.full.covers.levels
          ((hp.turn.comparison T).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections ∧
          ((hp.turn.comparison T).compared hr hn d).stalk.oneBundle R₀ H₀ h₀ P₀ hn (s₀.line L D.m).sections D₀)

theorem OddProjective.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddProjective R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      ReferenceFermatData R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨R,Y,hb,hp,hi,h₂,H⟩
  exact .sheaves R (Y.ops hz) hb hp hi h₂ H

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover


open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint


open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}


open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil


open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
def OddFromProjectiveBetti (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) 
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddProjective F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e



theorem OddFromProjectiveBetti.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromProjectiveBetti T H) : SingleLabelData T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddProjective.restrict _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : LocalDictionaries d.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ.flags W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ.flags W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromProjectiveBetti (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFromProjectiveBetti.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_projective_betti : Boston.Inertial.{u,u} :=
  torsion_from_global_quotients d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

theorem away_from_projective_betti : Boston.FiniteImage.{u,u} :=
  away_from_global_quotients d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

theorem statements_from_projective_betti : Boston.FullResults.{u} :=
  statements_from_global_quotients d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

theorem witt_from_projective_betti : Deformation.FullWittCorollary.{u} :=
  witt_from_global_quotients d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

end BUFM.PositiveBG

end


end


-- WeakDescent
section





/-! # From weak spherical descent and prescribed level to all good local parameters -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 1830000
set_option synthInstance.maxHeartbeats 129000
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
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 1830000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators

namespace DiscreteFamily
/-- The twists are taken with their multiplicities. No ordering of the summands is chosen. -/
abbrev listOf (Z : DiscreteFamily X K')
    (f : ∀ b : Z.positions, (X.cusps K' (Z.block b.1).a).Rep) (b : Z.positions) : X.Term K' :=
  ⟨(Z.block b.1).a, f b⟩

omit [IsGalois K K'] in
theorem good (Z : DiscreteFamily X K') :
    ∀ᶠ v : Place K' in cofinite, ∀ i : Z.I, ((Z.dataAt i).localAt v).unramified :=
  Filter.eventually_all.mpr fun i ↦ (Z.dataAt i).finite

omit [IsGalois K K'] in
theorem eventually_polynomial {f : ∀ b : Z.positions, (X.cusps K' (Z.block b.1).a).Rep}
    (ht : ∀ b, (X.cusps K' (Z.block b.1).a).RealTwist (Z.block b.1).center
      (f b) (shift (Z.block b.1).b b.2)) :
    ∀ᶠ v : Place K' in cofinite, euler (Finset.univ.val.map (Z.listOf f)) v = Z.polynomial v := by
  filter_upwards [Z.good] with v hv
  rw [euler, Multiset.map_map]
  change ∏ b : Z.positions, localFactor v (Z.listOf f b) = _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  exact Finset.prod_congr rfl (fun j _ ↦ (ht ⟨i,j⟩).finite v (hv i))

end DiscreteFamily

/-- Only a cofinite comparison with the product of the discrete blocks is used. -/
def DiscreteFamily.weakCusp (Z : DiscreteFamily X K') (π : (X.cusps K' n).Rep) : Prop :=
  ∀ᶠ v : Place K' in cofinite, Z.polynomial v = ((X.cusps K' n).finitePart π |>.raw v).val.charpoly

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem langlandsRows.identify_cusp (H : Euler.Factors X) (h : Z.weakCusp π)
    (L : langlandsRows y Z D) : D.label = (((X.cusps K' n).finitePart π).localAt y).label := by
  have he : agreesAtGood (Finset.univ.val.map (Z.listOf L.row)) {⟨n,π⟩} := by
    filter_upwards [DiscreteFamily.eventually_polynomial L.twist, h] with v hv hp
    rw [Euler.product_equiv, hv, hp]
    rw [euler, Multiset.map_singleton, Multiset.prod_singleton]
    rfl
  obtain ⟨W⟩ := agreesAtGood.local_at_every_place H _ he y
  exact Joined.unique (⟨L.iso,L.nil,L.weil⟩ : Joined y (Z.listOf L.row) D) W

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem SphericalTorus.standard.of_label
    {U₀ : localIrrep Q (Reduction.below K y)} {D' : LocalWD.Parameter (reference y) n}
    (h : P.standard y U₀ D) (he : D.label = D'.label) (hu : D'.unramified) :
    P.standard y U₀ D' := by
  obtain ⟨m,hm,_⟩ := LocalWD.Parameter.same_label.mp he
  obtain ⟨_,hs,a,ha,hp⟩ := h
  let f := (LocalWeil.frob (reference y))⁻¹
  let U := toLin' (D'.r f).val
  let V := toLin' (D.r f).val
  let e := (Matrix.GeneralLinearGroup.toLin m).toLinearEquiv
  have hf : e.toLinearMap ∘ₗ U = V ∘ₗ e.toLinearMap := by
    apply LinearMap.ext
    intro x
    change m.val *ᵥ ((D'.r f).val *ᵥ x) = (D.r f).val *ᵥ (m.val *ᵥ x)
    have hm' : (D.r f).val * m.val = m.val * (D'.r f).val := congrArg Units.val (hm f)
    rw [mulVec_mulVec,mulVec_mulVec,hm']
  refine ⟨hu,(e.isSemisimple_iff U V hf).mpr hs,a,ha,?_⟩
  have hc : e.conj U = V := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply]
    exact LinearMap.congr_fun hf x
  rw [← hp,← polynomial_of_matrix,← polynomial_of_matrix]
  change U.charpoly = V.charpoly
  rw [← hc, LinearEquiv.charpoly_conj]

/-- Only the level is required everywhere off the exceptional set.
The polynomial identity defining weak base change may fail at finitely many places. -/
theorem baseChangeRows.torus_of_good (H : Euler.Factors X)
    (L : baseChangeRows P X E T hQ d) (hc : L.family.weakCusp π)
    (hf : ∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype))
    (hu : ∀ y : Place K', Reduction.below K y ∉ S →
      ((X.cusps K' n).finitePart π |>.localAt y).unramified) :
    atTorus P E T hQ d S π := by
  constructor
  · intro v hv
    exact ⟨hf v hv,fun hs ↦ ((L.split v hs).some.identify_cusp H hc).symm⟩
  intro y hy hs
  obtain ⟨W,hW,⟨hr⟩⟩ := L.inert y hs (hf _ hy)
  exact hW.of_label (hr.identify_cusp H hc) (hu _ hy)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem langlandsRows.at_good_center (L : langlandsRows y Z D)
    (hg : ∀ i : Z.I, ((Z.dataAt i).localAt y).unramified) :
    Z.polynomial y = (D.r (LocalWeil.frob (reference y))⁻¹).val.charpoly := by
  let d := fun b : Z.positions ↦ (Z.block b.1).a
  let T : Isobaric.Blocks d ℂ := fun b ↦
    (((X.cusps K' (Z.block b.1).a).finitePart (L.row b)).raw y).val
  rw [polynomial_by_blocks (d:=d) _ T L.iso (L.weil (LocalWeil.frob (reference y))⁻¹),Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
    ((L.twist ⟨i,j⟩).finite y (hg i)).symm

omit [IsGalois K K'] in
theorem DiscreteFamily.conjugate_on_good (Z : DiscreteFamily X K')
    (hc : ActsAsConjugation c) :
    ∀ᶠ v : Place K' in cofinite, Z.polynomial (Conjugation.moved c.toRingEquiv v) =
        ∏ i : Z.I, dualBlockPoly v (Z.block i).b ((Z.dataAt i).raw v) := by
  have hu := Filter.eventually_all.mpr (fun i ↦ (Z.block i).csd c hc)
  filter_upwards [hu] with v hv
  exact Finset.prod_congr rfl fun i _ ↦ hv i

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem langlandsRows.inverse_at_good_center (L : langlandsRows y Z D)
    (hg : ∀ i : Z.I, ((Z.dataAt i).localAt y).unramified) :
    (∏ i : Z.I, dualBlockPoly y (Z.block i).b ((Z.dataAt i).raw y)) =
      (D.r (LocalWeil.frob (reference y))⁻¹)⁻¹.val.charpoly := by
  let d := fun b : Z.positions ↦ (Z.block b.1).a
  let T : Isobaric.Blocks d ℂ := fun b ↦
    (((X.cusps K' (Z.block b.1).a).finitePart (L.row b)).raw y)⁻¹.val
  have hf : ∀ x b, L.iso ((D.r (LocalWeil.frob (reference y))⁻¹)⁻¹.val *ᵥ x) b =
      T b *ᵥ L.iso x b := by
    intro x b
    have hu := L.weil ((LocalWeil.frob (reference y))⁻¹)⁻¹ x b
    rw [map_inv, map_inv (((X.cusps K' (Z.block b.1).a).finitePart (L.row b)).localAt y).r] at hu
    exact hu
  rw [polynomial_by_blocks (d:=d) _ T L.iso hf,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  rw [OrdinaryDual.transpose]
  let M := (Z.dataAt i).raw y
  have hm : (((X.cusps K' (Z.block i).a).finitePart (L.row ⟨i,j⟩)).raw y).val.charpoly =
      (LocalWD.scaledUnit (LocalWD.normPower y (shift (Z.block i).b j)) M).val.charpoly :=
    (L.twist ⟨i,j⟩).finite y (hg i)
  exact (TracePairing.inverse_characteristic hm).symm

/-- Spherical base change off a finite set. At split places the opposite
factor is the contragredient. No monodromy data are specified here. -/
def almostSpherical (P : SphericalTorus Q) (E : Arithmetic.{u})
    (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q) (d : localSource Q)
    (c : K' ≃ₐ[ℚ] K') (π : (X.cusps K' n).Rep) : Prop :=
  ∀ᶠ y : Place K' in cofinite,
    let q := (((X.cusps K' n).finitePart π).raw y).val.charpoly
    (∃ (v : Place K) (hs : Completions.SplitAt J v),
      let z := selectedPrime J v
      let G := pull E hs (sourceParameter T hQ hs (d.parts v)) z (above_selected J v)
      let M := G.r (LocalWeil.frob (reference z))⁻¹
      (y = z ∧ M.val.charpoly = q) ∨
        (y = Conjugation.moved c.toRingEquiv z ∧ M⁻¹.val.charpoly = q)) ∨
    (¬Completions.SplitAt J (Reduction.below K y) ∧
      HasFixed ((d.parts (Reduction.below K y)).r.comp (Q.B.K (Reduction.below K y)).subtype) ∧
      ∃ a, P.represents (Reduction.below K y) (d.parts (Reduction.below K y)) a ∧
        standardPolynomial a = q)

omit [IsGalois K K'] in
theorem DiscreteFamily.goodBelowConjugate (Z : DiscreteFamily X K') (hc : ActsAsConjugation c) :
    ∀ᶠ w : Place K' in cofinite, ∀ v, w = Conjugation.moved c.toRingEquiv v →
      (∀ i : Z.I, ((Z.dataAt i).localAt v).unramified) ∧
      Z.polynomial w = ∏ i : Z.I, dualBlockPoly v (Z.block i).b ((Z.dataAt i).raw v) := by
  have hb := eventually_cofinite.mp (Z.good.and (Z.conjugate_on_good hc))
  have hi := hb.image (Conjugation.moved c.toRingEquiv)
  filter_upwards [hi.compl_mem_cofinite] with w hw
  intro v he
  subst w
  exact of_not_not fun h ↦ hw ⟨v,h,rfl⟩

theorem baseChangeRows.weak_of_almost (L : baseChangeRows P X E T hQ d)
    (hc : ActsAsConjugation c) (hw : almostSpherical P E T hQ d c π) :
    L.family.weakCusp π := by
  filter_upwards [hw, L.family.good, L.family.goodBelowConjugate hc] with y hy hg ho
  rcases hy with ⟨v,hs,he⟩ | ⟨hs,hf,a,ha,hq⟩
  · obtain ⟨M⟩ := L.split v hs
    rcases he with ⟨hy',hq⟩ | ⟨hy',hq⟩
    · subst y
      exact (M.at_good_center hg).trans hq
    · obtain ⟨hf,h₁⟩ := ho _ hy'
      exact h₁.trans ((M.inverse_at_good_center hf).trans hq)
  obtain ⟨W,⟨_,_,b,hb,hp⟩,⟨M⟩⟩ := L.inert y hs hf
  exact (M.at_good_center hg).trans (hp.trans (((P.orbit _ ((localSetoid Q _).refl (d.parts (Reduction.below K y))) hb ha).same.symm).trans hq))

/-- The fixed level is retained, while the unramified comparison is now cofinite. -/
def almostAtLevel (P₁ : SphericalTorus Q) (X : LocalWD.Catalogue.{u})
    (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂)
    (hQ : usualCharts Q) : Prop :=
    ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
    ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
    ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
    (∀ s, ActsAsConjugation s → (X.cusps K' n).move s π = (X.cusps K' n).dual π) →
    (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
    ∃ d : localSource Q, (∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype)) ∧
      (∃ c, ActsAsConjugation c ∧ almostSpherical P₁ E T hQ d c π) ∧
      ∃ s : Multiset (X.Term K'), agreesAtGood s {⟨n,π⟩} ∧
        ∀ τ z, (s.map (infinitesimalFactor τ z)).prod = hcValue (d.a τ) z

def classRowsAtGood (X : LocalWD.Catalogue.{u}) (E : Arithmetic.{u})
    (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q) : Prop :=
  ∃ I₀ : InertTransforms Q,
    (∀ i : Copy.Spectrum Q, atOneCopy X E T hQ I₀ i) ∧
      almostAtLevel I₀.torus X E T hQ

theorem classRowsAtGood.everywhere (H : Euler.Factors X)
    (hi : respectsIsomorphisms T) (h : classRowsAtGood X E T hQ) :
    classRows X E T hQ := by
  obtain ⟨I₀,hc,hd⟩ := h
  refine ⟨I₀,hc,?_⟩
  intro S ℓ hS U hU π hcm hw hπ hp
  obtain ⟨d,hf,⟨c,ha,he⟩,s,hs,harch⟩ := hd hS U hU π hcm hw hπ hp
  have hz := agreesAtGood.archimedean H hw hs d.dominant harch
  let V := d.scalar hz
  obtain ⟨L⟩ := (hc V.index).pass hi
  have h₀ : (localSource.ofCopy V).a = d.a := by
    funext τ i
    exact (hz τ i).symm
  let L' := L.change (d':=d) hi h₀ (fun v ↦ (d.occurs hz v).identify.symm)
  exact ⟨d,L'.torus_of_good H (L'.weak_of_almost ha he) hf hp,s,hs,harch⟩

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
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 510000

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
variable {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical


variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}


def WeakAtRank (X : LocalWD.Catalogue.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂)
    (f : Eligible J) (hn : 0 < n) : Prop :=
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  ∀ b : Nonempty (Definite.Setup J), classRowsAtGood X E T
    (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

theorem WeakAtRank.everywhere {B : Definite.BorelTheorem E} {f : Eligible J}
    {hn : 0 < n} (m : Euler.Factors X) (hi : respectsIsomorphisms T)
    (h : WeakAtRank X B T f hn) :
    ClassAtRank X B T f hn := by
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  exact fun b ↦ (h b).everywhere m hi

open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

def weakPerClass (W : SatakeChoice.System.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n, WeakAtRank W.packets.spectrum.catalogue B T f hn

theorem weakPerClass.everywhere {H : Definite.BorelTheorem E}
    (m : SatakeChoice.Independence W) (hi : respectsIsomorphisms T)
    (h : weakPerClass W H T) : baseChangePerClass W H T := by
  intro F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  exact fun n hn ↦ (h J f n hn).everywhere m.products hi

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
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
open PlaceRing.DirectArtin

def transferAtGood (W : CuspidalData.{u}) : Prop :=
  W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        weakPerClass W.system H W.correspondence


theorem transferAtGood.everywhere {W : CuspidalData.{u}}
    (m : SatakeChoice.Independence W.system) (h : W.transferAtGood) :
    W.transferForGivenSymbols := by
  obtain ⟨hc,b,hb,hQ⟩ := h
  exact ⟨hc,b,hb,fun E H ↦ weakPerClass.everywhere (H:=H) m (degreeOneLaw.isomorphic hc.naturality) (hQ E H)⟩

end CuspidalData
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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : LocalDictionaries d.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ.flags W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ.flags W).core.transferAtGood)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromProjectiveBetti (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFromProjectiveBetti.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_weak_descent : Boston.Inertial.{u,u} :=
  torsion_from_projective_betti d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP (hL.everywhere m₁)
    hr
    A S T₀ g c' a₀ r e M

theorem away_from_weak_descent : Boston.FiniteImage.{u,u} :=
  away_from_projective_betti d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP (hL.everywhere m₁)
    hr
    A S T₀ g c' a₀ r e M

theorem statements_from_weak_descent : Boston.FullResults.{u} :=
  statements_from_projective_betti d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP (hL.everywhere m₁)
    hr
    A S T₀ g c' a₀ r e M

theorem witt_from_weak_descent : Deformation.FullWittCorollary.{u} :=
  witt_from_projective_betti d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP (hL.everywhere m₁)
    hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end
