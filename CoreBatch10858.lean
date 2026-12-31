import CoreBatch10856
import CoreBatch10854
import CoreBatch10503
import CoreBatch10469


-- Extended755.E156
section



/-! # The initial cuspidal pair with one transfer per scalar class -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published

theorem class_starts_from_transfer_once_per_scalar_class
    (W : Published.CuspidalData.{u})
    (E₁ : Published.FiniteRingsAt W.symbols)
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withClassTransfer)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenNodalFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_inert_subquotients_on_one_spectrum W E₁.on_cochains U iC m₁ B B₁ Φ hΦ hP hS (hL.inert m₁)
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E179
section



/-! # The initial cuspidal pair using the geometric fibre functor on the open line -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published

theorem class_starts_from_the_geometric_fibre_functor_on_the_open_line
    (W : Published.CuspidalData.{u})
    (E₁ : Published.FiniteRingsAt W.symbols)
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withClassTransfer)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenNodalFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_inert_subquotients_on_one_spectrum W E₁.on_cochains U iC m₁ B B₁ Φ hΦ hP hS (hL.inert m₁)
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀
      LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites g c' a₀ r (fun h _ ↦ e h) M

end BUFM.PositiveBG

end
end


-- Extended755.E211
section



/-! # The initial cuspidal pair using the integral lattice class number theorem -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published

theorem class_starts_from_the_integral_lattice_class_number_theorem
    (W : Published.CuspidalData.{u})
    (E₁ : Published.FiniteRingsAt W.symbols)
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withClassTransfer)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenNodalFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_inert_subquotients_on_one_spectrum W E₁.on_cochains U iC m₁ B
    PlaceRing.Definite.Adelic.class_numbers Φ hΦ hP hS (hL.inert m₁)
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀
      LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites g c' a₀ r (fun h _ ↦ e h) M

end BUFM.PositiveBG

end
end


-- Extended755.E246
section


/-! # The initial cuspidal pair for the revision with the Bruhat filtration -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published

theorem class_starts_from_the_normalized_bruhat_filtration
    (W : Published.CuspidalData.{u})
    (E₁ : Published.FiniteRingsAt W.symbols)
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withClassTransfer)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenNodalFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_inert_subquotients_on_one_spectrum W E₁.on_cochains U iC m₁ B
    PlaceRing.Definite.Adelic.class_numbers Φ hΦ hP hS (hL.inert m₁)
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀
      LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites g c' a₀ r (fun h _ ↦ e h) M

end BUFM.PositiveBG

end
end


-- Extended755.E248
section


/-! # Retaining the given spectrum and finite parameter table in the initial construction. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SameSpectrum
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published
def InitialAt (Y : Intrinsic.{u}) (V : Y.data.WeilTable)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u}) : Prop :=
  InitialSources Y.data.packets D ∧ Theorems Y.data.space ∧
    Y.data.Comparisons V ∧ Y.data.LinearSide V D ∧ ClassStarts Y.data V D

/-- The labels, cuspidal classes and finite parameter table are read from
the specified spectrum on both sides. -/
def InitialFor (W : LocalWD.Polar.Spectra.{u}) : Prop :=
  ∃ (E : ArtinInputs.{u}) (D : Marking.Ambient.Projection.DefiniteCatalogue.{u}),
    InitialAt (W.catalogue.intrinsic E) (W.catalogue.table E) D

theorem InitialFor.forget {W : LocalWD.Polar.Spectra.{u}} (h : InitialFor W) :
    ClassStartsOnOneSpectrum.{u} := by
  obtain ⟨E,D,H⟩ := h
  exact ⟨_,_,D,H⟩

end BUFM.PositiveBG.SameSpectrum
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SameSpectrum
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published
theorem initial_from_local_components
    (E : DualityInputs.{u})
    (Y : Intrinsic.{u})
    (iC : Y.data.Cyclic)
    (m₁ : Theorems Y.data.space)
    (hB : Y.data.Twisting)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (R₁ : PlaceRing.ReciprocitySystem.{u})
    (R₂ : PlaceRing.LocalWeil.Reciprocity R₁)
    (W₁ : Y.data.WeilTable)
    (G : Induction.GlobalReciprocity R₂)
    (I : Induction.CMNorm.QuadraticReciprocity.{u})
    (Z : Intrinsic.TameChoices.{u})
    (hr : Y.ComponentWeights W₁ Z)
    (hD : Y.data.LinearSide W₁ D)
    (Φ : RationalTheory.{u})
    (A : Potential.BLGGT Φ Y)
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u})
    (T₀ : Dwork.Transvections.Classification.{u})
    (hT : Hodge.TateFixed.LocalTate.{u})
    (hc : RayAvatar.ClassFieldTheorem.{u})
    (g : CharacterPair.KatzFamilies Φ.rings)
    (c : Y.data.IdelicLines G.fields)
    (c' : Y.data.PrimeInduction)
    (O : Y.OrdinaryClasses)
    (R₃ : OrdinaryGrading.CyclotomicNorm R₁)
    (a₀ : LargeResidual.LargePrimeTheorem.{u})
    (a₁ : O.ofGalois R₁ W₁)
    (r : O.lifting R₁ W₁)
    (R₄ : OrdinaryGrading.InertiaPeriods Φ)
    (e : RealCohomology.GradedFamilies Φ R₁)
    (M : Specialization.MoretBailly.{u}) :
    InitialAt Y W₁ D := by
  let hr_at251 : Y.WDWeights W₁ Z := hr.localData
  let hr_at252 : Y.SignedWeights W₁ := hr_at251.signed
  let R₄_at253 : OrdinaryGrading.CrystallineOrdinary Φ R₁ := R₄.ordinary R₃
  let g_at254 : CharacterPair.WholeFibreFamilies Φ.rings := g.whole
  let g_at255 : CharacterPair.IntegralFamilies Φ.rings := g_at254.integral
  let e_at255 : RealCohomology.CrystallineFamilies Φ R₁ := e.crystalline
  let hr_at264 : Y.AllWeights W₁ := hr_at252.forget
  let I_at271 : Induction.IdeleBase.CharacterLaws.{u} := Induction.CMNorm.characters I G
  let I_at272 : Induction.IdeleOrder.RealModuli.{u} := I_at271.moduli
  let I_at273 : Induction.CMModulus.{u} := I_at272.complete G
  let I_at274 : Induction.ModulusLaws G.fields := I_at273.laws E.serre G
  let O_at275 : Seed.OrdinarySpectrum Y.data.forms := O.spectrum
  let a₁_at275 : Seed.FromGradedGalois R₁ O_at275 Y.data.tower.space := a₁.graded (E.serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) hr_at264
  let r_at275 : Seed.GradedLifting R₁ O_at275 := r.graded (E.serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) hr_at264
  let hr_at276 : Y.Attachments W₁ := hr_at264.attachments
  let hr_at277 : Y.data.Comparisons W₁ := hr_at276.comparisons hB
  let w_at277 : Potential.Attachment Y.data.forms := hr_at276.attachment (E.serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal)
  let Y_at278 : Classes.{u} := Y.data
  let A_at278 : Potential.FiniteCoefficientTrace Φ Y_at278.forms := A.finiteTrace
  let G_at279 : Induction.FieldSymbols.{u} := G.fields
  let nc_at279 : OrdinaryGrading.Compatible G_at279 R₁ := G.compatible
  let nc_at280 : Y_at278.NormComparisons G_at279 := nc_at279.norms R₃
  let E_at281 : SerreInputs.{u} := E.serre
  let I_at282 : Induction.IdelicLaws G_at279 := I_at274.ideles E_at281
  let I_at283 : Induction.FieldwiseLaws G_at279 := I_at282.fieldwise
  let c_at284 : Y_at278.GeometricArtin := c.geometric nc_at280
  let I_at284 : Induction.ReciprocityLaws.{u} := I_at283.laws
  let f₀_at285 : ∀ (D : Type u) [Field D] [NumberField D], Induction.FiniteUnits.CompletionLaws D := Induction.FiniteUnits.completion_laws
  let e_at286 : RealCohomology.AmbientFamilies.{u} := e_at255.ambient R₃ R₄_at253
  let a₁_at288 : Seed.FromOrdinaryGalois O_at275 Y_at278.tower.space := a₁_at275.exponents R₃
  let r_at288 : Seed.OrdinaryTheorem O_at275 := r_at275.exponents R₃
  let Φ_at289 : Rings.{u} := Φ.rings
  let A_at289 : Potential.GaloisTraceTheorem Φ_at289 Y_at278.forms := A_at278.apply
  let M_at290 : Specialization.Approximation.{u} := M.approximation
  let hT_at291 : Hodge.TateVanishing.{u} := hT.all_completions
  let hr_at293 : BaseChange.LocalComparison.Common.AmbientFamilies Y_at278.packets D := Y_at278.ambient_families (E_at281.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) m₁ hr_at277 hD
  let c_at294 : Y_at278.GlobalReciprocity := Y_at278.global_reciprocity c_at284 f₀_at285
  let c_at295 : Y_at278.IdelicCorrespondence := Y_at278.idelic_correspondence c_at294
  let c_at296 : Y_at278.RankOneReciprocity := Y_at278.rank_one_reciprocity c_at295
  let c_at297 : Y_at278.tower.hecke := Y_at278.hecke_class (E_at281.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) c_at296
  let c'_at298 : Y_at278.WeakInduction := Y_at278.weak_induction hB.toWeights c'
  let c'_at299 : Y_at278.tower.induction := Y_at278.induction c'_at298
  let Z_at300 : Induction.CyclicTransfer.Catalogue Y_at278.forms := Y_at278.tower
  let hZ₂_at300 : RealModels Y_at278.space Y_at278.forms Z_at300.space := Y_at278.real_models (E_at281.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal)
  let C_at301 : BaseChange.Satake.Catalogue.{u} := Y_at278.packets
  let iC_at301 : C_at301.WeakOperations := Y_at278.operations m₁ iC hB hc
  let X_at301 : Spaces.{u} := Y_at278.space
  let dC_at301 : Identification X_at301 C_at301 := Y_at278.identify m₁
  let B_at301 : SinglePlace.Form.Catalogue.{u} := Y_at278.forms
  let hB_at301 : B_at301.Twist := hB.forms
  let h_at301 : B_at301.Identification C_at301 := Y_at278.forms_identification hB.toWeights
  let hc_at301 : RayAvatar.Reciprocity.{u} := hc.reciprocity
  let hr_at302 : BaseChange.LocalComparison.Common.Families C_at301 D := hr_at293.usual
  let iC_at303 : C_at301.Operations := iC_at301.strong hr_at302 (E_at281.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) E_at281.split
  let g_at304 : CharacterPair.EquivariantFamilies Φ_at289 := g_at255.pencil
  let E_at305 : LocalizationInputs.{u} := E_at281.localization
  let E_at306 : LocalInputs.{u} := E_at305.localData
  let E_at307 : GeometricInputs.{u} := E_at306.geometric
  let E_at308 : StandardInputs.{u} := E_at307.standard
  let A_at309 : PotentialTheorem (theory Φ_at289 B_at301.automorphy) := Potential.potential (E_at308.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) E_at308.split w_at277 A_at289
  let r_at310 : Z_at300.space.TraceLifting := Seed.trace_lifting a₀ a₁_at288 r_at288
  let r_at311 : Z_at300.space.Lifting := r_at310.full (E_at308.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) E_at308.split (h_at301.realSystems hr_at302 (E_at308.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal))
  let dC_at312 : C_at301.DualityLaws := BaseChange.Satake.Cuspidal.duality m₁ dC_at301
  let hZ₂_at312 : Z_at300.space.realCriterion := BaseChange.Satake.Cuspidal.seed (E_at308.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) m₁ hZ₂_at300
  let E_at313 : ClassicalInputs.{u} := E_at308.classical
  let G_at314 : Incidence.FlagFamily.FlagSpace.Affine.Projectivity.{u} := Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity
  let e_at316 : RealCohomology.OrdinaryFamilies.{u} := RealCohomology.AmbientFamilies.ordinary e_at286
  let g_at317 : CharacterPair.BettiFamilies Φ_at289 := CharacterPair.EquivariantFamilies.betti g_at304
  let g_at318 : CharacterPair.PencilFamilies Φ_at289 := CharacterPair.BettiFamilies.pencils g_at317
  let hr_at319 : C_at301.cmForms.fullLanglands D := hr_at302.full (E_at313.arithmetic.bounds.criteria.inputs.derive G_at314 Incidence.Completion.at_maximal)
  let h_at319 : B_at301.CmSystems C_at301.allForms := h_at301.cmSystems hr_at302 (E_at313.arithmetic.bounds.criteria.inputs.derive G_at314 Incidence.Completion.at_maximal)
  let r'_at319 : B_at301.RealSystems C_at301.allForms := h_at301.realSystems hr_at302 (E_at313.arithmetic.bounds.criteria.inputs.derive G_at314 Incidence.Completion.at_maximal)
  have h₀ := initial_from_normalized_components E_at313 G_at314 C_at301 iC_at303 dC_at312 D hr_at319
    Φ_at289 B_at301 A_at309 S T₀ hT_at291 hB_at301
    h_at319 hc_at301 g_at318 Z_at300 c_at297 c'_at299 hZ₂_at312
    r_at311 r'_at319 I_at284 e_at316 M_at290
  exact ⟨h₀,m₁,hr_at277,hD,h₀.class_starts m₁ hr_at277 hD⟩

end BUFM.PositiveBG.SameSpectrum
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SameSpectrum
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published
theorem initial_from_period_comparisons
    (P : PlaceRing.DirectArtin.LocalSymbols.{u})
    (E₁ : ShiftedSources P.family)
    (W : LocalWD.Polar.Spectra.{u})
    (U₀ : LocalWD.UnitaryClasses W.catalogue)
    (iC : LocalWD.Polar.Cyclic W U₀)
    (m₁ : W.catalogue.TraceLaws)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K], P.FiniteLaw K)
    (hN : P.NormLaw)
    (U : LocalWD.Polar.Operations W P.family.weilSystem)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.RawSystems P.family)
    (hr : LocalWD.Polar.RawAttachment ((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin W U hP)
    (hD : ∀ E, (W.catalogue.intrinsic E).data.LinearSide (W.catalogue.table E) D)
    (Φ : RationalTheory.{u})
    (A : Potential.BLGGT Φ (W.catalogue.intrinsic ((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin))
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u})
    (T₀ : Dwork.Transvections.Classification.{u})
    (hT : Hodge.TateFixed.Inertial.Tate.{u})
    (g : CharacterPair.EtaleFamilies Φ)
    (c' : U₀.InductionTheorem)
    (a₀ : LargeResidual.LargePrimeTheorem.{u})
    (a₁ : BaseChange.OrdinaryDual.OrdinaryPair.Criterion W P.family.inertiaSystem)
    (r : BaseChange.OrdinaryDual.OrdinaryPair.Lifting W P.family.inertiaSystem)
    (R₄ : OrdinaryGrading.InertiaPeriods Φ)
    (e : RealCohomology.IntegralPencil.EtaleFamilies Φ P.family.inertiaSystem)
    (M : Specialization.MoretBailly.{u}) :
    InitialFor W := by
  let hP_at181 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.FilteredTheories P.family := Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.RawSystems.filtered hP
  let hr_at181 : LocalWD.Polar.FrobeniusAttachment ((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin W U ((hP_at181.periods ((((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin.duality (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split))).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal)).semisimple ((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin) := hr.frobenius ((((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin.duality (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split))).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal)
  let hP_at182 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodTheories P.family := hP_at181.periods ((((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin.duality (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split))).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal)
  let hP_at183 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.SemisimpleTheories P.family.weilSystem := hP_at182.semisimple ((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin
  let hP_at184 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TheoriesAtPrimes P.family.weilSystem := hP_at183.systems
  let hr_at184 : LocalWD.Polar.PlaceAttachment ((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin W U hP_at184 := hr_at181.place
  let m₁_at188 : W.catalogue.Spherical := m₁.spherical
  let g_at189 : CharacterPair.StalkFamilies Φ := g.stalk
  let e_at189 : RealCohomology.IntegralPencil.RankedFamilies Φ P.family.inertiaSystem := e.ranks
  let g_at190 : CharacterPair.RankedFamilies Φ := g_at189.ranks
  let g_at191 : CharacterPair.SplitPeriodFamilies Φ := g_at190.periods
  let e_at191 : RealCohomology.IntegralPencil.IndividualFamilies Φ P.family.inertiaSystem := e_at189.individual
  let hD_at193 : (W.catalogue.intrinsic ((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin).data.LinearSide (W.catalogue.table ((E₁.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.fields.split)).artin) D := hD _
  let E₁_at194 : CompleteFieldSources P.family := E₁.fields
  let hP_at205 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.GeneratorTheories P.family.weilSystem := hP_at184.generators
  let hr_at205 : LocalWD.Polar.CanonicalAttachment ((E₁_at194.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).artin W U (hP_at205.canonical ((((E₁_at194.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).artin.duality (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split))).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) E₁_at194.split (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)) (PlaceRing.DirectArtin.Family.transport hN.base)) := hr_at184.canonical ((((E₁_at194.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).artin.duality (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split))).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) E₁_at194.split (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)) (PlaceRing.DirectArtin.Family.transport hN.base)
  let hP_at206 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.CanonicalTheories P.family.weilSystem := hP_at205.canonical ((((E₁_at194.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).artin.duality (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split))).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) E₁_at194.split (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)) (PlaceRing.DirectArtin.Family.transport hN.base)
  let hP_at207 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.Theories P.family.weilSystem := hP_at206.ordered
  let hr_at207 : LocalWD.Polar.TraceAttachment ((E₁_at194.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split)).artin W U hP_at207 := hr_at205.trace
  let g_at208 : CharacterPair.RationalFamilies Φ.rings := g_at191.rational
  let g_at209 : CharacterPair.IndividualFamilies Φ.rings := g_at208.individual
  let e_at210 : RealCohomology.IntegralPencil.ProjectiveFamilies Φ P.family.inertiaSystem := e_at191.projective
  let B_at211 : ∀ (K : Type u) [Field K] [NumberField K], PlaceRing.DirectArtin.FiniteIdeles P.family K := PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at194.split
  let P_at213 : PlaceRing.DirectArtin.Family.{u} := P.family
  let E₁_at214 : AbsoluteSources P_at213 := E₁_at194.absolute
  let E₁_at215 : CompactSources P_at213 := E₁_at214.compact
  let hr_at216 : LocalWD.Polar.JointAttachment ((E₁_at215.classical B_at211).shared B_at211).artin W U hP_at207 := hr_at207.joint
  let g_at217 : CharacterPair.ComplexFamilies Φ.rings := g_at209.complex
  let E₁_at219 : ClassicalSources P_at213 := E₁_at215.classical B_at211
  let hr_at220 : LocalWD.Polar.AtHighestWeight (E₁_at219.shared B_at211).artin W U := hr_at216.read
  let a₁_at221 : OrdinaryOperators.Criterion (E₁_at219.shared B_at211).artin W P_at213.inertiaSystem := a₁.specialize (E₁_at219.shared B_at211).artin
  let r_at221 : BaseChange.OrdinaryDual.AutomorphicLift (E₁_at219.shared B_at211).artin W P_at213.inertiaSystem (OrdinaryOperators.classes (E₁_at219.shared B_at211).artin W) := r.specialize (E₁_at219.shared B_at211).artin
  let e_at222 : RealCohomology.IntegralPencil.LatticeFamilies Φ P_at213.inertiaSystem := e_at210.lattice
  let e_at223 : RealCohomology.IntegralPencil.OrderFamilies Φ P_at213.inertiaSystem := e_at222.order
  let e_at224 : RealCohomology.IntegralPencil.ComplexFamilies Φ P_at213.inertiaSystem := e_at223.complex
  let g_at225 : CharacterPair.KatzFamilies Φ.rings := g_at217.katz
  let e_at225 : RealCohomology.IntegralPencil.FermatFamilies Φ P_at213.inertiaSystem := e_at224.fermat
  let e_at226 : RealCohomology.IntegralPencil.SizedFamilies Φ P_at213.inertiaSystem := e_at225.sized
  let e_at227 : RealCohomology.IntegralPencil.IntegralFamilies Φ P_at213.inertiaSystem := e_at226.integral
  let e_at228 : RealCohomology.LocalFamilies Φ P_at213.inertiaSystem := e_at227.local_systems
  let E_at229 : ArtinInputs.{u} := (E₁_at219.shared B_at211).artin
  let hr_at229 : LocalWD.Polar.WithPolynomials E_at229 W U := hr_at220.read
  let hT_at229 : Hodge.TateFixed.LocalTate.{u} := hT.local_tate
  let O_at229 : (W.catalogue.intrinsic E_at229).OrdinaryClasses := OrdinaryOperators.classes (E₁_at219.shared B_at211).artin W
  let a₁_at229 : O_at229.ofGalois P_at213.inertiaSystem (W.catalogue.table E_at229) := a₁_at221.on_units
  let r_at229 : O_at229.lifting P_at213.inertiaSystem (W.catalogue.table E_at229) := BaseChange.OrdinaryDual.RegularLifting.specialize_inertia (r_at221.weights (((E₁_at219.shared B_at211).artin.duality (PlaceRing.DirectArtin.Global P_at213 B_at211)).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) m₁_at188 hr_at220) m₁_at188 (Induction.GlobalArtin.Cyclotomy.norm_law (PlaceRing.DirectArtin.Global P_at213 B_at211) (E₁_at219.shared B_at211).artin.split) hT
  let hr_at230 : LocalWD.Polar.OnInertia E_at229 W U := hr_at229.read ((E_at229.duality (PlaceRing.DirectArtin.Global P_at213 B_at211)).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) m₁_at188 (Induction.GlobalArtin.Quadratic.reciprocity (PlaceRing.DirectArtin.Global P_at213 B_at211) E_at229.split)
  let hr_at231 : LocalWD.Polar.Attachment E_at229 W U := hr_at230.attachment
  let Z_at232 : Intrinsic.TameChoices.{u} := BaseChange.LocalComparison.WD.TameCoordinate.family E_at229
  let hr_at232 : (W.catalogue.intrinsic E_at229).ExactWeights (W.catalogue.table E_at229) Z_at232 := hr_at231.read m₁_at188 (Induction.GlobalArtin.Quadratic.reciprocity (PlaceRing.DirectArtin.Global P_at213 B_at211) E_at229.split)
  let X_at233 : LocalWD.Catalogue.{u} := W.catalogue
  let iC_at233 : U₀.Cyclic := iC.transfer (Induction.GlobalArtin.Quadratic.reciprocity (PlaceRing.DirectArtin.Global P_at213 B_at211) E_at229.split) m₁_at188
  let U_at233 : LocalWD.CharacterOperations X_at233 P_at213.weilSystem := U.promote (Induction.GlobalArtin.Quadratic.reciprocity (PlaceRing.DirectArtin.Global P_at213 B_at211) E_at229.split)
  let iC_at234 : X_at233.PrimeBaseChange := iC_at233.baseChange
  let c'_at234 : LocalWD.Step.RelativeInduction X_at233 := c'.relative m₁_at188
  let b₀_at234 : X_at233.AbsoluteTwists := U₀.absolute
  let c'_at235 : X_at233.Induce := c'_at234.induce
  let c'_at236 : (X_at233.intrinsic E_at229).data.PrimeInduction := c'_at235.normalized E_at229 b₀_at234
  let U_at237 : LocalWD.StandardOperations X_at233 P_at213.weilSystem := U_at233.standard
  let c_at237 : (X_at233.intrinsic E_at229).data.IdelicLines (PlaceRing.DirectArtin.Global P_at213 B_at211).global.fields := U_at233.lines E_at229 (PlaceRing.DirectArtin.Global P_at213 B_at211)
  let iC_at238 : (X_at233.intrinsic E_at229).data.Cyclic := iC_at234.normalized E_at229 m₁_at188
  let U_at239 : LocalWD.Operations X_at233 P_at213.weilSystem := U_at237.operations E_at229 (PlaceRing.DirectArtin.Global P_at213 B_at211) m₁_at188
  let hB_at240 : (X_at233.intrinsic E_at229).data.Twisting := U_at239.twisting E_at229
  let Y_at241 : Intrinsic.{u} := X_at233.intrinsic E_at229
  let m₁_at241 : Theorems Y_at241.data.space := m₁_at188.theorems E_at229
  let W₁_at241 : Y_at241.data.WeilTable := X_at233.table E_at229
  let R₁_at242 : PlaceRing.ReciprocitySystem.{u} := P_at213.inertiaSystem
  let R₂_at242 : PlaceRing.LocalWeil.Reciprocity R₁_at242 := P_at213.weilSystem
  let G_at242 : Induction.GlobalArtin.System R₂_at242 := PlaceRing.DirectArtin.Global P_at213 B_at211
  let I_at243 : Induction.CMNorm.QuadraticReciprocity.{u} := Induction.GlobalArtin.Quadratic.reciprocity G_at242 E_at229.split
  let e_at244 : RealCohomology.UntwistedFamilies Φ R₁_at242 := e_at228.untwisted
  let e_at245 : RealCohomology.GradedFamilies Φ R₁_at242 := e_at244.graded
  let R₃_at246 : OrdinaryGrading.CyclotomicNorm R₁_at242 := Induction.GlobalArtin.Cyclotomy.norm_law G_at242 E_at229.split
  let hc_at247 : RayAvatar.ClassFieldTheorem.{u} := Induction.GlobalArtin.RationalModulus.all_rays G_at242 E_at229.split
  let E_at248 : DualityInputs.{u} := E_at229.duality G_at242
  let G_at248 : Induction.GlobalReciprocity R₂_at242 := G_at242.global
  let hr_at249 : Y_at241.LabelledWeights W₁_at241 Z_at232 := hr_at232.localData
  let hr_at250 : Y_at241.ComponentWeights W₁_at241 Z_at232 := hr_at249.localData
  refine ⟨E_at229,D,?_⟩
  exact SameSpectrum.initial_from_local_components E_at248 Y_at241 iC_at238 m₁_at241 hB_at240 D R₁_at242
    R₂_at242 W₁_at241 G_at248 I_at243 Z_at232 hr_at250 hD_at193
    Φ A S T₀ hT_at229 hc_at247 g_at225
    c_at237 c'_at236 O_at229 R₃_at246 a₀ a₁_at229 r_at229
    R₄ e_at245 M

end BUFM.PositiveBG.SameSpectrum
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SameSpectrum
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published
theorem initial_from_the_two_pencils
    (P : PlaceRing.DirectArtin.LocalSymbols.{u})
    (E₁ : LocalFieldSources P)
    (W : LocalWD.Polar.Spectra.{u})
    (U₀ : LocalWD.UnitaryClasses W.catalogue)
    (iC : LocalWD.Polar.PrimeLift P W U₀)
    (m₁ : W.catalogue.TraceLaws)
    (D : LocalWD.SplitPair.DefiniteLabels.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K], P.FiniteLaw K)
    (hN : P.NormLaw)
    (U : LocalWD.Polar.Operations W P.family.weilSystem)
    (Φ : Rational.Models)
    (hΦ : Rational.Valid Φ)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.DegreeSystems (Rational.theory.{u} Φ hΦ) P.family)
    (hS : Hodge.TateFixed.Inertial.senRational)
    (hO : PlaceRing.ComplexOrder.{u})
    (hr : LocalWD.Polar.DegreeAttachment (Rational.theory.{u} Φ hΦ) ((E₁.inertial.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.inertial.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁.inertial.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.split)).artin W U (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.LineSystems.forAttachment (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.SpanningSystems.lines (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.DegreeSystems.spanning hP)) hS hS.vanishing))
    (A : Potential.FormTheorem (Rational.theory.{u} Φ hΦ) (hr.spanning.lines.finite hS).ordinary)
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u})
    (T₀ : Dwork.Transvections.Classification.{u})
    (g : CharacterPair.FermatDegreeFamilies (Rational.theory.{u} Φ hΦ))
    (c' : U₀.ProjectedInduction)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.PolarizedLifting (hr.spanning.lines.finite hS).ordinary)
    (e : RealCohomology.IntegralPencil.SingleCircleFamilies (Rational.theory.{u} Φ hΦ) P.family.inertiaSystem)
    (M : Specialization.CompletedPoints.Theorem.{u}) :
    InitialFor W := by
  let e_at119 : RealCohomology.IntegralPencil.PrimeFamilies (Rational.theory.{u} Φ hΦ) P.family.inertiaSystem := e.primes
  let r_at120 : BaseChange.OrdinaryDual.OrdinaryPair.SphericalLifting (hr.spanning.lines.finite hS).ordinary := r.spherical
  let A_at121 : Potential.SylowTheorem (Rational.theory.{u} Φ hΦ) (hr.spanning.lines.finite hS).ordinary := A.sylow
  let E₁_at123 : InertialSources P := E₁.inertial
  let g_at124 : CharacterPair.ConstantFamilies (Rational.theory.{u} Φ hΦ) := g.constants
  let hP_at125 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.SpanningSystems (Rational.theory.{u} Φ hΦ) P.family := Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.DegreeSystems.spanning hP
  let hr_at125 : LocalWD.Polar.SpanningAttachment (Rational.theory.{u} Φ hΦ) ((E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.split)).artin W U (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.LineSystems.forAttachment (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.SpanningSystems.lines hP_at125) hS hS.vanishing) := hr.spanning
  let g_at126 : CharacterPair.VectorFamilies (Rational.theory.{u} Φ hΦ) := g_at124.vectors
  let r_at128 : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryTheorem (hr_at125.lines.finite hS).ordinary := r_at120.ordinary hO
  let c'_at129 : U₀.RootInduction := c'.roots ((((E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.split)).artin.duality (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.split))).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal)
  let c'_at130 : U₀.LocalInduction := c'_at129.comparison
  let iC_at133 : LocalWD.Polar.Cyclic W U₀ := iC.baseChange B E₁_at123.split
  let A_at134 : Potential.FixedClosureTheorem (Rational.theory.{u} Φ hΦ) (hr_at125.lines.finite hS).ordinary := Potential.SylowTheorem.rank A_at121
  let a₀_at134 : LargeResidual.LargePrimeTheorem.{u} := LargeResidual.WithMaximum.all a₀
  let hP_at135 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.LineSystems (Rational.theory.{u} Φ hΦ) P.family := Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.SpanningSystems.lines hP_at125
  let hr_at135 : LocalWD.Polar.LineAttachment (Rational.theory.{u} Φ hΦ) ((E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at123.pairing.real.brauer.completion.euler.components.closed.height.rational.shifted.fields.split)).artin W U (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.LineSystems.forAttachment hP_at135 hS hS.vanishing) := hr_at125.lines
  let E₁_at136 : PairingSources P := E₁_at123.pairing
  let E₁_at137 : RealSources P := E₁_at136.real
  let E₁_at138 : BrauerSources P := E₁_at137.brauer
  let E₁_at139 : CompletionSources P.family := E₁_at138.completion
  let E₁_at140 : EulerSources P.family := E₁_at139.euler
  let E₁_at141 : ComponentSources P.family := E₁_at140.components
  let hr_at142 : LocalWD.Polar.FiniteAttachment ((E₁_at141.closed.height.rational.shifted.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at141.closed.height.rational.shifted.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at141.closed.height.rational.shifted.fields.split)).artin W U (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.LineSystems.forAttachment hP_at135 hS hS.vanishing) := hr_at135.finite hS
  let c'_at143 : U₀.PrimePowerInduction := c'_at130.traces
  let c'_at144 : U₀.InductionTheorem := c'_at143.both
  let D_at147 : LocalWD.LinearLabels.DefiniteSide.{u} := LocalWD.SplitPair.catalogue ((((E₁_at141.closed.height.rational.shifted.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at141.closed.height.rational.shifted.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at141.closed.height.rational.shifted.fields.split)).artin.duality (PlaceRing.DirectArtin.Global P.family (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at141.closed.height.rational.shifted.fields.split))).serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal) D
  let D_at149 : Marking.Ambient.Projection.DefiniteCatalogue.{u} := LocalWD.LinearLabels.definite W.catalogue D_at147
  let hD_at149 : ∀ E, (W.catalogue.intrinsic E).data.LinearSide (W.catalogue.table E) D_at149 := LocalWD.LinearLabels.isobaric W.catalogue D_at147
  let hT_at150 : Hodge.TateFixed.Inertial.hyodo := hS.vanishing
  let M_at153 : Specialization.MoretBailly.{u} := M.embeddings
  let e_at154 : RealCohomology.IntegralPencil.CircleFamilies (Rational.theory.{u} Φ hΦ) P.family.inertiaSystem := e_at119.circles
  let g_at155 : CharacterPair.CircleFamilies (Rational.theory.{u} Φ hΦ) := g_at126.circles
  let A_at156 : Potential.CMTheorem (Rational.theory.{u} Φ hΦ) hr_at142.ordinary := A_at134.transport
  let r_at157 : BaseChange.OrdinaryDual.OrdinaryPair.ResidualLifting ((E₁_at141.closed.height.rational.shifted.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at141.closed.height.rational.shifted.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at141.closed.height.rational.shifted.fields.split)).artin W P.family.inertiaSystem := r_at128.residual
  let hP_at158 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.LabelledSystems (Rational.theory.{u} Φ hΦ) P.family := Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.LineSystems.labelled hP_at135 (Rational.at_all_places Φ hΦ) hT_at150
  let hP_at159 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.BasisSystems (Rational.theory.{u} Φ hΦ) P.family := hP_at158.bases hS hT_at150
  let hP_at160 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.FiniteSystems P.family := hP_at159.finiteSystems (Rational.at_all_places Φ hΦ)
  let E₁_at161 : ClosedSources P.family := E₁_at141.closed
  let E₁_at162 : HeightSources P.family := E₁_at161.height
  let E₁_at163 : RationalLocalSources P.family := E₁_at162.rational
  let E₁_at164 : ShiftedSources P.family := E₁_at163.shifted
  let e_at165 : RealCohomology.IntegralPencil.EtaleFamilies (Rational.theory.{u} Φ hΦ) P.family.inertiaSystem := e_at154.etale
  let g_at166 : CharacterPair.ComponentFamilies (Rational.theory.{u} Φ hΦ) := g_at155.components
  let Φ_at169 : RationalTheory.{u} := Rational.theory.{u} Φ hΦ
  let R₄_at169 : OrdinaryGrading.InertiaPeriods Φ_at169 := Rational.at_all_places.{u} Φ hΦ
  let hr_at170 : LocalWD.Polar.OrdinaryAttachment ((E₁_at164.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at164.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at164.fields.split)).artin W U hP_at160.raw := hr_at142.ordinary
  let hT_at171 : Hodge.TateFixed.Inertial.Tate.{u} := hT_at150.inertia
  let hP_at172 : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.RawSystems P.family := hP_at160.raw
  let g_at174 : CharacterPair.CrystalFamilies Φ_at169 := g_at166.crystal
  let g_at175 : CharacterPair.EtaleFamilies Φ_at169 := g_at174.etale
  let A_at178 : Potential.BLGGT Φ_at169 (W.catalogue.intrinsic ((E₁_at164.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at164.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at164.fields.split)).artin) := A_at156.traces m₁.spherical
  let r_at179 : BaseChange.OrdinaryDual.OrdinaryPair.Lifting W P.family.inertiaSystem := r_at157.lifting hr_at170
  let hr_at180 : LocalWD.Polar.RawAttachment ((E₁_at164.fields.absolute.compact.classical (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at164.fields.split)).shared (PlaceRing.DirectArtin.LocalSymbols.assembled B E₁_at164.fields.split)).artin W U hP_at172 := hr_at170.raw
  let a₁_at180 : BaseChange.OrdinaryDual.OrdinaryPair.Criterion W P.family.inertiaSystem := hr_at170.criterion
  exact SameSpectrum.initial_from_period_comparisons P E₁_at164 W U₀ iC_at133 m₁ D_at149
    B hN U hP_at172 hr_at180 hD_at149 Φ_at169
    A_at178 S T₀ hT_at171 g_at175 c'_at144 a₀_at134
    a₁_at180 r_at179 R₄_at169 e_at165 M_at153

end BUFM.PositiveBG.SameSpectrum
end
end
