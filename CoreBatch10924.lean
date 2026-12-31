import Lean
import Verify
import CoreBatch10923
import CoreBatch10465
import CoreBatch00708


-- CompactLattices
section





/-! # Stable lattices from compactness and the ordinary residual class -/

noncomputable section
namespace BUFM.PositiveBG.IntegralModels
open Matrix IsLocalRing Coefficient
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
namespace CompactBasis
variable {E X G ι : Type u} [Field E] [Group G] [Fintype ι] [DecidableEq ι]
    {A : ValuationSubring E}

theorem maximum [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    (f : X → E) (hc : letI := Valued.mk' A.valuation
                     Continuous f) :
    ∃ x, ∀ y, A.valuation (f y) ≤ A.valuation (f x) := by
  letI := Valued.mk' A.valuation
  by_contra! h
  let U (x : X) := {y | A.valuation (f y) < A.valuation (f x)}
  have ho : ∀ x, IsOpen (U x) := fun x ↦
    (Valued.isOpen_ball E (A.valuation (f x))).preimage hc
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ ↦ Set.mem_iUnion.mpr (h x))
  have cov (y : X) : ∃ x ∈ S, A.valuation (f y) < A.valuation (f x) := by
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ y))
    obtain ⟨hm,hl⟩ := Set.mem_iUnion.mp hx
    exact ⟨x,hm,hl⟩
  obtain ⟨x,hx,-⟩ := cov (Classical.arbitrary X)
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image S (fun z ↦ A.valuation (f z)) ⟨x,hx⟩
  obtain ⟨y,hy,he⟩ := cov m
  exact (not_lt_of_ge (hm y hy)) he

def cols (t : G →* GL ι E) (x : ι → G) (u : ι → ι) : Matrix ι ι E :=
  Matrix.of fun i j ↦ (t (x j)).val i (u j)

variable {t : G →* GL ι E}

theorem optimal [TopologicalSpace G] [CompactSpace G]
    (hc : letI := Valued.mk' A.valuation
          Continuous fun g ↦ (t g).val) :
    ∃ x u, ∀ y v, A.valuation (cols t y v).det ≤ A.valuation (cols t x u).det := by
  letI := Valued.mk' A.valuation
  have cont (u : ι → ι) : Continuous fun x ↦ (cols t x u).det :=
    Continuous.matrix_det (continuous_matrix fun i j ↦
      (hc.matrix_elem i (u j)).comp (continuous_apply j))
  choose s hs using fun u ↦ maximum (A:=A) _ (cont u)
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun u ↦ A.valuation (cols t (s u) u).det) ⟨id,Finset.mem_univ _⟩
  exact ⟨s u,u,fun y v ↦ (hs v y).trans (hu v (Finset.mem_univ v))⟩

theorem nonsingular {x : ι → G} {u : ι → ι}
    (h : ∀ y v, A.valuation (cols t y v).det ≤ A.valuation (cols t x u).det) :
    (cols t x u).det ≠ 0 := by
  intro h0
  have he : cols t (fun _ ↦ 1) id = 1 := by
    ext i j
    rw [cols, of_apply, map_one]
    rfl
  have hi := h (fun _ ↦ 1) id
  rw [he,det_one,h0,map_zero,map_one] at hi
  exact (not_le_of_gt zero_lt_one) hi

theorem replace (t : G →* GL ι E) (x : ι → G) (u : ι → ι) (g : G) (i j : ι) :
    (cols t x u).updateCol i (fun k ↦ ((t g).val * cols t x u) k j) =
      cols t (Function.update x i (g * x j)) (Function.update u i (u j)) := by
  ext k l
  by_cases hl : l = i
  · subst l
    rw [updateCol_self,cols,cols,of_apply,Function.update_self,Function.update_self,map_mul]
    rfl
  · rw [updateCol_ne hl,cols,cols,of_apply,of_apply,Function.update_of_ne hl,
      Function.update_of_ne hl]

theorem coordinates (M N : Matrix ι ι E) (hn : M.det ≠ 0) (i j : ι) :
    M.det * (M⁻¹ * (N * M)) i j =
      (M.updateCol i (fun k ↦ (N * M) k j)).det := by
  rw [← cramer_apply,← det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr hn)]
  rfl

theorem integral_basis [TopologicalSpace G] [CompactSpace G]
    (hc : letI := Valued.mk' A.valuation
          Continuous fun g ↦ (t g).val) :
    ∃ T : GL ι E, ∀ g i j, A.valuation ((T * t g * T⁻¹).val i j) ≤ 1 := by
  obtain ⟨x,u,h⟩ := optimal (A:=A) hc
  have hn := nonsingular h
  let Z := GeneralLinearGroup.mkOfDetNeZero (cols t x u) hn
  refine ⟨Z⁻¹,fun g i j ↦ ?_⟩
  rw [inv_inv,mul_assoc,Units.val_mul,GeneralLinearGroup.coe_inv]
  change A.valuation (((cols t x u)⁻¹ * ((t g).val * cols t x u)) i j) ≤ 1
  apply (mul_le_mul_iff_of_pos_left (show 0 < A.valuation (cols t x u).det from
    A.valuation.pos_iff.mpr hn)).mp
  rw [mul_one,← map_mul,coordinates _ _ hn,replace]
  exact h _ _

theorem lift_over {R : Type u} [CommRing R] [Algebra R E]
    (T : GL ι E) (hi : ∀ g i j, IsIntegral R ((T * t g * T⁻¹).val i j)) :
    ∃ w : G →* GL ι (Integers R E), Model t w := by
  let a (g : G) : Matrix ι ι (Integers R E) :=
    Matrix.of fun i j ↦ ⟨(T * t g * T⁻¹).val i j,hi g i j⟩
  let b := (integralClosure R E).val.toRingHom
  have hinj : Function.Injective (b.mapMatrix : Matrix ι ι (Integers R E) →+* Matrix ι ι E) := by
    intro M N h
    exact Matrix.ext fun i j ↦ Subtype.ext (congrFun (congrFun h i) j)
  have ha (g) : b.mapMatrix (a g) = (T * t g * T⁻¹).val := rfl
  let z : G →* Matrix ι ι (Integers R E) := {
    toFun := a
    map_one' := by apply hinj; rw [ha,map_one,map_one,mul_one,mul_inv_cancel]; rfl
    map_mul' := by
      intro g h
      apply hinj
      rw [map_mul,ha,ha,ha,map_mul,← Units.val_mul]
      simp only [mul_assoc,inv_mul_cancel_left] }
  exact ⟨z.toHomUnits,T,fun _ ↦ Units.ext rfl⟩

theorem exists_model {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    (D : Coefficient.Comparison R) [TopologicalSpace G] [CompactSpace G]
    {s : G →* GL ι (Closure R)}
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (s g).val) :
    ∃ w : G →* GL ι (Integers R (Closure R)), Model s w := by
  obtain ⟨T,hT⟩ := integral_basis (A:=D.A) hc
  exact lift_over T fun g i j ↦ (D.integers_iff _).mp
    (D.A.mem_of_valuation_le_one _ (hT g i j))

end CompactBasis
end BUFM.PositiveBG.IntegralModels
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}

omit [Fact ℓ.Prime] [NumberField K] [CharZero V.D] in
theorem simple_of_model (E : Arithmetic.{u}) (hw : Model t w)
    (hs : Simple ((GeneralLinearGroup.map f).comp w).range) : Simple t.range := by
  obtain ⟨T,hT⟩ := hw
  let b := (integralClosure V.D (Closure V.D)).val.toRingHom
  have ha : Simple ((GeneralLinearGroup.map b).comp w).range :=
    across_fields (s:=w) E f b (fun _ _ e ↦ Subtype.ext e) hs
  exact transfer_simple ha (P:=T) hT

theorem FirstModulo.matches [Nonempty ι] (E : Arithmetic.{u}) (l : LocalClassification Y)
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : FirstModulo Y A D x r) (ht : AttachedAt Y.packets.spectrum D x t) :
    MatchesAt D (geometric (LargeResidual.reduction r)) (trivialTwist K V (Fintype.card ι)) t := by
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have lattice := CompactBasis.exists_model D ht.continuous
  have residueMap := residue_extension _ _ (closure_injective V.D)
  have same (w : GK K →* GL ι (Integers V.D (Closure V.D))) (hw : Model t w)
      (f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)) (hf : Extends f) :
      Simple ((GeneralLinearGroup.map f).comp w).range := by
    obtain ⟨T,hT⟩ := h.identify l C hs hc ht hw hf
    exact transfer_simple hs (P:=T) hT
  refine ⟨?_,lattice,residueMap,fun w hw f hf ↦
    ⟨hf.onto,D.reduction_zero hf,same w hw f hf,semisimple_simple (same w hw f hf),
      rfl,h.identify l C hs hc ht hw hf⟩⟩
  obtain ⟨w,hw⟩ := lattice
  obtain ⟨f,hf⟩ := residueMap
  exact simple_of_model E hw (same w hw f hf)

def OrdinaryClass (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (r : GK K →* GL ι V.D)
    (η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ) : Prop :=
  ResiduallyOdd (geometric (LargeResidual.reduction r)) η ∧
  ∃ (π : (Y.packets.spectrum.systems K (Fintype.card ι)).Rep)
    (_he : (A.cusps.π π).byDual (A.cusps.π π))
    (_hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes π 0),
    (Y.packets.spectrum.systems K _).classes.level ℓ π ∧
    (∀ v : Place K, (ℓ : OK K) ∈ v.val → OrdinaryOperators.UniformMaximal V
      D.j v (((Y.packets.spectrum.systems K _).finitePart π).raw v)) ∧
    (∃ t, AttachedAt Y.packets.spectrum D π (t : GK K →* GL ι (Closure V.D))) ∧
    ∀ t : GK K →* GL ι (Closure V.D), AttachedAt Y.packets.spectrum D π t →
      MatchesAt D (geometric (LargeResidual.reduction r)) η t

theorem ordinary_class_iff [Nonempty ι] (E : Arithmetic.{u}) (l : LocalClassification Y)
    (E₀ : ArtinInputs.{u}) (J : FinitePairs.FunctionalAttachment Φ₀ Y A)
    (hK : RealBase K) (C : Chebotarev K)
    (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ} :
    OrdinarySeed Y A D r η ↔ OrdinaryClass Y A D r η := by
  constructor
  · rintro ⟨ho,π,he,hw,hl,hu,rfl,h⟩
    exact ⟨ho,π,he,hw,hl,hu,⟨_,J.atReal_attached D E₀ hK he hw⟩,
      fun _ ht ↦ h.matches E l C hs hc ht⟩
  · rintro ⟨ho,π,he,hw,hl,hu,⟨t,ht⟩,hh⟩
    obtain ⟨heq,hf⟩ := matches_first (A:=A) l ht (hh t ht)
    exact ⟨ho,π,he,hw,hl,hu,heq,hf.modulo⟩

def LiftingOrdinaryClass (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    RealBase K → 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (WithSeparateMaps fun Q ↦ OnField Q.family (fieldInc κ) (scalarExtension (base V) r)) →
    Simple (geometric (LargeResidual.reduction r)).range →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    (∀ F : FieldView K (cyclotomicField K ℓ),
      let H := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H ∧ Adequate H ℓ) →
    Simple (scalarExtension (base V) r).range →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    Potential.Polarization.TotallyOdd D (MonoidHom.id (GK K))
      (scalarExtension (base V) r) (Potential.Polarization.extended μ) →
    OrdinaryClass Y A D r (specialCharacter μ) →
      LiftedHecke Y A D r

theorem LiftingOrdinaryClass.from_hecke (H : LiftingOrdinaryClass Y A)
    (E : Arithmetic.{u}) (l : LocalClassification Y) (E₀ : ArtinInputs.{u})
    (J : FinitePairs.FunctionalAttachment Φ₀ Y A)
    (dense : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    OrdinaryAtGoodPrimes Y A := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hn
  exact H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd
    ((ordinary_class_iff E l E₀ J hK (dense K) hs hodd.2.1).mp hres)

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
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
    (E₁ : Published.PerPlaceArithmetic.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
include E₁ B

theorem arithmetic_of_norm_classes : ArtinInputs.{u} ∧ Arithmetic.{u} := by
  let P₀ := d.theorems.fields.allFields
  have test : P₀.FiniteNorm := d.theorems.fields.test.norm
  exact Published.preliminary P₀ (E₁.fixed test).withCommonTrace
    (fun K _ _ ↦ ((B K).normGroups d.theorems.fields.test).fixed test)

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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPointwise (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromPointwise.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_compact_lattices : Boston.Inertial.{u,u} :=
  let E := arithmetic_of_norm_classes d E₁ B
  torsion_from_hecke_congruences d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr A S T₀ g c' a₀
    (r.from_hecke E.2 hL.1 E.1 hr (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem away_from_compact_lattices : Boston.FiniteImage.{u,u} :=
  let E := arithmetic_of_norm_classes d E₁ B
  away_from_hecke_congruences d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr A S T₀ g c' a₀
    (r.from_hecke E.2 hL.1 E.1 hr (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem statements_from_compact_lattices : Boston.FullResults.{u} :=
  let E := arithmetic_of_norm_classes d E₁ B
  statements_from_hecke_congruences d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr A S T₀ g c' a₀
    (r.from_hecke E.2 hL.1 E.1 hr (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem witt_from_compact_lattices : Deformation.FullWittCorollary.{u} :=
  let E := arithmetic_of_norm_classes d E₁ B
  witt_from_hecke_congruences d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr A S T₀ g c' a₀
    (r.from_hecke E.2 hL.1 E.1 hr (fun K _ _ ↦ (E₁.split K).quotients)) e M
end BUFM.PositiveBG

end



end


-- OneResidualLattice
section


/-! # One stable lattice and one test of ordinarity for the residual cusp -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}

def OneReduction (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (r : GK K →* GL ι V.D)
    (η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ) : Prop :=
  ResiduallyOdd (geometric (LargeResidual.reduction r)) η ∧
  ∃ (π : (Y.packets.spectrum.systems K (Fintype.card ι)).Rep)
    (_he : (A.cusps.π π).byDual (A.cusps.π π))
    (_hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes π 0),
    (Y.packets.spectrum.systems K _).classes.level ℓ π ∧
    (∀ v : Place K, (ℓ : OK K) ∈ v.val → OrdinaryOperators.Maximal V
      D.j v (((Y.packets.spectrum.systems K _).finitePart π).raw v)) ∧
    ∃ t : GK K →* GL ι (Closure V.D), AttachedAt Y.packets.spectrum D π t ∧
    ∃ w : GK K →* GL ι (Integers V.D (Closure V.D)), Model t w ∧
    ∃ f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D),
      Extends f ∧ η = trivialTwist K V (Fintype.card ι) ∧
      ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
        ∀ g, X * GeneralLinearGroup.map f (w g) * X⁻¹ = geometric (LargeResidual.reduction r) g

omit [CharZero V.D] in
theorem OrdinaryClass.one {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}
    (h : OrdinaryClass Y A D r η) : OneReduction Y A D r η := by
  obtain ⟨ho,π,hd,hw,hl,hu,⟨t,ht⟩,hh⟩ := h
  obtain ⟨_,⟨w,hw'⟩,⟨f,hf⟩,hall⟩ := hh t ht
  obtain ⟨_,_,_,_,e,X,hX⟩ := hall w hw' f hf
  refine ⟨ho,π,hd,hw,hl,?_,t,ht,w,hw',f,hf,e,X,hX⟩
  intro v hv
  obtain ⟨I,hI,hL,hi,⟨W,hW,hM,u,hU⟩,b,hb,h⟩ := hu v hv
  exact ⟨I,hI,hL,hi,W,hW,hM,u,hU,b,hb,h W hW hM u hU⟩


end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- OrdinaryAtOneLattice
section



/-! # Ordinary lifting with a fixed reciprocity law and one reduction -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}

def OrdinaryLiftingAtOneLattice (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    RealBase K → 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (oneOrdinaryFlag Y.symbols (fieldInc κ) (scalarExtension (base V) r)) →
    Simple (geometric (LargeResidual.reduction r)).range →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    (∀ F : FieldView K (cyclotomicField K ℓ),
      let H := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H ∧ Adequate H ℓ) →
    Simple (scalarExtension (base V) r).range →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    Potential.Polarization.TotallyOdd D (MonoidHom.id (GK K))
      (scalarExtension (base V) r) (Potential.Polarization.extended μ) →
    OneReduction Y A D r (specialCharacter μ) →
      LiftedHecke Y A D r

theorem OrdinaryLiftingAtOneLattice.classes (H : OrdinaryLiftingAtOneLattice Y A)
    (hP : Y.symbols.SingleField) : LiftingOrdinaryClass Y A := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  exact H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr
    (oneOrdinaryFlag_iff.mpr ((WithSeparateMaps.iff hP.norm).mp hO)) hs ho hz ht D hd hodd hres.one

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- OneDeterminesAll
section


/-! # One residual lattice determines the entire residual class -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}

omit [Fact ℓ.Prime] in
theorem one_congruence (l : LocalClassification Y)
    (ht : AttachedAt Y.packets.spectrum D x t) (hw : Model t w) (hf : Extends f)
    (hX : ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
        ∀ g, X * GeneralLinearGroup.map f (w g) * X⁻¹ = geometric (LargeResidual.reduction r) g) :
    FirstModulo Y A D x r := by
  apply FirstCongruence.modulo
  obtain ⟨X,hX⟩ := hX
  obtain ⟨S,hS,hg⟩ := attached_first (A:=A) l ht
  refine ⟨f,hf,hf.onto,D.reduction_zero hf,S,hS,?_⟩
  intro z hz
  obtain ⟨a,ha,he⟩ := hg z hz
  exact ⟨a,ha,(w z.φ⁻¹).val.trace,(integralTrace hw _).trans he,by
    rw [IntegralModels.trace_conjugate (hX _),IntegralModels.trace_map]⟩

theorem OneReduction.every [Nonempty ι] (E : Arithmetic.{u}) (l : LocalClassification Y)
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}
    (h : OneReduction Y A D r η) : OrdinaryClass Y A D r η := by
  obtain ⟨ho,π,hd,hw,hl,hu,t,ht,w,hw',f,hf,rfl,hX⟩ := h
  refine ⟨ho,π,hd,hw,hl,?_,⟨t,ht⟩,fun u h ↦ ?_⟩
  · intro v hv
    exact OrdinaryOperators.uniform_iff.mpr
      (OrdinaryOperators.all_models Y.sphericalOrder Fintype.card_pos
        (OrdinaryOperators.maximal_iff.mp (hu v hv)))
  exact (one_congruence (A:=A) l ht hw' hf hX).matches E l C hs hc h

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- FirstChosenTrace
section



/-! # A comparison through the first Hecke eigenvalue at one lift -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 465000
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E₀ : ArtinInputs.{u}} {W : LocalWD.Polar.Spectra.{u}}
    {Z : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity Z}
    {Φ : RationalTheory.{u}}
    {r : GK K →* GL ι V.D} {C : AlgebraicField K}
    {c : Closure V.D ≃+* Cplx.{u}} {π : (W.systems K (Fintype.card ι)).Rep}
    {a : Highest.Weight K (Fintype.card ι)}
    {t : GK K →* GL ι (Closure V.D)}
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁}

variable {E L : Type u} [Field E] [Field L] [CharZero E] [IsAlgClosed E]
    {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open BUFM.Periods.Weil.Splitting
variable {G : Type u} [Group G]

open LargeResidual LargeResidual.CompactSylow

open Hodge.TensorLabel.Weights
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData

open LocalWD.Polar Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Dwork.Correction Filter
variable {D : Coefficient.Comparison V.D} {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {s : GK K →* GL ι (Closure V.D)}

def firstChoice (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (s : GK K →* GL ι (Closure V.D)) : Prop :=
  atOne fun z : Frobenius K ↦ ∃ a : Ix.{u} (Fintype.card ι) → ℂ,
    (A.cusps.π x).hecke z.v a ∧ (s z.φ⁻¹).val.trace = D.j (firstValue z.v a)

omit [Fact p.Prime] [NumberField K] [CharZero V.D] in
theorem trace_class (s : GK K →* GL ι (Closure V.D)) (g u : GK K) :
    (s (g * u * g⁻¹)).val.trace = (s u).val.trace :=
  IntegralModels.trace_conjugate (X:=s g) (by rw [map_mul,map_mul,map_inv])

omit [Fact p.Prime] [CharZero V.D] in
theorem firstChoice.agrees (l : LocalClassification Y) (C : Chebotarev K)
    (ht : AttachedAt Y.packets.spectrum D x t)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (s g).val)
    (h : firstChoice Y A D x s) : ∀ g, (s g).val.trace = (t g).val.trace := by
  letI := Valued.mk' D.A.valuation
  obtain ⟨S,hS,he⟩ := attached_first (A:=A) l ht
  obtain ⟨T,hT,h⟩ := h
  refine C.class_eq (f:=fun g ↦ (s g).val.trace) (g:=fun g ↦ (t g).val.trace)
    hc.matrix_trace ht.continuous.matrix_trace (trace_class s) (trace_class t) ?_
  refine ⟨S ∪ T,hS.union hT,?_⟩
  intro v hv
  obtain ⟨z,hv',a,ha,ea⟩ := h v (fun e ↦ hv (.inr e))
  obtain ⟨b,hb,eb⟩ := he z (fun e ↦ hv (.inl (hv' ▸ e)))
  exact ⟨z,hv',ea.trans ((congrArg D.j ((firstValue_eq l ha).trans (firstValue_eq l hb).symm)).trans eb.symm)⟩

omit [Fact p.Prime] [CharZero V.D] in
theorem firstChoice.all (l : LocalClassification Y) (C : Chebotarev K)
    (ht : AttachedAt Y.packets.spectrum D x t)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (s g).val)
    (h : firstChoice Y A D x s) : FirstAt Y A D x s := by
  obtain ⟨S,hS,he⟩ := attached_first (A:=A) l ht
  refine ⟨S,hS,?_⟩
  intro z hz
  obtain ⟨a,ha,ea⟩ := he z hz
  exact ⟨a,ha,(h.agrees l C ht hc _).trans ea⟩

end Potential
end BUFM.PositiveBG.SinglePlace
end

end
