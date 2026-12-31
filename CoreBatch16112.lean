import Lean
import Verify
import CoreBatch16110


-- TwoSphericalComparisons
section





/-! # Two cofinite comparisons at the places of descent -/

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

/-- At a nonsplit place the fixed vectors are automatic from the
off-level condition. At a split place the two formulas can be
distinguished without choosing a place from each conjugate pair anew. -/
theorem weakPolynomials.spherical {ℓ : ℕ} (f : Eligible J)
    (hS : Admissible J S ℓ)
    (hf : ∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype))
    (he : weakPolynomials P E T hQ d ({⟨n,π⟩} : Multiset (X.Term K')))
    (hc : ActsAsConjugation c) :
    almostSpherical P E T hQ d c π := by
  filter_upwards [he] with y hy
  dsimp only at hy ⊢
  rw [euler, Multiset.map_singleton, Multiset.prod_singleton] at hy
  by_cases hs : Completions.SplitAt J (Reduction.below K y)
  · rw [dif_pos hs] at hy
    refine Or.inl ⟨Reduction.below K y,hs,?_⟩
    by_cases ey : y = selectedPrime J (Reduction.below K y)
    · rw [if_pos ey] at hy
      exact Or.inl ⟨ey,hy.symm⟩
    rw [if_neg ey] at hy
    exact Or.inr ⟨exchanged_primes f hc (above_selected J _) rfl ey,hy.symm⟩
  rw [dif_neg hs] at hy
  obtain ⟨a,ha,ea⟩ := hy
  exact Or.inr ⟨hs,hf _ (fun hv ↦ hs (hS.split _ hv)),a,ha,ea.symm⟩

/-- For one descending representation compare the prescribed cusp
and a list for the infinite weight separately against the definite
local components. The two cofinite sets may be unrelated. -/
def twoComparisons (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (P₁ : SphericalTorus Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  let X := Y.packets.spectrum.catalogue
  ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
  ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
  ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
  (∀ s, ActsAsConjugation s → ConjugateDual A π s) →
  (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
  ∃ d : localSource Q, (∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype)) ∧
    weakPolynomials P₁ E Y.correspondence hQ d ({⟨n,π⟩} : Multiset (X.Term K')) ∧
    ∃ s : Multiset (X.Term K'), weakPolynomials P₁ E Y.correspondence hQ d s ∧
      ∀ τ z, (s.map (infinitesimalFactor τ z)).prod = hcValue (d.a τ) z

theorem twoComparisons.read (f : Eligible J) (H : twoComparisons Y A P E hQ) :
    weakInfinity Y A P E hQ := by
  intro S ℓ hS U hU π hcm hw hπ hp
  obtain ⟨d,hf,hg,s,hs,harch⟩ := H hS U hU π hcm hw hπ hp
  obtain ⟨c,hc⟩ := cm_involution hcm.real hcm.imaginary hcm.degree
  exact ⟨d,hf,⟨c,hc,hg.spherical f hS hf hc⟩,s,hs.agree hg,harch⟩

def separateSources (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ I₀ : InertTransforms Q,
    (∀ i : Copy.Spectrum Q, placewiseLists Y A I₀.torus E hQ (localSource.ofCopy i.out)) ∧
      twoComparisons Y A I₀.torus E hQ

theorem separateSources.read (f : Eligible J) (H : separateSources Y A E hQ) :
    independentTransfers Y A E hQ := by
  obtain ⟨I₀,h,h'⟩ := H
  exact ⟨I₀,h,h'.read f⟩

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

def byLocalTests (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), separateSources Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

def TestedTransfers (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) : Prop :=
  LocalClassification Y ∧ ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), byLocalTests Y A H

theorem TestedTransfers.combine (h : TestedTransfers Y A) : LocalAndIndividual Y A := by
  refine ⟨h.1,?_⟩
  intro E H F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h.2 E H J f n hn b).read f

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
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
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

theorem torsion_from_two_spherical_comparisons : Boston.Inertial.{u,u} :=
  torsion_from_individual_lists d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL.combine hr
    A S T₀ g c' a₀ r e M

theorem away_from_two_spherical_comparisons : Boston.FiniteImage.{u,u} :=
  away_from_individual_lists d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL.combine hr
    A S T₀ g c' a₀ r e M

theorem statements_from_two_spherical_comparisons : Boston.FullResults.{u} :=
  statements_from_individual_lists d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL.combine hr
    A S T₀ g c' a₀ r e M

theorem witt_from_two_spherical_comparisons : Deformation.FullWittCorollary.{u} :=
  witt_from_individual_lists d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL.combine hr
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end


-- GeometricOrigins
section





/-! # The Fermat fibre from addition, coordinates and the geometric cup product -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

section
variable (C : U.CoverOn)

def sumPoint (δ : C.A →ₐ[U.R] (C.A ⊗[U.R] C.A)) (x y : C.atZero) : C.atZero := by
  letI := (U.evaluate (initial L m)).toRingHom.toAlgebra
  exact (Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _)).comp δ

theorem move_sumPoint (g : GK L) (δ : C.A →ₐ[U.R] (C.A ⊗[U.R] C.A)) (x y : C.atZero) :
    move g (sumPoint C δ x y) = sumPoint C δ (move g x) (move g y) := by
  letI := (U.evaluate (initial L m)).toRingHom.toAlgebra
  let E (a b : C.atZero) :=
    Algebra.TensorProduct.lift a b (fun _ _ ↦ Commute.all _ _)
  have natural (t : C.A ⊗[U.R] C.A) :
      actOn g (E x y t) = E (move g x) (move g y) t := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul a b =>
      dsimp only [E]
      rw [Algebra.TensorProduct.lift_tmul, map_mul, Algebra.TensorProduct.lift_tmul]
      rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  exact points_equal fun b ↦ natural (δ b)
end

namespace Level
variable (T : Level β V p a)

def hasAddition : Prop :=
  let C := GroundLine.changeBase p (chosen L m) T.V
  ∃ δ : C.A →ₐ[(chosen L m).R] (C.A ⊗[(chosen L m).R] C.A),
    ∀ v w, T.zero (v+w) = sumPoint C δ (T.zero v) (T.zero w)

omit [Fintype W] [DecidableEq W] in
theorem zero_move (g : GK L) (v : W → ZMod (p^a)) :
    T.zero (T.origin g v) = move g (T.zero v) :=
  T.zero.apply_symm_apply _

theorem hasAddition.linear (h : T.hasAddition) (g : GK L) : T.linear g := by
  let C := GroundLine.changeBase p (chosen L m) T.V
  obtain ⟨δ,hd⟩ := h
  have ha (v w : W → ZMod (p^a)) : T.origin g (v+w) = T.origin g v + T.origin g w := by
    apply T.zero.injective
    rw [zero_move,hd,hd,zero_move,zero_move,move_sumPoint]
  let f := (AddMonoidHom.mk' (T.origin g) ha).toZModLinearMap (p^a)
  have hf (v) : T.origin g v = LinearMap.toMatrix' f *ᵥ v := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  intro v
  unfold columns
  rw [Recovered.columns_of_matrix hf]
  exact hf v
end Level

namespace Level
variable (T : Level β V p a)

def restrictedOperators {G : Type u} {I : Type v} (ξ : G → I → AlgebraicClosure L)
    (A : G → Matrix W W ℤ) : Prop :=
  letI := ((chosen L m).evaluate (initial L m)).toRingHom.toAlgebra
  ∀ b : (GroundLine.changeBase p (chosen L m) T.V).A,
    ∃ f : MvPolynomial I (GroundLine.changeBase p (chosen L m) T.V).A, ∀ z v,
      T.zero ((Int.castRingHom _).mapMatrix (A z) *ᵥ v) b =
        MvPolynomial.eval₂Hom (T.zero v).toRingHom (ξ z) f

theorem covariance {G : Type u} {I : Type v} {ξ : G → I → AlgebraicClosure L}
    {A : G → Matrix W W ℤ} (h : T.restrictedOperators ξ A)
    {g : GK L} {z w : G} (hw : ∀ i, actOn g (ξ z i) = ξ w i) (v : W → ZMod (p^a)) :
    T.origin g ((Int.castRingHom _).mapMatrix (A z) *ᵥ v) =
      (Int.castRingHom _).mapMatrix (A w) *ᵥ T.origin g v := by
  letI := ((chosen L m).evaluate (initial L m)).toRingHom.toAlgebra
  apply T.zero.injective
  apply points_equal
  intro b
  obtain ⟨f,hf⟩ := h b
  rw [hf, zero_move]
  change (actOn g).toRingEquiv.toRingHom (T.zero _ b) = _
  rw [hf,MvPolynomial.map_eval₂Hom]
  have he : (actOn g).toRingEquiv.toRingHom.comp (T.zero v).toRingHom =
      (T.zero (T.origin g v)).toRingHom := by rw [zero_move]; rfl
  have hx : (fun i ↦ (actOn g).toRingEquiv.toRingHom (ξ z i)) = ξ w := funext hw
  rw [he,hx]

theorem intertwines {g : GK L} (h : T.hasAddition) {A B : Matrix W W ℤ}
    (hc : ∀ v, T.origin g ((Int.castRingHom _).mapMatrix A *ᵥ v) =
      (Int.castRingHom _).mapMatrix B *ᵥ T.origin g v) :
    T.columns g * (Int.castRingHom _).mapMatrix A =
      (Int.castRingHom _).mapMatrix B * T.columns g := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    ← h.linear _ _,← h.linear _ _]
  apply hc
end Level

namespace Level
variable (T : Level β V p a)

/-- Evaluation of the cup product on m-1 copies of an element of μ_(p^a).
The coordinates of the morphism are given in the tensor product of the two
fibre algebras with the coordinate ring of μ_(p^a). -/
def cupFunction (J : Matrix W W ℤ) : Prop :=
  let C := GroundLine.changeBase p (chosen L m) T.V
  ∃ (ζ : AlgebraicClosure L), IsPrimitiveRoot ζ (p^a) ∧
    ∃ (n : ℕ) (x y : Fin n → C.A) (d : Fin n → ℕ),
    ∀ (v w : W → ZMod (p^a)) (k : ZMod (p^a)),
      (∑ i, T.zero v (x i) * T.zero w (y i) * (ζ^k.val)^(d i)) =
        ζ^((v ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ w)) * k^(m-1)).val

omit [Fintype W] [DecidableEq W] in
theorem zero_eval (g : GK L) (v : W → ZMod (p^a))
    (b : (GroundLine.changeBase p (chosen L m) T.V).A) :
    T.zero (T.origin g v) b = actOn g (T.zero v b) := by rw [zero_move]; rfl

omit [NumberField L] [NeZero m] in
theorem readTwist (hm : 1 ≤ m) (u : ℤ_[p]ˣ) (x y : ZMod (p^a))
    (he : toZModPow a u.val * x = y * (toZModPow a u.val)^(m-1)) :
    y = toZModPow a (u ^ ((2:ℤ)-m)).val * x := by
  have hi : IsUnit (toZModPow a u.val) := u.isUnit.map (toZModPow a)
  apply (hi.pow (m-1)).mul_right_cancel
  rw [← he,mul_right_comm, ← map_pow, ← map_mul]
  have e : (u^((2:ℤ)-m)).val * u.val^(m-1) = u.val := by
    rw [← Units.val_pow_eq_pow_val,← Units.val_mul,← zpow_natCast,← _root_.zpow_add,
      show ((2:ℤ)-m) + ((m-1:ℕ):ℤ) = 1 by omega,_root_.zpow_one]
  rw [e]

theorem cupFunction.multiplier {J : Matrix W W ℤ} (h : T.cupFunction J)
    (hl : T.hasAddition) (g : GK L) (v w : W → ZMod (p^a)) :
    (T.columns g *ᵥ v) ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ (T.columns g *ᵥ w)) =
      toZModPow a ((epsilon L p g)^((2:ℤ)-m)).val *
        (v ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ w)) := by
  rw [← hl.linear _ _, ← hl.linear _ _]
  by_cases ha : a = 0
  · subst a
    letI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  haveI : Fact (1 < p^a) := ⟨one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt ha⟩
  obtain ⟨z,hz,n,x,y,d,H⟩ := h
  let c := toZModPow a (epsilon L p g).val
  let u := MulSemiringAction.toRingAut (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    (AlgebraicClosure L) g
  have hg : actOn g z = z^c.val := CyclotomicCharacter.spec p u z (n:=a) hz.pow_eq_one
  have e := congrArg (actOn g) (H v w 1)
  simp only [one_pow,mul_one,ZMod.val_one,pow_one,map_sum,map_mul,map_pow,hg] at e
  have t := H (T.origin g v) (T.origin g w) c
  simp only [zero_eval] at t
  have q := e.symm.trans t
  rw [← pow_mul] at q
  have eq := distinguish hz (NeZero.pos _) q
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at eq
  exact readTwist (NeZero.pos m) _ _ _ eq
end Level

open SinglePlace

def realOn (β : AlgebraicClosure L →+* ℂ) (g : GK L) : Prop :=
  ∀ x, β (actOn g x) = star (β x)

namespace Level
variable (T : Level β V p a)

def integralAtInfinity (B : Matrix W W ℤ) : Prop :=
  ∀ j b, β (T.zero (fun i ↦ (B i j : ZMod (p^a))) b) =
    star (β (T.zero (Pi.single j 1) b))

theorem integralAtInfinity.columns_eq {B : Matrix W W ℤ} (h : T.integralAtInfinity B)
    {g : GK L} (hg : realOn β g) :
    T.columns g = (Int.castRingHom (ZMod (p^a))).mapMatrix B := by
  have he (j : W) : T.origin g (Pi.single j 1) = fun i ↦ (B i j : ZMod (p^a)) := by
    apply T.zero.injective
    apply points_equal
    intro b
    apply β.injective
    rw [zero_eval,hg,h]
  exact Matrix.ext fun i j ↦ congrFun (he j) i
end Level

def atMostTwo (L : Type u) [Field L] (m : ℕ) : Prop :=
  ∃ z : AlgebraicClosure L, IsPrimitiveRoot z m ∧ ∀ g : GK L,
    actOn g z = z ∨ actOn g z = z⁻¹

def fixesRoots (m : ℕ) (g : GK L) : Prop :=
  ∀ x : AlgebraicClosure L, x^m = 1 → actOn g x = x

omit [NumberField L] in
theorem atMostTwo.cover (h : atMostTwo L m) {τ : GK L} (hc : realOn β τ) :
    IsOpen {g : GK L | fixesRoots m g} ∧
    ∀ g : GK L, fixesRoots m g ∨ fixesRoots m (τ⁻¹*g) := by
  obtain ⟨z,hz,ht⟩ := h
  have test (g : GK L) (he : actOn g z = z) : fixesRoots m g := by
    intro x hx
    obtain ⟨k,_,hk⟩ := hz.eq_pow_of_pow_eq_one hx
    rw [← hk,map_pow,he]
  constructor
  · apply isOpen_iff_forall_mem_open.mpr
    intro g hg
    let E := IntermediateField.adjoin L ({z} : Set (AlgebraicClosure L))
    haveI := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := L) z)
    refine ⟨_,?_,E.fixingSubgroup_isOpen.leftCoset g,
      ⟨1,E.fixingSubgroup.one_mem',mul_one g⟩⟩
    rintro _ ⟨a,ha,rfl⟩
    have hfix : actOn a z = z := (E.mem_fixingSubgroup_iff a).mp ha z
      (IntermediateField.mem_adjoin_simple_self L z)
    apply test
    change actOn g (actOn a z) = z
    rw [hfix]
    exact hg _ hz.pow_eq_one
  intro g
  rcases ht g with e|e
  · exact Or.inl (test g e)
  right
  have hτ : actOn τ z = z⁻¹ := by
    apply β.injective
    rw [hc,map_inv₀]
    apply eq_inv_of_mul_eq_one_left
    apply RealLift.circle (NeZero.ne m)
    rw [← map_pow,hz.pow_eq_one,map_one]
  apply test
  change (actOn τ).symm (actOn g z) = z
  rw [e,← hτ,AlgEquiv.symm_apply_apply]

omit [NumberField L] in
theorem atMostTwo.of_trace (h : RootTrace m L) : atMostTwo L m := by
  obtain ⟨z,hz,b,hb⟩ := h
  refine ⟨z,hz,fun g ↦ ?_⟩
  have hn : z ≠ 0 := hz.ne_zero (NeZero.ne _)
  apply two_roots hn ((_root_.map_ne_zero _).mpr hn)
  rw [← map_inv₀,← map_add,← hb,(actOn g).commutes]

open Completions
variable {r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ} {φ : K →+* AlgebraicClosure L}
    {J : Matrix W W ℤ} {T : Levels β V p}

def labelledRoot (φ : K →+* AlgebraicClosure L)
    (z : α → rootsOfUnity m K) (i : α) := φ (z i).val.val

namespace Levels
def atFermat (T : Levels β V p) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) (J : Matrix W W ℤ) : Prop :=
  (∃ B, ∀ a ha, (T a ha).integralAtInfinity B) ∧
  (∀ a ha, (T a ha).hasAddition ∧ (T a ha).cupFunction J ∧
      (T a ha).restrictedOperators (labelledRoot φ) r₁) ∧
  ∀ z : Frobenius L, z.v ∉ Reduction.atPrime L p → z.v ∉ Reduction.atPrime L m →
    fixesRoots m z.φ⁻¹ → ∀ t, ∃ b : ℤ, ∀ a ha,
      (∑ i, (T a ha).origin z.φ⁻¹ (fun j ↦ (r₁ t j i : ZMod (p^a))) i) =
        (b : ZMod (p^a))

omit [Fintype α] in
theorem atFermat.commute (h : T.atFermat φ r₁ J)
    (a : ℕ) (ha : 0 < a) {g : GK L} (hg : fixesRoots m g) (t) :
    Commute ((T a ha).columns g) ((Int.castRingHom _).mapMatrix (r₁ t)) := by
  have h₀ (i) : actOn g (labelledRoot φ t i) = labelledRoot φ t i := by
    apply hg
    unfold labelledRoot
    rw [← map_pow,← Units.val_pow_eq_pow_val,(t i).property,Units.val_one,map_one]
  exact (T a ha).intertwines (h.2.1 a ha).1
    ((T a ha).covariance (h.2.1 a ha).2.2 h₀)

omit [Fintype α] in
theorem atFermat.read (h : T.atFermat φ r₁ J)
    (a : ℕ) (ha : 0 < a) (g : GK L) (t) :
    ((T a ha).columns g * (Int.castRingHom _).mapMatrix (r₁ t)).trace =
    ∑ i, (T a ha).origin g (fun j ↦ (r₁ t j i : ZMod (p^a))) i := by
  apply Finset.sum_congr rfl
  intro i _
  exact (congrFun ((h.2.1 a ha).1.linear _ g
    (fun j ↦ (r₁ t j i : ZMod (p^a)))) i).symm

omit [Fintype α] in
theorem atFermat.collect (h : T.atFermat φ r₁ J)
    (hr : RealBase L) (hh : atMostTwo L m) (hf : (Reduction.atPrime L m).Finite)
    (s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop)
    (hc : ∀ a ha g A B, s g A B →
      (T a ha).columns g * (Int.castRingHom _).mapMatrix A =
        (Int.castRingHom _).mapMatrix B * (T a ha).columns g) :
    ∃ Z, T.initialTests Z r₁ s J (fun g ↦ ((epsilon L p g)^((2:ℤ)-m)).val) := by
  obtain ⟨τ,hτ⟩ := real_origin β _ (hr _) rfl
  obtain ⟨hop,hcov⟩ := hh.cover (τ:=τ) (β:=β) hτ
  obtain ⟨B,hB⟩ := h.1
  choose! b hb using h.2.2
  let D : Observations L (α → rootsOfUnity m K) W :=
    ⟨_,hop,τ,hcov,_,(atPrime_finite L p).union hf,B,b⟩
  refine ⟨D,?_,?_⟩
  · intro a ha
    refine ⟨fun g _ ↦ (h.2.1 a ha).1.linear _ g,
      (hB a ha).columns_eq _ hτ,fun z hq hu t ↦ ⟨h.commute a ha hu t,?_⟩⟩
    rw [h.read a ha]
    exact hb z (fun he ↦ hq (Or.inl he)) (fun he ↦ hq (Or.inr he)) hu t a ha
  · intro a ha g _
    exact ⟨hc a ha g, (h.2.1 a ha).2.1.multiplier _ (h.2.1 a ha).1 g⟩
end Levels

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

omit [NumberField N] in
theorem cm_roots (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N)
    (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m) : atMostTwo L D.m := by
  refine ⟨Q.subfield ζ,hz.map_of_injective Q.subfield.injective,fun g ↦ ?_⟩
  by_cases he : quadraticSign Q d g = 1
  · left
    have hm : g ∈ Q.emb.range := by rw [← quadraticSign_ker Q d]; exact he
    exact (Q.mem_range g).mp hm ζ
  right
  let z : rootsOfUnity D.m N :=
    ⟨Units.mk0 ζ (hz.ne_zero (NeZero.ne _)),Units.ext hz.pow_eq_one⟩
  have h := invert_root Q hr hn d he z
  change actOn g (Q.subfield ζ) = Q.subfield (z.val⁻¹).val at h
  rw [Units.val_inv_eq_inv_val,map_inv₀] at h
  exact h

omit [NumberField N] [DecidableEq ι] in
theorem odd_at_origin (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N)
    (d : finrank L N = 2) (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ} {X : ComplexPoints.Compass.Integral D.m O.W}
    {T : Levels β X p} (h : T.atFermat Q.subfield.toRingHom O.a O.J.val) :
    ∃ Z, OddStalkFibre O Q T Z := by
  refine h.collect hr (cm_roots Q hr hn d hz) (bad_places L D) _ ?_
  rintro a ha g A B ⟨z,w,hw,rfl,rfl⟩
  exact (T a ha).intertwines (h.2.1 a ha).1
    ((T a ha).covariance (z:=z) (w:=w) (h.2.1 a ha).2.2 hw)

inductive OddOriginPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2),
        T.atFermat Q.subfield.toRingHom (Y.ops hz).a (Y.ops hz).J.val ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddTraceFibre (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        T.atFermat Q.subfield.toRingHom (Y.ops hz).a (Y.ops hz).J.val ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddTraceFibre (Y.ops hz) Q T ∧
        OddPeriodFibre (Y.ops hz) Q T R₀ H₀ h₀ P₀ D₀)

theorem OddOriginPaths.periods (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddOriginPaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddPeriodPaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,⟨T,a,b,c⟩,⟨G,hG,f,k⟩⟩
  obtain ⟨Z,hZ⟩ := odd_at_origin Q hr hn d (Y.ops hz) a
  refine .sheaves s Y X hd hc hb hp ⟨Z,T,hZ,b,c⟩ ⟨G,hG,f,?_⟩
  dsimp only
  intro ℓ hl g i j
  obtain ⟨T',a',h'⟩ := k ℓ g i j
  obtain ⟨Z',hZ'⟩ := odd_at_origin Q hr hn d (Y.ops hz) a'
  exact ⟨Z',T',hZ',h'⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromOrigins (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddOriginPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromOrigins.periods {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromOrigins T H) : OddFromPeriods T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddOriginPaths.periods _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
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

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

variable [NumberField K]

def Reversal.overBase (Y : Reversal m K) {X : ComplexPoints.Compass.Integral m Y.betti.W}
    (T : Levels Y.L.j X p) : Prop :=
  ∀ a ha, (T a ha).restrictedOperators
    (fun (_ : ULift.{u} Unit) (_ : Empty) ↦ (0 : AlgebraicClosure K))
    (fun _ ↦ Y.J)

theorem even_at_origin [Fact m.Prime] (hr : RealBase K) (ht : RootTrace m K)
    (Y : Reversal m K) (hω : IsPrimitiveRoot ω m)
    {X : ComplexPoints.Compass.Integral m Y.betti.W} {T : Levels Y.L.j X p}
    (h : T.atFermat (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T) :
    ∃ Z, EvenStalkFibre (C:=Y.betti) T (Y.entire hω) Z := by
  refine h.collect hr (atMostTwo.of_trace ht) (atPrime_finite K m) _ ?_
  rintro a ha g A B (⟨rfl,rfl⟩ | ⟨z,w,hw,rfl,rfl⟩)
  · exact (T a ha).intertwines (h.2.1 a ha).1
      ((T a ha).covariance (z:=⟨()⟩) (w:=⟨()⟩) (hJ a ha) (fun i ↦ i.elim))
  · exact (T a ha).intertwines (h.2.1 a ha).1
      ((T a ha).covariance (z:=z.val ∘ Equiv.ulift) (w:=w.val ∘ Equiv.ulift)
        (h.2.1 a ha).2.2 (fun i ↦ hw i.down))

inductive EvenOriginPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.NodalAtOne (Y.ranked hω) (b 0))
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) X)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j X p),
        T.atFermat (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        EvenTraceFibre (C:=Y.betti) T hω ∧
        EvenPeriodFibre (C:=Y.betti) T P M hω (Fintype.card ι))

def EvenFromOrigins (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenOriginPaths Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromOrigins.loops {M : Rational.Models} (e : EvenFromOrigins.{u} M) :
    EvenFromLoops.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,X,s₁,b,hω,hv,hrot,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine ⟨Q,hQ,.sheaves Y X s₁ b hω hv hrot hnod s ?_⟩
  intro p hpr h₂ hpm
  obtain ⟨T,h,hJ,r⟩ := t p h₂ hpm
  obtain ⟨Z,hZ⟩ := even_at_origin hr ht Y hω h hJ
  exact ⟨Z,T,hZ,r⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.IndependentAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromOrigins (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromOrigins.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_geometric_origins : Boston.Inertial.{u,u} :=
  torsion_from_two_spherical_comparisons d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromOrigins.periods g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromOrigins.loops e) M

theorem away_from_geometric_origins : Boston.FiniteImage.{u,u} :=
  away_from_two_spherical_comparisons d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromOrigins.periods g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromOrigins.loops e) M

theorem statements_from_geometric_origins : Boston.FullResults.{u} :=
  statements_from_two_spherical_comparisons d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromOrigins.periods g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromOrigins.loops e) M

theorem witt_from_geometric_origins : Deformation.FullWittCorollary.{u} :=
  witt_from_two_spherical_comparisons d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromOrigins.periods g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromOrigins.loops e) M
end BUFM.PositiveBG

end



end


-- FermatCounts
section





/-! # A common integer from the projective fixed locus at each finite precision -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

open Hypersurface Completions
open GoodPencil
open Geometric
open scoped BigOperators

variable {r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ} {φ : K →+* AlgebraicClosure L}
    {J : Matrix W W ℤ} {T : Levels β V p}

def atResidue (z : Frobenius L) (φ : K →+* AlgebraicClosure L)
    (ξ : rootsOfUnity m K) : rootsOfUnity m (Mirror.geometric z) := by
  haveI : z.w.IsPrime := z.frob.1.1
  have he : φ ξ.val.val ^ m = 1 := by
    rw [← map_pow,← Units.val_pow_eq_pow_val,ξ.property,Units.val_one,map_one]
  let t : AInt L :=
    ⟨φ ξ.val.val,IsIntegral.of_pow (NeZero.pos m) (he.symm ▸ isIntegral_one)⟩
  have ht : t^m = 1 := Subtype.ext he
  let x := Mirror.up z (Ideal.Quotient.mk z.w t)
  have hx : x^m = 1 := by
    unfold x
    rw [← map_pow,← map_pow,ht,map_one,map_one]
  exact ⟨Units.mk0 x (fun e ↦ one_ne_zero
    (hx.symm.trans (by rw [e,zero_pow (NeZero.ne m)]))),Units.ext hx⟩

def residueAction (z : Frobenius L) (φ : K →+* AlgebraicClosure L)
    (t : α → rootsOfUnity m K) : Twist α (Mirror.geometric z) :=
  Hypersurface.diagonal (atResidue z φ ∘ t)

def fermatNumber (m q : ℕ) {F : Type u} [Field F] (u : Twist α F) : ℤ :=
  (∑ j ∈ Finset.range (m-2+1), (q:ℤ)^j) - Nat.card (u.geometric m 0 q)

def oneFibre (z : Frobenius L) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) (X : Matrix W W ℤ_[p]) : Prop :=
  Nonempty (Geometric.EtaleTrace m (Primes.norm z.v) 0 (residueAction z φ)
    ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix X)
    (fun t ↦ (Int.castRingHom ℚ_[p]).mapMatrix (r₁ t)))

theorem oneFibre.trace {X : Matrix W W ℤ_[p]}
    (hm : Fintype.card α = m) (hl : 2 < m) (ho : Odd m)
    {z : Frobenius L} (hz : z.v ∉ Reduction.atPrime L m)
    (h : oneFibre z φ r₁ X) (t) :
    ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix X *
      (Int.castRingHom ℚ_[p]).mapMatrix (r₁ t)).trace =
      (fermatNumber m (Primes.norm z.v) (residueAction z φ t) : ℚ_[p]) := by
  haveI := res_max z.v
  letI := res_finite z.v
  letI := Ideal.Quotient.field z.v.val
  have h₀ := EtaleTrace.intersection hm h
  obtain ⟨D⟩ := Intersection.trace (outer:=true) h₀ (fun _ _ ↦ rfl)
  have hP := Twist.diagonal_projective (m:=m) (Mirror.down z) (0 : residueAt z.v)
    (show 0 < 1 by decide) (atResidue z φ ∘ t) (.inl (map_zero _))
  rw [map_zero] at hP
  have hx : (0:Mirror.geometric z)^m ≠ 1 := by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one
  have hn := jacobian hm (degree_nonzero (Mirror.down z) hz) hx
  have hf : Finite ((residueAction z φ t).geometric m 0 (Primes.norm z.v ^ 1)) := by
    letI := Twist.FixedChart.finite (x:=(0:Mirror.geometric z)) (m:=m) hP.transverse
    exact Finite.of_surjective (Twist.FixedChart.compare hm) (Twist.FixedChart.compare hm).surjective
  have eq := D.fixed hn 1 (by decide) t hf hP
  have hodd : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  rw [Groups.alternating,Cohomology.alternating_eq _ hodd,Matrix.trace_mul_comm] at eq
  simp only [pow_one] at eq
  unfold fermatNumber
  rw [Int.cast_sub,Int.cast_sum]
  simp only [Int.cast_natCast,Int.cast_pow]
  rw [eq,sub_sub_cancel]

theorem trace_cast {D : Type*} [CommRing D] (f : ℤ_[p] →+* D)
    (X : Matrix W W ℤ_[p]) (A : Matrix W W ℤ) :
    f ((X * (Int.castRingHom _).mapMatrix A).trace) =
    (f.mapMatrix X * (Int.castRingHom _).mapMatrix A).trace := by
  rw [← FiniteMonodromy.extend_integer f,← map_mul]
  exact AddMonoidHom.map_trace f _

theorem oneFibre.first {X : Matrix W W ℤ_[p]}
    (hm : Fintype.card α = m) (hl : 2 < m) (ho : Odd m)
    {z : Frobenius L} (hz : z.v ∉ Reduction.atPrime L m)
    (h : oneFibre z φ r₁ X) {T₁ : Level β V p a}
    (hadd : T₁.hasAddition) (hX : ∀ i j, toZModPow a (X i j) =
      T₁.origin z.φ⁻¹ (Pi.single j 1) i) (t) :
    (∑ i, T₁.origin z.φ⁻¹ (fun j ↦ (r₁ t j i : ZMod (p^a))) i) =
      (fermatNumber m (Primes.norm z.v) (residueAction z φ t) : ZMod (p^a)) := by
  have eq : (X * (Int.castRingHom ℤ_[p]).mapMatrix (r₁ t)).trace =
      (fermatNumber m (Primes.norm z.v) (residueAction z φ t) : ℤ_[p]) := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [trace_cast,map_intCast]
    exact h.trace hm hl ho hz t
  have hc : (toZModPow a).mapMatrix X = T₁.columns z.φ⁻¹ := Matrix.ext hX
  have he := congrArg (toZModPow a) eq
  rw [trace_cast,map_intCast,hc] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (hadd.linear _ z.φ⁻¹ (fun j ↦ (r₁ t j i : ZMod (p^a)))) i

namespace Levels

def fermatComparisons (T : Levels β V p) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) (J : Matrix W W ℤ) : Prop :=
  ∃ B, ∀ a ha, (T a ha).integralAtInfinity B ∧
    (T a ha).hasAddition ∧ (T a ha).cupFunction J ∧
    (T a ha).restrictedOperators (labelledRoot φ) r₁ ∧
    ∀ z : Frobenius L, z.v ∉ Reduction.atPrime L p → z.v ∉ Reduction.atPrime L m →
      fixesRoots m z.φ⁻¹ → ∃ X : Matrix W W ℤ_[p],
        (∀ i j, toZModPow a (X i j) = (T a ha).origin z.φ⁻¹ (Pi.single j 1) i) ∧
        oneFibre z φ r₁ X

theorem fermatComparisons.residues (h : T.fermatComparisons φ r₁ J)
    (hm : Fintype.card α = m) (hl : 2 < m) (ho : Odd m) : T.atFermat φ r₁ J := by
  obtain ⟨B,H⟩ := h
  refine ⟨⟨B,fun a ha ↦ (H a ha).1⟩,fun a ha ↦
    ⟨(H a ha).2.1,(H a ha).2.2.1,(H a ha).2.2.2.1⟩,?_⟩
  intro z hp hz hg t
  refine ⟨fermatNumber m (Primes.norm z.v) (residueAction z φ t),fun a ha ↦ ?_⟩
  obtain ⟨X,hX,HX⟩ := (H a ha).2.2.2.2 z hp hz hg
  exact HX.first hm hl ho hz (H a ha).2.1 hX t

end Levels

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

inductive OddCountPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2),
        T.fermatComparisons Q.subfield.toRingHom (Y.ops hz).a (Y.ops hz).J.val ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddTraceFibre (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        T.fermatComparisons Q.subfield.toRingHom (Y.ops hz).a (Y.ops hz).J.val ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddTraceFibre (Y.ops hz) Q T ∧
        OddPeriodFibre (Y.ops hz) Q T R₀ H₀ h₀ P₀ D₀)

theorem OddCountPaths.origins (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddCountPaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddOriginPaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,⟨T,a,b,c⟩,⟨G,hG,f,k⟩⟩
  have hs := slot_count (admissible D e).injective
  have hZ := a.residues hs (Hypersurface.slot_dimension D) D.odd
  refine .sheaves s Y X hd hc hb hp ⟨T,hZ,b,c⟩ ⟨G,hG,f,?_⟩
  dsimp only
  intro ℓ hl g i j
  obtain ⟨T',a',h'⟩ := k ℓ g i j
  exact ⟨T',a'.residues hs (Hypersurface.slot_dimension D) D.odd,h'⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromCounts (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddCountPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromCounts.origins {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromCounts T H) : OddFromOrigins T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddCountPaths.origins _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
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

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

inductive EvenCountPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.NodalAtOne (Y.ranked hω) (b 0))
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) X)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j X p),
        T.fermatComparisons (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        EvenTraceFibre (C:=Y.betti) T hω ∧
        EvenPeriodFibre (C:=Y.betti) T P M hω (Fintype.card ι))

def EvenFromCounts (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenCountPaths Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromCounts.origins {M : Rational.Models} (e : EvenFromCounts.{u} M) :
    EvenFromOrigins.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,X,s₁,b,hω,hv,hrot,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine ⟨Q,hQ,.sheaves Y X s₁ b hω hv hrot hnod s ?_⟩
  intro p hpr h₂ hpm
  obtain ⟨T,h,hJ,r⟩ := t p h₂ hpm
  exact ⟨T,h.residues (by simp) hm ho,hJ,r⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.IndependentAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCounts (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromCounts.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_fermat_counts : Boston.Inertial.{u,u} :=
  torsion_from_geometric_origins d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromCounts.origins g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromCounts.origins e) M

theorem away_from_fermat_counts : Boston.FiniteImage.{u,u} :=
  away_from_geometric_origins d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromCounts.origins g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromCounts.origins e) M

theorem statements_from_fermat_counts : Boston.FullResults.{u} :=
  statements_from_geometric_origins d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromCounts.origins g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromCounts.origins e) M

theorem witt_from_fermat_counts : Deformation.FullWittCorollary.{u} :=
  witt_from_geometric_origins d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromCounts.origins g.2⟩ c' a₀ r
    (RealCohomology.IntegralPencil.EvenFromCounts.origins e) M
end BUFM.PositiveBG

end



end
