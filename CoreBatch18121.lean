import CoreBatch18112
import FermatPeriods
import FiltrationRecovery


-- FermatSection
section



/-! # Rational comparison before taking the character factors of a section -/

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange Native
open scoped TensorProduct
variable {N : Type u} [Field N] {ζ : N}
    {C₀ : Graded (Line N m) (symmetry s N)} {r₀ : Full C₀}
    {j₀ : N →+* ℂ}
set_option maxHeartbeats 10000000


open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

structure FermatCrystal (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (p : ℕ) [Fact p.Prime] (s : ι → ZMod m) (E : Type u) [Field E] where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  a : (Slots s → rootsOfUnity m E) →* Matrix W W (PrimeField.{u} p)
  φ : Matrix W W (PrimeField.{u} p)
  invertible : IsUnit φ
  commute : ∀ z, φ * a z = a z * φ
  J : Type u
  [fJ : Fintype J]
  [dJ : DecidableEq J]
  U : HodgeAction (Slots s → rootsOfUnity m E) J (PrimeField.{u} p)
  comparison : Filtered.Comparison a U (RingHom.id (PrimeField.{u} p))
  bottom : comparison.fil 0 = ⊤
  top : comparison.fil ((↑(m-2:ℕ):ℤ)+1) = ⊥
  periods : Shared.RationalPoint.comparison (Ω.family.field p) (Ω.family.order p)
    φ comparison.fil

attribute [instance] FermatCrystal.fin FermatCrystal.dec FermatCrystal.fJ FermatCrystal.dJ

namespace FermatCrystal
variable (G₀ : FermatCrystal Ω p s N)

def graded (M : LocalPeriods Ω) : GradedCrystal p s N where
  W := G₀.W
  a := G₀.a
  φ := G₀.φ
  invertible := G₀.invertible
  commute := G₀.commute
  J := G₀.J
  U := G₀.U
  comparison := G₀.comparison
  bottom := G₀.bottom
  top := G₀.top
  weak := Shared.RationalPoint.weak _ _ (M.criterion p) G₀.invertible
    G₀.comparison.decreasing G₀.bottom G₀.top G₀.periods

def localMatch (t : PrimeField.{u} p →+* L) (r : N →+* L) (r₀ : Full C₀) : Prop :=
  letI := (atZero N m).toAlgebra
  letI := r.toAlgebra
  letI := t.toAlgebra
  ∃ u : L ⊗[PrimeField.{u} p] (G₀.J → PrimeField.{u} p) ≃ₗ[L] L ⊗[N] (N ⊗[Line N m] C₀.V),
    (∀ z x, u (((G₀.U.a z).mulVecLin).baseChange L x) = (r₀ z).baseChange L (u x)) ∧
    ∀ k x, u (((G₀.U.d k).mulVecLin).baseChange L x) =
      ((C₀.d k).baseChange N).baseChange L (u x)

end FermatCrystal
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

variable {B : PlaceData p E K₀} {x : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x) D.m}

open Ground
variable {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m) (hξ : IsPrimitiveRoot ξ₀ D.m)
    {t : K} (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L)

namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E]
open Filtered.Conjugate
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 930000
variable {hz hξ ht Y b} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}

open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ}


open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

structure FermatSection (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (t₀ : PrimeField.{u} p →+* L)
    (hz : IsPrimitiveRoot ζ D.m) (ht : t ^ D.m ≠ 1) (H : marked j₀ C₀ r₀)
    (b : K →+* L) where
  crystal : FermatCrystal Ω p (labels D e) N
  matchZero : crystal.localMatch t₀ (b.comp (algebraMap N K)) r₀
  deRham : Filtered.Comparison
    ((t₀.mapMatrix.toMonoidHom.comp crystal.a).comp (symmetry (labels D e) N).subtype)
    (FermatRank.family hz C₀ (H.complex.formula hz j₀ C₀)).coordinates.B
    (b.comp (atSection (algebraMap N K) ht))

variable {H : marked j₀ C₀ r₀}

def FermatSection.sectionFibre {t₀ : PrimeField.{u} p →+* L} {b₀ : K →+* L}
    (X : FermatSection Ω t₀ hz ht H b₀) (M : LocalPeriods Ω) : SectionFibre t₀ hz ht H b₀ :=
  ⟨X.crystal.graded M, X.matchZero, X.deRham⟩

end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end


noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000

open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])

open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) 
open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} {H : marked j₀ C₀ r₀}

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

def fermatFirst {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z) (hφ : ∀ y, φ (Z.j y) = Z.j (σ y))
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) {b₀ : K →+* L}
    (X : FermatSection Ω (via e₀) hz ht H b₀) : Prop :=
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  let F := FilteredField.data P hφ
  ∃ C : CoefficientFields.PrimeComparison Z
      (F.wholeTest.comparison (degree_mul p) (degree_fixed σ))
      ((down p).toRingHom.mapMatrix X.crystal.φ) V₁
      (fun _ : PUnit.{u+1} ↦ RingHom.id L)
      (fun _ ↦ X.deRham.fil),
    ∀ a x, value C.e ((algebraMap ℚ_[p] Z.F).mapMatrix (((down p).toRingHom.mapMatrix) (X.crystal.a a.val)) *ᵥ x) =
      (U₀ a).mulVecLin.baseChange Z.R (value C.e x)


end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial
variable (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)


open SinglePlace.OrdinaryGrading

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

def pointFermat (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀)
    {x : K} (ht : x ^ D.m ≠ 1) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI := structureMap w₀
      let T := completionOver d₀ (h₀ p)
      let σ := constantOperator d₀ (h₀ p) (H₀.all.stable p)
      ∃ X : ReferenceLabel.FermatSection Ω (via T) hz ht Hc (PlaceRing.atField w₀.v),
        ReferenceLabel.fermatFirst Z
          (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype))
          T σ (P₀ w₀)
          (fun y ↦ (operator_identifies d₀ (h₀ p) (H₀.all.stable p) y).symm)
          (originalAction p O₁) X

variable {R₀ H₀ h₀ P₀ ht Hc}
omit [DecidableEq ι] in
theorem pointFermat.sectionData (M : LocalPeriods Ω)
    (h : pointFermat O₁ ρ Ω R₀ H₀ h₀ P₀ Hc ht) :
    pointSection O₁ ρ R₀ H₀ h₀ P₀ Hc ht := by
  intro v a ha hm hu w hw
  obtain ⟨X,hX⟩ := h v a ha hm hu w hw
  exact ⟨X.sectionFibre M,hX⟩

end IntegralStalk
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

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

def oddStalkFermat (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀) (c : T.Tower) : Prop :=
  let Y := FermatRank.family hz C₀ (Hc.complex.formula hz j₀ C₀)
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      let ρ := (c.stalk η).comp Q'.emb
      (∀ j : K →+* TateFixed.A p, ∃ s : AlgebraicClosure K →+* TateFixed.A p,
        (∀ a : K, s (algebraMap K _ a) = j a) ∧
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.nonzeroSmooth O ρ R₀.cris (algebraMap H K t) ∧
        IntegralStalk.pointFermat O ρ Ω R₀ H₀ h₀ P₀ Hc ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}

omit [DecidableEq ι] in
theorem oddStalkFermat.localData (c : T.Tower) (M : LocalPeriods Ω)
    (h : oddStalkFermat Ω O Q T R₀ H₀ h₀ P₀ Hc c) :
    oddStalkLocalPeriods O Q T R₀ H₀ h₀ P₀ Hc c := by
  intro Y K _ _ _ _ _ _ _ _ _ _ _ w Q' hY hK hs z hx
  obtain ⟨hh,hsm,hc⟩ := h w Q' hY hK hs z hx
  exact ⟨hh,hsm, IntegralStalk.pointFermat.sectionData _ _ M hc⟩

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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle


inductive OddFermatComparisonPaths (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).KatzAtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (P : Fin (D.m-1) → Piece (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (s : Piece.sequence P),
      let C := Piece.graded P s
      ∃ (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtPole (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkFermat Ω ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFermatMaps (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddFermatComparisonPaths T hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e





theorem OddFermatMaps.maps {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (M : LocalPeriods T) (X : OddFermatMaps hF hD T H) :
    OddPencilMaps hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨P,s,r,hC,b,hw⟩ := w
  refine .sheaves hb t ⟨P,s,r,hC,b,?_⟩
  intro ℓ _ hℓ hk hd h
  obtain ⟨Y₀,hnat,h0,hf⟩ := hw ℓ hℓ hk hd h
  exact ⟨Y₀,hnat,h0,fun c ↦
    ⟨(hf c).1,oddStalkFermat.localData c M (hf c).2⟩⟩

end CharacterPair
end BUFM.PositiveBG
end

end


-- RationalPeriodBounds
section



/-! # Bounds from the rational and the moving comparison isomorphisms -/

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

open FermatGround

open BUFM.PositiveBG.SinglePlace.Hodge
open InvariantBasis BUFM.Periods.Weil.Splitting.Spectral.Unprojected

section
variable {K₁ L₁ Y V I : Type u} [Field K₁] [Field L₁] [Algebra K₁ L₁]
    [Field Y] [Algebra K₁ Y] [Algebra ℚ_[p] Y]
    [AddCommGroup V] [Module K₁ V] [FiniteDimensional K₁ V]
    [AddCommGroup I] [Module ℚ_[p] I] [FiniteDimensional ℚ_[p] I]
    {l : L₁ →ₐ[K₁] Y} {Λ : ℤ → Set Y}
    {f : ℤ → Submodule L₁ (L₁ ⊗[K₁] V)}
    {d' : (Y ⊗[K₁] V) ≃ₗ[Y] (Y ⊗[ℚ_[p]] I)}

structure ResidueTest (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] Y] (l : L₁ →ₐ[K₁] Y)
    (Λ : ℤ → Set Y) : Prop where
  symbols : letI := cpBase (standardCp p)
            ∃ _ : Algebra L₁ (standardCp p).C,
              Nonempty (Symbols.Parameter ℚ_[p] l Λ (standardCp p).C)
  exhaustive : ∀ x, ∃ j, x ∈ Λ j
  separated : ∀ x, (∀ j, x ∈ Λ j) → x = 0

theorem ResidueTest.bounds (B : ResidueTest p l Λ)
    (hf : Antitone f) (hd : ∀ n x, x ∈ periodStep l Λ f n ↔ Trivialization.step Λ n (d' x)) :
    (∃ n, f n = ⊤) ∧ (∃ n, f n = ⊥) := by
  letI := cpBase (standardCp p)
  obtain ⟨a,⟨S⟩⟩ := B.symbols
  exact comparison_bounds S hf hd B.exhaustive B.separated

end

theorem field_residue {K₁ L₁ : Type u} [Field K₁] [Field L₁] [Algebra K₁ L₁]
    [Algebra K₁ P.Y] (b : L₁ →+* A p) (l : L₁ →ₐ[K₁] P.Y)
    (hl : ∀ x, l x = P.ι (b x)) : ResidueTest p l (step P W) := by
  letI := cpBase (standardCp p)
  letI := ((emb (standardCp p)).comp b).toAlgebra
  refine ⟨⟨inferInstance,⟨?_⟩⟩, W.exhaustive, W.separated⟩
  exact {
    O := W.O
    θ := W.θ
    t := W.t
    nz := W.nz
    positive := W.positive
    zero := W.zero
    field := by
      intro a
      rw [hl a]
      exact W.closure (b a)
    filtration := fun _ _ ↦ Iff.rfl }

namespace RationalPoint

theorem bounded {I : Type u} [Fintype I]
    {φ : Matrix I I (PrimeField.{u} p)} {F : ℤ → Submodule (PrimeField.{u} p) (I → PrimeField.{u} p)}
    (hF : Antitone F) (hc : comparison P W φ F) :
    (∃ i, F i = ⊤) ∧ (∃ i, F i = ⊥) := by
  letI := base P
  letI := scalars.{u} B
  obtain ⟨U,_,_,Y,ag,md,fd,f,g,hfg⟩ := hc
  have hg : Function.Surjective g := LinearMap.range_eq_top.mp
    (hfg.imageD.trans (Submodule.baseChange_top P.Y))
  let e := LinearEquiv.ofBijective g ⟨hfg.injectD,hg⟩
  have ht := field_residue P W (constants p (A p)).toRingHom (localMap P) (on_constants P)
  have hd : ∀ n x, x ∈ periodStep (localMap P) (step P W) (extendSteps F) n ↔
      Trivialization.step (step P W) n (e.symm x) := by
    intro n x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [LinearEquiv.symm_apply_apply]
    exact hfg.filtered n y
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ht.bounds (extend_anti hF) hd
  let m := TensorProduct.lid (PrimeField.{u} p) (I → PrimeField.{u} p)
  constructor
  · refine ⟨a,Submodule.eq_top_iff'.mpr ?_⟩
    intro x
    have hy : m.symm x ∈ extendSteps F a := ha.symm ▸ Submodule.mem_top
    change m (m.symm x) ∈ F a at hy
    rwa [LinearEquiv.apply_symm_apply] at hy
  refine ⟨b,bot_unique ?_⟩
  intro x hx
  have hy : m.symm x ∈ extendSteps F b := by
    change m (m.symm x) ∈ F b
    rwa [LinearEquiv.apply_symm_apply]
  rw [hb,Submodule.mem_bot] at hy
  rw [Submodule.mem_bot]
  exact m.symm.injective (hy.trans (map_zero _).symm)

end RationalPoint

def testAt {G L : Type u} [Group G] [Field L] [Algebra ℚ_[p] L]
    (Z : RationalPeriods ℚ_[p] G) (i : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ} (P : AtPlace Z L i σ φ z) : Prop :=
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := i.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  letI := scalarRing P.B.j ℚ_[p]
  ResidueTest p P.B.i P.Λ

def allResidues (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K] (w : PointAt K p),
    letI : IsDomain (PlaceRing.O w.v) := (SinglePlace.OrdinaryGrading.integral w).domain
    letI : Field (localField w) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w).domain
    letI := structureMap w
    testAt (localPeriods (h₀ p) (position w)) (completionOver (position w) (h₀ p))
      (constantOperator (position w) (h₀ p) (H₀.all.stable p)) (P₀ w)

theorem Criteria.allResidues {F : Family.{u}} {m : Matches F}
    {H : F.base.rings.BaseLaws} {h : Valid F.base.rings.cris} (C : Criteria F m H h)
    (hs : senRational) : allResidues F.base.rings H h (@Criteria.fields F m H h C hs) := by
  intro p _ K _ _ w
  let d := position w
  letI : IsDomain (PlaceRing.O w.v) := (SinglePlace.OrdinaryGrading.integral w).domain
  letI : Field (localField w) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w).domain
  letI := structureMap w
  letI := overConstants d (h p) (F.field p)
  letI := (completionOver d (h p)).toRingHom.toAlgebra
  let b := d.i.F.val.comp ((copy ℚ_[p] d.i.F).toAlgHom.comp (identifyLocal d).toAlgHom)
  exact field_residue (F.field p) (F.order p) b.toRingHom
    (overLocal d (h p) (F.field p) (m.unramified p)) (fun _ ↦ rfl)
end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange Native
open scoped TensorProduct
variable {N : Type u} [Field N] {ζ : N}
    {C₀ : Graded (Line N m) (symmetry s N)} {r₀ : Full C₀}
    {j₀ : N →+* ℂ}
set_option maxHeartbeats 10000000


open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

structure ComparedCrystal (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (p : ℕ) [Fact p.Prime] (s : ι → ZMod m) (E : Type u) [Field E] where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  a : (Slots s → rootsOfUnity m E) →* Matrix W W (PrimeField.{u} p)
  φ : Matrix W W (PrimeField.{u} p)
  invertible : IsUnit φ
  commute : ∀ z, φ * a z = a z * φ
  J : Type u
  [fJ : Fintype J]
  [dJ : DecidableEq J]
  U : HodgeAction (Slots s → rootsOfUnity m E) J (PrimeField.{u} p)
  comparison : Filtered.Comparison a U (RingHom.id (PrimeField.{u} p))
  periods : Shared.RationalPoint.comparison (Ω.family.field p) (Ω.family.order p)
    φ comparison.fil

attribute [instance] ComparedCrystal.fin ComparedCrystal.dec ComparedCrystal.fJ ComparedCrystal.dJ

namespace ComparedCrystal
variable (G₀ : ComparedCrystal Ω p s N)

def localMatch (t : PrimeField.{u} p →+* L) (r : N →+* L) (r₀ : Full C₀) : Prop :=
  letI := (atZero N m).toAlgebra
  letI := r.toAlgebra
  letI := t.toAlgebra
  ∃ u : L ⊗[PrimeField.{u} p] (G₀.J → PrimeField.{u} p) ≃ₗ[L] L ⊗[N] (N ⊗[Line N m] C₀.V),
    (∀ z x, u (((G₀.U.a z).mulVecLin).baseChange L x) = (r₀ z).baseChange L (u x)) ∧
    ∀ k x, u (((G₀.U.d k).mulVecLin).baseChange L x) =
      ((C₀.d k).baseChange N).baseChange L (u x)


open BUFM.Periods.Weil.RationalDescent Trivialization
variable [CharZero N] {r : N →+* L} {t : PrimeField.{u} p →+* L}

omit [DecidableEq ι] in
theorem absent (hs : Function.Injective s) (hz : IsPrimitiveRoot ζ m)
    (H : marked j₀ C₀ r₀) (h : G₀.localMatch t r r₀)
    (k : ℤ) (hk : k < 0 ∨ (↑(m - 2 : ℕ) : ℤ) < k) :
    G₀.U.d k = 0 := by
  letI := (atZero N m).toAlgebra
  letI := r.toAlgebra
  letI := t.toAlgebra
  obtain ⟨u,_,hD⟩ := h
  obtain ⟨hr,hd⟩ := H.formula hz
  obtain ⟨b,hb⟩ := FermatRank.lineBasis r₀ (anchor_primitive hz) hr
  have he : (C₀.d k).baseChange N = 0 := by
    apply b.ext
    intro i
    have hi := degree_bounds hs hz hz (geometric_degree i)
    have hn : Ground.index i ≠ k := by omega
    rw [hd k i _ (hb i), if_neg hn, zero_smul, LinearMap.zero_apply]
  have hn (x : G₀.J → PrimeField.{u} p) : G₀.U.d k *ᵥ x = 0 := by
    have ht : (1:L) ⊗ₜ[PrimeField.{u} p] (G₀.U.d k *ᵥ x) = 0 := by
      apply u.injective
      rw [map_zero]
      have h' := hD k ((1:L) ⊗ₜ[PrimeField.{u} p] x)
      rw [LinearMap.baseChange_tmul,he,LinearMap.baseChange_zero,LinearMap.zero_apply] at h'
      exact h'
    funext i
    apply (algebraMap (PrimeField.{u} p) L).injective
    have hx := congrFun (congrArg (Copies.vectors (PrimeField.{u} p) L G₀.J) ht) i
    rw [Copies.vectors_tmul,mul_one,map_zero,Pi.zero_apply] at hx
    exact hx.trans (map_zero _).symm
  exact Matrix.ext_of_mulVec_single fun j ↦ (hn _).trans (Matrix.zero_mulVec _).symm

omit [DecidableEq ι] in
theorem limits (hs : Function.Injective s) (hz : IsPrimitiveRoot ζ m)
    (H : marked j₀ C₀ r₀) (h : G₀.localMatch t r r₀) :
    G₀.comparison.fil 0 = ⊤ ∧ G₀.comparison.fil ((↑(m-2:ℕ):ℤ)+1) = ⊥ := by
  obtain ⟨lo,hi⟩ := Shared.RationalPoint.bounded _ _ G₀.comparison.decreasing G₀.periods
  exact G₀.comparison.endpoints (G₀.absent hs hz H h) lo hi

def fixed (hs : Function.Injective s) (hz : IsPrimitiveRoot ζ m)
    (H : marked j₀ C₀ r₀) (h : G₀.localMatch t r r₀) : FermatCrystal Ω p s N where
  W := G₀.W
  a := G₀.a
  φ := G₀.φ
  invertible := G₀.invertible
  commute := G₀.commute
  J := G₀.J
  U := G₀.U
  comparison := G₀.comparison
  bottom := (G₀.limits hs hz H h).1
  top := (G₀.limits hs hz H h).2
  periods := G₀.periods

end ComparedCrystal
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

variable {B : PlaceData p E K₀} {x : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x) D.m}

open Ground
variable {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m) (hξ : IsPrimitiveRoot ξ₀ D.m)
    {t : K} (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L)

namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E]
open Filtered.Conjugate
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 930000
variable {hz hξ ht Y b} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}

open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ}


open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

structure ComparedSection (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (t₀ : PrimeField.{u} p →+* L)
    (hz : IsPrimitiveRoot ζ D.m) (ht : t ^ D.m ≠ 1) (H : marked j₀ C₀ r₀)
    (b : K →+* L) where
  crystal : ComparedCrystal Ω p (labels D e) N
  matchZero : crystal.localMatch t₀ (b.comp (algebraMap N K)) r₀
  deRham : Filtered.Comparison
    ((t₀.mapMatrix.toMonoidHom.comp crystal.a).comp (symmetry (labels D e) N).subtype)
    (FermatRank.family hz C₀ (H.complex.formula hz j₀ C₀)).coordinates.B
    (b.comp (atSection (algebraMap N K) ht))

variable {H : marked j₀ C₀ r₀}

def ComparedSection.atZero {t₀ : PrimeField.{u} p →+* L} {b₀ : K →+* L}
    (X : ComparedSection Ω t₀ hz ht H b₀) : FermatSection Ω t₀ hz ht H b₀ :=
  ⟨X.crystal.fixed (admissible D e).injective hz H X.matchZero,X.matchZero,X.deRham⟩

end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

end


-- MovingComparison
section


/-! # The comparison at a moving section with its intrinsic filtration -/

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000

open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])

open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) 
open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} {H : marked j₀ C₀ r₀}

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

open scoped TensorProduct
def intrinsicFirst {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z) (hφ : ∀ y, φ (Z.j y) = Z.j (σ y))
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) {b₀ : K →+* L}
    (X : ComparedSection Ω (via e₀) hz ht H b₀) : Prop :=
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  let F := FilteredField.data P hφ
  let f := fun j ↦ Copies.fromCoordinates Z.F (X.deRham.fil j)
  let R := (down p).toRingHom.mapMatrix X.crystal.φ
  ∃ b : (Z.R ⊗[Z.F] (X.crystal.W → Z.F)) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] (W → ℚ_[p])),
    (∀ g x, operate (Z.σ g).toAlgHom (V₁ g).mulVecLin (value b x) = value b x) ∧
    (F.wholeTest.comparison (degree_mul p) (degree_fixed σ)).geometric
      (fun x ↦ (algebraMap ℚ_[p] Z.F).mapMatrix R *ᵥ (σ ∘ x)) f b ∧
    ∀ a x, value b ((algebraMap ℚ_[p] Z.F).mapMatrix (((down p).toRingHom.mapMatrix) (X.crystal.a a.val)) *ᵥ x) =
      (U₀ a).mulVecLin.baseChange Z.R (value b x)

theorem intrinsicFirst.recover {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z) (hφ : ∀ y, φ (Z.j y) = Z.j (σ y))
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) {b₀ : K →+* L}
    (X : ComparedSection Ω (via e₀) hz ht H b₀)
    (hr : Shared.testAt Z e₀ σ P)
    (hc : intrinsicFirst Z V₁ e₀ σ P hφ U₀ X) :
    fermatFirst Z V₁ e₀ σ P hφ U₀ X.atZero := by
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  letI := scalarRing P.B.j ℚ_[p]
  obtain ⟨b,hg,hc,hu⟩ := hc
  have ht := Copies.fromCoordinates_anti (K:=Z.F) X.deRham.decreasing
  obtain ⟨d,_,hd⟩ := hc.2
  have hQ : Shared.ResidueTest p P.B.i P.Λ := hr
  obtain ⟨lo,hi⟩ := hQ.bounds ht hd
  exact ⟨{ f := fun j ↦ Copies.fromCoordinates Z.F (X.deRham.fil j)
           flags := fun _ _ ↦ (Copies.coordinates _).symm
           anti := ht
           lo := lo
           hi := hi
           e := b
           galois := hg
           filtered := hc }, hu⟩

end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial
variable (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)


open SinglePlace.OrdinaryGrading

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

def pointIntrinsic (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀)
    {x : K} (ht : x ^ D.m ≠ 1) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI := structureMap w₀
      let T := completionOver d₀ (h₀ p)
      let σ := constantOperator d₀ (h₀ p) (H₀.all.stable p)
      ∃ X : ReferenceLabel.ComparedSection Ω (via T) hz ht Hc (PlaceRing.atField w₀.v),
        ReferenceLabel.intrinsicFirst Z
          (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype))
          T σ (P₀ w₀)
          (fun y ↦ (operator_identifies d₀ (h₀ p) (H₀.all.stable p) y).symm)
          (originalAction p O₁) X

variable {R₀ H₀ h₀ P₀ ht Hc}
omit [DecidableEq ι] in
theorem pointIntrinsic.comparison (M : Shared.allResidues R₀ H₀ h₀ P₀)
    (h : pointIntrinsic O₁ ρ Ω R₀ H₀ h₀ P₀ Hc ht) :
    pointFermat O₁ ρ Ω R₀ H₀ h₀ P₀ Hc ht := by
  intro v a ha hm hu w hw
  obtain ⟨X,hX⟩ := h v a ha hm hu w hw
  let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
  letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
  letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
  letI := structureMap w₀
  refine ⟨X.atZero,?_⟩
  exact ReferenceLabel.intrinsicFirst.recover _ _ _ _ (P₀ w₀) _ _ X (M w₀) hX

end IntegralStalk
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

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

def oddStalkIntrinsic (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀) (c : T.Tower) : Prop :=
  let Y := FermatRank.family hz C₀ (Hc.complex.formula hz j₀ C₀)
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      let ρ := (c.stalk η).comp Q'.emb
      (∀ j : K →+* TateFixed.A p, ∃ s : AlgebraicClosure K →+* TateFixed.A p,
        (∀ a : K, s (algebraMap K _ a) = j a) ∧
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.nonzeroSmooth O ρ R₀.cris (algebraMap H K t) ∧
        IntegralStalk.pointIntrinsic O ρ Ω R₀ H₀ h₀ P₀ Hc ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}

omit [DecidableEq ι] in
theorem oddStalkIntrinsic.comparison (c : T.Tower) (M : Shared.allResidues R₀ H₀ h₀ P₀)
    (h : oddStalkIntrinsic Ω O Q T R₀ H₀ h₀ P₀ Hc c) :
    oddStalkFermat Ω O Q T R₀ H₀ h₀ P₀ Hc c := by
  intro Y K _ _ _ _ _ _ _ _ _ _ _ w Q' hY hK hs z hx
  obtain ⟨hh,hsm,hc⟩ := h w Q' hY hK hs z hx
  exact ⟨hh,hsm, IntegralStalk.pointIntrinsic.comparison _ _ M hc⟩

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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle


inductive OddIntrinsicPeriodPaths (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).KatzAtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (P : Fin (D.m-1) → Piece (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (s : Piece.sequence P),
      let C := Piece.graded P s
      ∃ (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtPole (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkIntrinsic Ω ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddIntrinsicPeriods (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddIntrinsicPeriodPaths T hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e





theorem OddIntrinsicPeriods.maps {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddIntrinsicPeriods hF hD T H) :
    OddFermatMaps hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨P,s,r,hC,b,hw⟩ := w
  have M : Shared.allResidues T.family.base.rings H₀ h₀ (@Shared.Criteria.fields T.family m H₀ h₀ (@Shared.criteria T.family m H₀ h₀ i (c.withScalar d₀).full) hs) := @Shared.Criteria.allResidues T.family m H₀ h₀ (@Shared.criteria T.family m H₀ h₀ i (c.withScalar d₀).full) hs
  refine .sheaves hb t ⟨P,s,r,hC,b,?_⟩
  intro ℓ _ hℓ hk hd h
  obtain ⟨Y₀,hnat,h0,hf⟩ := hw ℓ hℓ hk hd h
  exact ⟨Y₀,hnat,h0,fun c ↦
    ⟨(hf c).1,oddStalkIntrinsic.comparison c M (hf c).2⟩⟩

end CharacterPair
end BUFM.PositiveBG
end

end
