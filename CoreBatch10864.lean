import CoreBatch10863
import CoreBatch10458
import BUFM.FiniteAvoidance
import CoreBatch10769
import CoreBatch10854
import CoreBatch10844
import CoreBatch10845
import Extended755.E308
import Extended755.E310
import CoreBatch10856
import CoreBatch10859
import CoreBatch10851
import Extended755.E349


-- Extended755.E276
section



/-! # Both initial cusps with their smooth factors, centering formulas and regular open cosets -/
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

open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open LocalIndices.Roster.CMFactors.FullComponents
open DefiniteCatalogue.Intrinsic.Spherical
open LocalWD LocalWD.ScalarInertia PlaceRing
open LocalFactors.LocalSupport
variable {N : Type u} [Field N] [NumberField N] {d : ℕ}
/-- Both avoidance statements on the same spectrum, including the
actual smooth local factors above both rational primes. -/
def BothInitialCusps (W : Published.CuspidalData.{u}) : Prop :=
  ∃ (E : ArtinInputs.{u}) (D : DefiniteCatalogue.{u}),
    let X := W.packets.spectrum.catalogue
    InitialAt (X.intrinsic E) (X.table E) D ∧
      InitialCusps (X.intrinsic E).data (X.table E) (original W E) D

theorem both_initial_cusps_with_all_comparisons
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
    BothInitialCusps W := by
  obtain ⟨E,D,h,hs⟩ := initial_cusps_with_the_smooth_steinberg_twists
    W E₁ U iC m₁ B Φ hΦ hP hS hL hr A S T₀ g c' a₀ r e M
  obtain ⟨R,_⟩ := h.1
  exact ⟨E,D,h,keep_all_comparisons hs R⟩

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

open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open LocalIndices.Roster.CMFactors.FullComponents
open DefiniteCatalogue.Intrinsic.Spherical
open LocalWD LocalWD.ScalarInertia PlaceRing
open LocalFactors.LocalSupport
variable {N : Type u} [Field N] [NumberField N] {d : ℕ}
theorem BothInitialCusps.forget {W : Published.CuspidalData.{u}} (h : BothInitialCusps W) :
    ClassStartsOnOneSpectrum.{u} := by
  obtain ⟨E,D,h₀,_⟩ := h
  exact InitialFor.forget (W:=W.packets.spectrum) ⟨E,D,h₀⟩

end BUFM.PositiveBG.SameSpectrum
end
end


-- Extended755.E281
section


/-! # The integral polarized representation over the real field and its reduction -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000
open SingleBlock Dwork.Correction IntermediateField

open SinglePlace.BaseChange.Satake.Cuspidal
open SinglePlace.BaseChange.LocalComparison.Common
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 950000

open BUFM.PositiveBG.SameSpectrum


open BUFM.PositiveBG.PolarExtension
variable {φ : F →+* ℂ}

/-- The integral extension and its full reduction, with the identical
real involution and original coefficient embedding throughout. -/
def IntegralPolarization (b : PotentialCMData s I Q W₀) : Prop :=
  ∃ (x : GK L) (ψ : L →+* ℂ) (χ : GK L →* s.R.Dˣ)
    (t : GK L →* Target (Rows (D.JAny × Fin n) O) s.R.D),
    RealLift ψ x ∧ W₀.emb x = c ∧ PrescribedMultiplier b χ ∧
    t.comp Q.emb = inclusion s.r (seedFactor s.f η s.j) ∧ t x = reflection s.q ∧
    AdicPoints t ∧ PolarExtension.component.comp t = Q.quadratic b.first.degree ∧ PolarExtension.multiplier.comp t = χ ∧
    (∀ t' : GK L →* Target (Rows (D.JAny × Fin n) O) s.R.D,
      t'.comp Q.emb = inclusion s.r (seedFactor s.f η s.j) → t' x = reflection s.q → t' = t) ∧
    let t₀ := (coefficients (residue s.R.D)).comp t
    PairedReduction s Q x t₀ ∧ ∀ t', PairedReduction s Q x t' → t' = t₀

omit [NumberField M] in
theorem integral_polarization (r : Centered A₀ b₁) (hy : Y.Standard)
    (hc : RealLift φ c)
    (he : p ≠ 2 → Even (Fintype.card (Rows (D.JAny × Fin n) O))) :
    IntegralPolarization b₁ := by
  obtain ⟨x,ψ,τ,hx,hc',hτ,S⟩ := actual_involution b₁ hc
  obtain ⟨χ,hχ⟩ := prescribed_multiplier r hy he
  have hp : Equation τ s.r s.q (χ.comp Q.emb) := by
    rw [hχ.2.2.1]
    intro g
    rw [hτ]
    exact s.match_at_origin.pairing g
  obtain ⟨t,⟨ht,htx,htd,htχ⟩,_⟩ := extend_over_real S (Q.quadratic_kernel b₁.first.degree)
    (hχ.2.1 ψ x hx) s.match_at_origin.symmetric hp
  haveI := top_group (K := L)
  have hcont : AdicPoints t := by
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    exact adic_extension Q.open_embedding.isOpenMap Q.continuous hχ.1 s.steinberg.reductions ht
  rw [hχ.2.2.1] at ht
  refine ⟨x,ψ,χ,t,hx,hc',hχ,ht,htx,hcont,htd,htχ,?_,polarized_reduction S ht htx⟩
  intro t' ht' htx'
  exact split_ext S (fun g ↦ DFunLike.congr_fun (ht'.trans ht.symm) g) (htx'.trans htx.symm)


end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end
end


-- Extended755.E282
section




/-! # The first field preserves the original truncation and determinant value -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000
open SingleBlock Dwork.Correction IntermediateField

open SinglePlace.BaseChange.Satake.Cuspidal
open SinglePlace.BaseChange.LocalComparison.Common
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 950000

open BUFM.PositiveBG.SameSpectrum


open BUFM.PositiveBG.PolarExtension
variable {φ : F →+* ℂ}
open Completions SinglePlace Requirements

/-- The chosen truncation on the paired model and its full coordinate
determinant survive on the cyclotomic kernel of this very CM field. -/
def InitialOrder (s : AuxiliaryCM Y N) : Prop :=
  let f := coeff (truncate U.D.D Y.lock.n) (matrix O (D.modelAny P) (D.conjugate c) η)
  (∀ g : D.A, epsilon F p (D.j g) = 1 →
    ∃ y : GK N, f (s.j y) = f g ∧ epsilon N p y = 1) ∧
  Avoidance.Preserves (parts (coarse (D.modelAny P) D.HAny))
    (subgroupValues (D.modelAny P) (D.conjugate c) η O D.HAny) Y.lock.n
    (fun y : (epsilon N p).ker ↦
      matrix O (D.modelAny P) (D.conjugate c) η (s.j y.val))

omit [NumberField M] [NumberField L] in
theorem initial_order (b : PotentialCMData s I Q W₀) : InitialOrder s :=
  ⟨b.first.retains,b.first.initial_order⟩


end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end
end


-- Extended755.E283
section



/-! # Simultaneous comparison with the prescribed polarized model on the real Galois group -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000
open SingleBlock Dwork.Correction IntermediateField

open SinglePlace.BaseChange.Satake.Cuspidal
open SinglePlace.BaseChange.LocalComparison.Common
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 950000

open BUFM.PositiveBG.SameSpectrum


open BUFM.PositiveBG.PolarExtension
variable {φ : F →+* ℂ}
open Completions SinglePlace Requirements
def PolarizedCusp (q : ℕ) (X : Classes.{u}) (W : X.WeilTable) (H : SmoothFactors X)
    (J₁ : DefiniteCatalogue.{u}) (Y : D.LaunchAny P J c η O) (A : AlgebraicField M)
    {Δ : Type u} [Group Δ] (f : GK M →* Δ) : Prop :=
  let A₀ := X.packets.initialSpectra
  ∃ (N L : Type u) (_ : Field N) (_ : NumberField N) (_ : Field L) (_ : NumberField L)
    (_ : Algebra F L) (_ : Algebra L N) (_ : Algebra M N)
    (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L)
    (b : PotentialCMData s I Q W₀) (r : Centered A₀ b) (C : s.Control)
    (_ : s.Prescriptions I Q W₀ C) (b₀ : ℕ),
    IntegralPolarization b ∧ ExplicitCenter r ∧ InitialOrder s ∧
    (∀ g : GK M, ∃ x : GK N, f (I.emb x) = f g ∧ epsilon N p x = epsilon M p g) ∧
    (epsilon N p).ker.map (f.comp I.emb) = (epsilon M p).ker.map f ∧
    (∀ b ≥ b₀, CharacterBounds N p b) ∧
    I.subfield.fieldRange.LinearDisjoint A ∧
    I.subfield.fieldRange.LinearDisjoint (Y.prior.avoid ⊔ A : AlgebraicField M) ∧
    (epsilon N p).range = (epsilon M p).range ∧
    I.subfield.fieldRange ⊓ fixedField (epsilon M p).ker = ⊥ ∧
    (letI := matrixOrder (Rows (D.JAny × Fin n) O)
     A₀.polarized.models.related Q b.ring s.σ (seedFactor s.f η s.j) s.r s.q) ∧
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    let D₀ := J₁.group Q (Fintype.card (Rows (D.JAny × Fin n) O))
    let w := twist s.r r.ξ⁻¹
    (∃ (E : Type u) (_ : Field E) (_ : CharZero E) (j : FractionRing s.R.D →+* E),
      Specialization.BlocksOver q (scalarExtension j w)) ∧
    ∃ π : (X.classes N (Fintype.card (Rows (D.JAny × Fin n) O))).Rep,
      X.polar Q π ∧ (X.classes N _).weightZero π ∧ X.ConjugateSelfDual π ∧
      let R := (X.classes N _).parameter π
      R.full p ∧ R.full q ∧ H.atPrime π p ∧ H.atPrime π q ∧
      ∃ (σ : D₀.linear) (c₀ : Coefficient.Comparison s.R.D),
        Classes.LinearComponents W π (J₁.components Q (Rows (D.JAny × Fin n) O)) σ ∧
        SinglePlace.BaseChange.Matches c₀ R.packet w ∧
        (X.packets.cmForms.spectrum A₀).occurs Q b.ring w R.finitePart ∧
        (J₁.components Q (Rows (D.JAny × Fin n) O)).Attached c₀.j
          (fun g ↦ (w g).val) R.finitePart σ ∧
        (∃ t, (ops (W.values π)).Galois c₀ t ∧
          cosetConclusions p t ∧
          ∃ B : GL (Rows (D.JAny × Fin n) O) (Coefficient.Closure s.R.D),
            ∀ g, B * t g * B⁻¹ = scalarExtension (Coefficient.base s.R) w g) ∧
        ∀ (E' : Type u) [Field E'] (i : s.R.D →+* E'), Function.Injective i →
          ∀ V₀ : Subgroup (GK N), V₀.FiniteIndex →
            Simple (((epsilon N p).ker ⊓ V₀).map (byMap i w))


theorem InitialCusp.polarized {q : ℕ} {A B : AlgebraicField M}
    {X : Classes.{u}} {W : X.WeilTable} {H : SmoothFactors X}
    {Δ : Type u} [Group Δ] {f : GK M →* Δ}
    (h : InitialCusp q X W H J₁ Y (A ⊔ B)) (hy : Y.Standard) (hc : RealLift φ c)
    (he : p ≠ 2 → Even (Fintype.card (Rows (D.JAny × Fin n) O)))
    (hB : ∀ (K : Type u) [Field K] [NumberField K] [Algebra M K] (T : FieldView M K),
      T.subfield.fieldRange ⊓ B = ⊥ →
      ∀ g : GK M, ∃ x : GK K, f (T.emb x) = f g ∧ epsilon K p x = epsilon M p g) :
    PolarizedCusp q X W H J₁ Y A f := by
  obtain ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,r,C,a,b₀,h₀,h₁,hd,hd',rest⟩ := h
  have hj := hB N I (hd.of_le_right le_sup_right).inf_eq_bot
  exact ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,r,C,a,b₀,integral_polarization r hy hc he,
    h₀,initial_order b,hj,keep_kernel hj,h₁,
    hd.of_le_right le_sup_left,hd'.of_le_right (sup_le_sup_left le_sup_left _),rest⟩


end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end
end


-- Extended755.E284
section


/-! # The arbitrary joint finite image and the two polarizations -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SameSpectrum
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 550000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM
open SinglePlace.BaseChange Primes.Marking.Ambient.Projection
structure PolarizedCusps (X : Satake.Cuspidal.Classes.{u}) (W : X.WeilTable) (H : SmoothFactors X)
    (D : DefiniteCatalogue.{u}) : Prop where
  odd : ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}) (A : Avoidance.AlgebraicField F),
        FiniteDimensional F A → ∀ (Δ : Type u) [Group Δ] (f : GK F →* Δ),
          IsLocallyConstant f → ∀ bad : Set ℕ, bad.Finite →
          ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ bad) ∧
            PolarizedCusp q X W H D Y A f
  dyadic : ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ (Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1})
        (A : Avoidance.AlgebraicField Z.E),
        FiniteDimensional Z.E A → ∀ (Δ : Type u) [Group Δ] (f : GK Z.E →* Δ),
          IsLocallyConstant f → ∀ bad : Set ℕ, bad.Finite →
          ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ bad) ∧
            PolarizedCusp q X W H D Y A f



theorem retain_polarization {X : Satake.Cuspidal.Classes.{u}} {W : X.WeilTable}
    {H : SmoothFactors X} {D : DefiniteCatalogue.{u}}
    (h : InitialCusps X W H D) : PolarizedCusps X W H D := by
  constructor
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y A hA Δ _ f hq bad hb
    obtain ⟨B,hB,_,hJ⟩ := Avoidance.finite_avoidance p hq
    obtain ⟨q,hq',z⟩ := h.odd p n hp hn F hF hf φ c hc U V P Y (A ⊔ B)
      (IntermediateField.finiteDimensional_sup A B) bad hb
    exact ⟨q,hq',z.polarized (odd_standard hp Y) hc (fun _ ↦ doubled_card _ _) hJ⟩
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y A hA Δ _ f hq bad hb
  obtain ⟨B,hB,_,hJ⟩ := Avoidance.finite_avoidance p hq
  obtain ⟨q,hq',z⟩ := h.dyadic p n hp hn F hF hf φ c hc U V P Z hi hr Y
    (A ⊔ B) (IntermediateField.finiteDimensional_sup A B) bad hb
  exact ⟨q,hq',z.polarized (two_standard hp Y) hc (fun e ↦ (e hp).elim) hJ⟩


end BUFM.PositiveBG.SameSpectrum
end
end


-- Extended755.E285
section



/-! # The full signed extensions on both initial cusps with joint avoidance -/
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

open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open LocalIndices.Roster.CMFactors.FullComponents
open DefiniteCatalogue.Intrinsic.Spherical
open LocalWD LocalWD.ScalarInertia PlaceRing
open LocalFactors.LocalSupport
variable {N : Type u} [Field N] [NumberField N] {d : ℕ}
/-- The signed extensions and joint avoidance for the original
cuspidal classes on the same spectrum. -/
def BothPolarizedCusps (W : Published.CuspidalData.{u}) : Prop :=
  ∃ (E : ArtinInputs.{u}) (D : DefiniteCatalogue.{u}),
    let X := W.packets.spectrum.catalogue
    InitialAt (X.intrinsic E) (X.table E) D ∧
      PolarizedCusps (X.intrinsic E).data (X.table E) (original W E) D

theorem both_initial_cusps_with_full_polarization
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
    BothPolarizedCusps W := by
  obtain ⟨E,D,h,hs⟩ := both_initial_cusps_with_all_comparisons
    W E₁ U iC m₁ B Φ hΦ hP hS hL hr A S T₀ g c' a₀ r e M
  exact ⟨E,D,h,retain_polarization hs⟩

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

open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open LocalIndices.Roster.CMFactors.FullComponents
open DefiniteCatalogue.Intrinsic.Spherical
open LocalWD LocalWD.ScalarInertia PlaceRing
open LocalFactors.LocalSupport
variable {N : Type u} [Field N] [NumberField N] {d : ℕ}
theorem BothPolarizedCusps.forget {W : Published.CuspidalData.{u}} (h : BothPolarizedCusps W) :
    ClassStartsOnOneSpectrum.{u} := by
  obtain ⟨E,D,h₀,_⟩ := h
  exact InitialFor.forget (W:=W.packets.spectrum) ⟨E,D,h₀⟩

end BUFM.PositiveBG.SameSpectrum
end
end


-- Extended755.E286
section


/-! # Recovering the initial classes from the two polarized constructions -/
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

theorem class_starts_from_the_shared_polarized_initial_data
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
  (SameSpectrum.both_initial_cusps_with_full_polarization
    W E₁ U iC m₁ B Φ hΦ hP hS hL hr A S T₀ g c' a₀ r e M).forget

end BUFM.PositiveBG

end
end


-- Extended755.E312
section










/-! # Both polarized cusps from comparisons with separate local maps -/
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

theorem class_starts_from_the_separate_local_comparisons
    (W : Published.CuspidalData.{u})
    (E₁ : Published.PerPlaceArithmetic.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithSeparateSymbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenWithLocalWitness
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  let N : W.symbols.FiniteNorm := hL.fixed.1
  let B' : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K := fun K _ _ ↦ (B K).fixed N
  let hr' : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family :=
    And.intro ((LocalWD.Polar.FinitePairs.SeparateAttachment.iff N).mp hr.1)
      (hr.2.fixed N)
  let r' : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family :=
    (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness.iff N).mp r
  (SameSpectrum.both_initial_cusps_with_full_polarization
    W (E₁.fixed N) U iC m₁ B' Φ hΦ (hP.fixed N) hS hL.fixed hr' A S T₀ g c' a₀ r'
    (fun h ↦ (RealCohomology.IntegralPencil.EvenWithLocalWitness.iff N).mp (e h)) M).forget

end BUFM.PositiveBG

end
end


-- Extended755.E334
section



/-! # Both initial cusps from the cyclic orbit at the separate places -/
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

theorem class_starts_from_cyclic_descent_by_places
    (W : Published.CuspidalData.{u})
    (E₁ : Published.PerPlaceArithmetic.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithSeparateSymbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitByPlaces W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenWithLocalWitness
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_separate_local_comparisons W E₁ U iC m₁ B Φ hΦ hP hS hL hr A S T₀ g
    ((Published.orbit_of_local_comparisons E₁ B hL U m₁).mp c') a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E350
section




/-! # Both initial cusps with rational covariance on the Fermat fibres -/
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

theorem class_starts_from_the_rational_fermat_fibres
    (W : Published.CuspidalData.{u})
    (E₁ : Published.PerPlaceArithmetic.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithSeparateSymbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddRationalFibre Φ)
    (c' : Published.OrbitByPlaces W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_cyclic_descent_by_places W E₁ U iC m₁ B Φ hΦ hP hS hL hr A S T₀
    ⟨g.1,CharacterPair.OddRationalFibre.iff.mp g.2⟩ c' a₀ r
    (fun h ↦ RealCohomology.IntegralPencil.EvenRationalFibre.iff.mp (e h)) M

end BUFM.PositiveBG

end
end
