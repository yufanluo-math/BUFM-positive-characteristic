import CoreBatch10864
import CoreBatch10853
import CoreBatch10859
import Packed743.B0073
import Packed743.B0016


-- OneInitialClass
section



/-! # One polarized cusp for every quantitative base-change problem

The variables k,t,d,h,m in the tower occur after the choice of the
initial class, its integral model and its coefficient-field comparison.
The auxiliary field to avoid and the finite quotient are both arbitrary.
-/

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
open Completions SinglePlace Requirements CyclicTower
def CuspWithTowers (q : ℕ) (X : Classes.{u}) (W : X.WeilTable) (H : SmoothFactors X)
    (J₁ : DefiniteCatalogue.{u}) (Y : D.LaunchAny P J c η O) (A : AlgebraicField M)
    {Δ : Type u} [Group Δ] (f : GK M →* Δ) : Prop :=
  let A₀ := X.packets.initialSpectra
  ∃ (N L : Type u) (_ : Field N) (_ : NumberField N) (_ : Field L) (_ : NumberField L)
    (_ : Algebra F L) (_ : Algebra L N) (_ : Algebra M N)
    (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L)
    (b : PotentialCMData s I Q W₀) (r : Centered A₀ b) (C : s.Control)
    (a : s.Prescriptions I Q W₀ C) (b₀ : ℕ),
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
        (∀ (E' : Type u) [Field E'] (i : s.R.D →+* E'), Function.Injective i →
          ∀ V₀ : Subgroup (GK N), V₀.FiniteIndex →
            Simple (((epsilon N p).ker ⊓ V₀).map (byMap i w))) ∧
        a.TowerAt r W J₁ R.packet c₀ b₀

omit [NumberField M] in
theorem PolarizedCusp.towers [Subsingleton O] {q : ℕ} {A : AlgebraicField M}
    {X : Classes.{u}} {W : X.WeilTable} {H : SmoothFactors X}
    {Δ : Type u} [Group Δ] {f : GK M →* Δ}
    (h : PolarizedCusp q X W H J₁ Y A f)
    (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2) (hI : FullInertia F p)
    (hy : Y.Standard) (hc : RealLift φ c) (E : Arithmetic.{u}) (Z₀ : SolubleLaws.{u})
    (hL : X.packets.cmForms.fullLanglands J₁)
    (hX : Theorems X.space) (hW : X.Comparisons W) (hD : X.LinearSide W J₁)
    (hb : X.packets.cmForms.strongChange) : CuspWithTowers q X W H J₁ Y A f := by
  obtain ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,r,C,a,b₀,hpol,hξ,hord,hf,hker,hbound,hd,hd',
    he,he',hrel,hq,π,hπ,hw,hdual,hp,hq',hsp,hsq,σ,c₀,hσ,hM,hocc,hatt,hcos,hsi⟩ := h
  refine ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,r,C,a,b₀,hpol,hξ,hord,hf,hker,hbound,hd,hd',
    he,he',hrel,hq,π,hπ,hw,hdual,hp,hq',hsp,hsq,σ,c₀,hσ,hM,hocc,hatt,hcos,hsi,?_⟩
  have hcm : CM Q := ⟨b.real,b.first.nonreal,b.first.degree⟩
  exact a.tower_at hn ho hI hy r E Z₀ hc hL hX hW hD hb
    ⟨(X.classes N _).parameter π,⟨hcm,π,hπ,hw,rfl⟩,⟨π,rfl,hdual⟩,hp,rfl⟩ hM b₀

end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SameSpectrum
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 550000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM
open SinglePlace.BaseChange Primes.Marking.Ambient.Projection
structure InitialTowers (X : Satake.Cuspidal.Classes.{u}) (W : X.WeilTable) (H : SmoothFactors X)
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
            CuspWithTowers q X W H D Y A f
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
            CuspWithTowers q X W H D Y A f

open SinglePlace.BaseChange.Satake.Cuspidal Completions

theorem PolarizedCusps.towers {X : Classes.{u}} {W : X.WeilTable}
    {H : SmoothFactors X} {D : DefiniteCatalogue.{u}}
    (h : PolarizedCusps X W H D) (E : Arithmetic.{u}) (Z₀ : SolubleLaws.{u})
    (hL : X.packets.cmForms.fullLanglands D)
    (hX : Theorems X.space) (hW : X.Comparisons W) (hD : X.LinearSide W D)
    (hb : X.packets.cmForms.strongChange) :
    InitialTowers X W H D := by
  constructor
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y A hA Δ _ f hq bad hbad
    obtain ⟨q,hq',z⟩ := h.odd p n hp hn F hF hf φ c hc U V P Y A hA Δ f hq bad hbad
    have ho : Nonempty PEmpty.{u+1} ↔ p = 2 :=
      ⟨fun ⟨x⟩ ↦ (nomatch x),fun h ↦ (hp h).elim⟩
    exact ⟨q,hq',z.towers hn ho hf (odd_standard hp Y) hc E Z₀ hL hX hW hD hb⟩
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y A hA Δ _ f hq bad hbad
  obtain ⟨q,hq',z⟩ := h.dyadic p n hp hn F hF hf φ c hc U V P Z hi hr Y A hA Δ f hq bad hbad
  exact ⟨q,hq',z.towers hn ⟨fun _ ↦ hp, fun _ ↦ inferInstance⟩ hf
    (two_standard hp Y) hc E Z₀ hL hX hW hD hb⟩

end BUFM.PositiveBG.SameSpectrum


end
end


-- ClassBaseChange
section





/-! # The same cyclic base change on the actual cuspidal spectrum

This construction uses only the original input to cyclic descent on the
given classes. No second choice of a prime-degree change is assumed.
-/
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

set_option maxHeartbeats 71000000
set_option synthInstance.maxHeartbeats 2500000

theorem change_of_the_given_classes (W : Published.CuspidalData.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (hL : W.withClassTransfer)
    (E : ArtinInputs.{u}) (D : DefiniteCatalogue.{u})
    (h : InitialAt (W.packets.spectrum.catalogue.intrinsic E) (W.packets.spectrum.catalogue.table E) D) :
    (W.packets.spectrum.catalogue.intrinsic E).data.packets.cmForms.strongChange := by
  obtain ⟨⟨A,_,_⟩,hx,hw,hd,_⟩ := h
  have he := Published.CuspOrbit.equivariance_of_tensor_and_transfer hL U m₁
  have hl := (hL.inert m₁).fixed
  obtain ⟨b,_⟩ := hL.2.2
  have hu := ((U.laws_of_fixed_parabolics hl).parameters W (W.inductionFromParameters b)).labels
  have hm := (Published.from_components m₁
    (W.spectrum (W.restore (W.intrinsic_of_equivariant he)))).1.euler.traces
  have hc := (Published.cyclic_iff (Published.by_center hu)).mp
    (W.fieldChange he (W.change_at_primes iC)).labels
  have bc := ((hc.parameters hm hu B).norm.rule B).prime
  have hf := LocalWD.Infinity.Global.finite (LocalWD.Infinity.Global.forget B)
  have hop := bc.baseChange hf E.split
  have hs := hm.spherical
  have hfi := PlaceRing.DirectArtin.LocalSymbols.assembled hf E.split
  let G := PlaceRing.DirectArtin.Global W.symbols.family hfi
  let hi : Induction.CMNorm.QuadraticReciprocity.{u} := Induction.GlobalArtin.Quadratic.reciprocity G E.split
  have hn := (hop.transfer hi hs).baseChange.normalized E hs
  have htw := ((hu.characters.ideles.operations hm).promote hi).standard.operations E G hs
  have hr := Induction.GlobalArtin.RationalModulus.all_rays G E.split
  let X := (W.packets.spectrum.catalogue.intrinsic E).data
  have h₀ := X.operations hx hn (htw.twisting E) hr
  have h₁ := h₀.strong (X.ambient_families A hx hw hd).usual A E.split
  intro K L N F _ _ _ _ _ _ _ _ _ _ _ _ p _ n Q V Z P hQ hV hn hP hd
  exact X.packets.cyclic h₁ (BaseChange.Satake.Cuspidal.duality hx (X.identify hx)) Q V Z hQ hV hn hP hd

/-- One arithmetic input and one cuspidal spectrum for the initial
choice and all its soluble towers. -/
def TowersFor (W : Published.CuspidalData.{u}) : Prop :=
  ∃ (E : ArtinInputs.{u}) (D : DefiniteCatalogue.{u}),
    let X := W.packets.spectrum.catalogue
    InitialAt (X.intrinsic E) (X.table E) D ∧
      InitialTowers (X.intrinsic E).data (X.table E) (original W E) D

theorem both_cusps_and_their_base_changes
    (W : Published.CuspidalData.{u})
    (E₁ : Published.FiniteRingsAt W.symbols)
    (T : Completions.SolubleCompletions.{u})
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
    TowersFor W := by
  obtain ⟨E,D,h,hs⟩ := both_initial_cusps_with_full_polarization
    W E₁ U iC m₁ B Φ hΦ hP hS hL hr A S T₀ g c' a₀ r e M
  let hch : (W.packets.spectrum.catalogue.intrinsic E).data.packets.cmForms.strongChange :=
    change_of_the_given_classes W U iC m₁ B hL E D h
  have ht := (T.prescribed.includeCyclic E).subgroups
  have hh := h.1
  obtain ⟨A₀,_,hp,_⟩ := hh
  exact ⟨E,D,h,hs.towers A₀ ht hp h.2.1 h.2.2.1 h.2.2.2.1 hch⟩

end BUFM.PositiveBG.SameSpectrum


end
end
