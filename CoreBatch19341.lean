import Thm13Twice


-- CMAlone
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {P : Tags B} {S : Satake.Catalogue.{u}}

/-- Retain the CM forms without imposing any condition at a totally real base. -/
def cmPart (S : Satake.Catalogue.{u}) : Satake.Catalogue.{u} where
  real _ := False
  polarized := S.polarized
  csd := S.csd

abbrev OnlyCM (S : Satake.Catalogue.{u}) (D : DefiniteCatalogue.{u}) := AmbientFamilies (cmPart S) D

theorem cm_next (E : Arith.{u}) (hr : Families (cmPart S) D) (h : B.Twist)
    (hi : B.Identification S) (hp : Persists B (@P)) :
    WeakContinuation (branch B (@P) S) := by
  rintro L N _ _ _ _ _ n Q R hc ⟨hR,ι,fi,li,π,a,rfl,g,hz,he⟩
  apply (persist_generated (P:=@P) hp hc g).map
  rintro F K _ _ _ _ _ _ T Z _ ⟨τ,ht,ht'⟩
  have h0 : weightZero (a ∘ Relative.lower (K:=K) N) := fun σ ↦ hz _
  obtain ⟨U,hU,hu,_⟩ := hi.cm (fresh_le h ht) h0
  refine ⟨U,⟨hU,ι,fi,li,τ,_,rfl,ht,h0,hu.values⟩,?_⟩
  refine TraceOne.transfer E Z (FromGood.at_cm hr hR) (FromGood.at_cm hr hU) ?_
  obtain ⟨D,hD,hd⟩ := he
  obtain ⟨A,hA,ha⟩ := AtGood.pair ht' hu.values
  refine ⟨_,(above_finite (L:=K) hD).union hA,?_⟩
  intro z hv hn
  obtain ⟨htz,hvz⟩ := ha z (fun e ↦ hv (.inr e))
  let w := Cuspidal.LocalWD.reference (Reduction.below N z.v)
  exact hvz.trans ((congrArg B.complex (htz hn)).trans
    (hd w (fun e ↦ hv (.inl e))).symm)



open Cuspidal
theorem cm_weak (P : Tags Y.forms) (E : Arith.{u}) (hr : OnlyCM Y.packets D)
    (h : Y.Twisting) (ha : RayAvatar.ClassFieldTheorem.{u}) (hp : Persists Y.forms (@P)) :
    Weak (branch Y.forms (@P) Y.packets) where
  later := cm_next E hr.usual h.forms (Y.forms_identification h.toWeights) hp
  emptyReal _ e := e
  twist := by
    rintro N L _ _ _ _ _ n Q R χ ⟨hR,ι,fi,li,π,a,rfl,g,hz,he⟩ hc
    obtain ⟨S,hS,hs⟩ := h.finite ha hR hc
    have hN : Nonreal N := hR.1.imaginary
    obtain ⟨q,hq,ψ,hψ,hval⟩ := Classes.class_character ha hN hc Y
    have he' : translate a 0 = a := by ext; simp [translate]
    refine ⟨S,⟨hS,ι,fi,li,π.twisted (IdealValues ψ),translate a 0,rfl,
      g.twist hq hψ,he'.symm ▸ hz,?_⟩,hs⟩
    obtain ⟨D,hD,hd⟩ := AtGood.pair hs (AtGood.pair he hval)
    refine ⟨D,hD,fun z hv ↦ ?_⟩
    obtain ⟨hb,hp',hx⟩ := hd z hv
    haveI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,R.positive⟩⟩
    have ht : (S.good z.v).val.trace =
        ((χ z.φ⁻¹).val • (R.good z.v).val).trace := by
      rw [Matrix.trace_eq_neg_charpoly_coeff,Matrix.trace_eq_neg_charpoly_coeff,hb]
    let y : Y.C := π.value z.v
    change _ = Y.complex y at hp'
    change (S.good z.v).val.trace = Y.complex (IdealValues ψ z.v * y)
    rw [ht,Matrix.trace_smul,smul_eq_mul,hp',map_mul,hx]



theorem cm_only (E : BUFM.FrameAll.BUFM.PositiveBG.SerreInputs.{u})
    (L : AtCoefficient.DemushkinTheorem.{u}) (T : SolubleLaws.{u}) (Y : Classes.{u})
    (m₁ : Theorems Y.space) (hB : Y.Twisting) (D : DefiniteCatalogue.{u})
    (R₁ : PlaceRing.ReciprocitySystem.{u})
    (B₁ : BUFM.FrameFull.BUFM.PositiveBG.PlaceRing.Definite.BorelTheorem (arithmetic_of_inputs E))
    (R₂ : PlaceRing.LocalWeil.Reciprocity R₁) (hZ : PlaceRing.BZ.{u})
    (hL : BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.idelicFactors
      D R₁ R₂ B₁) (hd : D.classical) (hr : OnlyCM Y.packets D) (Φ : Crystalline.Rings.{u})
    (w : Potential.Attachment Y.forms) (A : Reusable Φ Y.forms)
    (S : SignedAux.Split.{u}) (T₀ : Dwork.Pencils.Dyad.Direct.{u})
    (hT : Hodge.TateVanishing.{u}) (hc : RayAvatar.ClassFieldTheorem.{u})
    (g : CharacterPair.IntegralFamilies Φ) (Z : Induction.CyclicTransfer.Catalogue Y.forms)
    (I : Induction.ReciprocityLaws.{u}) (M : Specialization.Approximation.{u})
    (localFamilies : PotentialCM.RingStage Φ) : Torsion.{u,u} := by
  obtain ⟨P,hP,hpa⟩ := A (arithmetic_of_inputs E) hT w
  have hj := Y.forms_identification hB.toWeights
  exact BUFM.Relay.BUFM.Theorem13.via_potential.part62 E L T _
    (cm_weak (@P) (arithmetic_of_inputs E) hr hB hc hP) Y.space m₁
    (branch_identify Y.forms (@P) (Y.identify m₁)) D R₁ B₁ R₂ hZ hL hd
    (branch_ambient (S:=cmPart Y.packets) Y.forms (@P) hr) Φ _ (fresh_attachment hB.forms w) hpa S T₀ hT
    (fresh_twist Y.forms (@P)) (branch_forms (@P) hB.forms hj) hc.reciprocity
    g (reuse (@P) Z) I M localFamilies



end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {B : Form.Catalogue.{u}} {Y : Cuspidal.Classes.{u}}
    {D : DefiniteCatalogue.{u}} [LinearOrder ι]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 550000

open AuxiliaryPrime AtCoefficient Crystalline SingleBlock SinglePlace.Potential OrderedFlag
open Dwork.Binary LargeResidual Coefficient
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {j : FractionRing V.D →+* E} {r : GK N →* GL ι V.D}
   {d₀ : ℤ} {Φ : Crystalline.Rings.{u}}

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

open IntermediateField InfiniteGalois
open scoped Pointwise
variable {F M : Type u} [Field F] [NumberField F] [Field M] [NumberField M]
    {C : AlgebraicField L}

theorem OnlyCM.of_cm {S : Satake.Catalogue.{u}} {D : DefiniteCatalogue.{u}}
    (cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
      [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
      (R : Data N (Fintype.card ι)), S.polarized Q R →
      ∃ W : Weil R, AmbientSystems (ι:=ι) W (S.csd Q R) ∧ (S.csd Q R →
        let d := D.group Q (Fintype.card ι)
        ∃ π, d.RACSDC π ∧ d.weightAt π = d.unit ∧ (ops W).LocalLanglands (D.components Q ι) π)) :
    OnlyCM S D where
  real _ _ h := False.elim h
  cm := cm

end AfterPotential
end BUFM.PositiveBG
end



end


-- CMEssential
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}

open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil

open Rational.Logarithm.Change.AttachedParameter

open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

open Infinity.Global.NormClasses AtCoefficient
variable {P₀ : LocalSymbols.{u}}

open Potential

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 340000


-- Only the CM clause remains in the implication.
def CMAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) : Prop :=
  ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ hm : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D), NormalizedWD Y c π t) ∧
      SeenFrobenius Y c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled
        (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
      (∀ v : Place N, ∀ e₀ : Primes.below v = p,
        SeenFrobenius Y c π (AtCoefficientPlace Φ Y.symbols.family.weilSystem
          Y.packets.spectrum π c v e₀)) ∧
      (1 < Fintype.card ι →
        (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
        SeenFrobenius Y c π (fun t ↦ PolarAt Q t (cmFactor V Q hm.degree (Fintype.card ι))))

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end


end
