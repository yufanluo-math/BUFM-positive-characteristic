import CoreBatch19336
import CofinalRelay


-- CofinalOrigin
section



/-! The cofinal argument need only be applied to potential automorphy outputs. -/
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

/-- Only compare the unramified first coefficients at primes of degree one. -/
def ExtendsValues {Ω : Type u} [Field Ω] [Algebra N K]
    (π : ParameterData N ι Ω) (τ : ParameterData K ι Ω) : Prop :=
  AtGood fun z : Frobenius K ↦ (Primes.norm z.v).Prime →
    τ.value z.v = π.value (Reduction.below N z.v)

theorem ExtendsValues.twist {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra N K]
    {π : ParameterData N ι Ω} {τ : ParameterData K ι Ω}
    (h : ExtendsValues π τ) (ψ : Ideals N →* Ωˣ) :
    ExtendsValues (π.twisted (IdealValues ψ))
      (τ.twisted (IdealValues (ψ.comp (Relative.norm N)))) := by
  obtain ⟨D,hD,he⟩ := h
  refine ⟨D,hD,fun z hz hn ↦ ?_⟩
  exact congrArg₂ (· * ·) (Relative.value z.v hn ψ) (he z hz hn)

abbrev Tags (B : Form.Catalogue.{u}) :=
  ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    [Fintype ι] [LinearOrder ι], FieldView L N → ParameterData N ι B.C →
      ((N →ₐ[ℚ] B.C) → ι → ℤ) → Prop

def Persists (B : Form.Catalogue.{u}) (P : Tags B) : Prop :=
  ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    [Fintype ι] [LinearOrder ι] (Q : FieldView L N) (π : ParameterData N ι B.C)
    (a : (N →ₐ[ℚ] B.C) → ι → ℤ),
    CM Q → B.cm Q π a → P Q π a →
    Next Q (fun {_ _} _ _ _ _ _ _ T _ ↦ ∃ τ, B.cm T τ (a ∘ Relative.lower N) ∧
      P T τ (a ∘ Relative.lower N) ∧ ExtendsValues π τ)

inductive Generated {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    [Fintype ι] [LinearOrder ι] (B : Form.Catalogue.{u}) (P : Tags B) (Q : FieldView L N) :
    ParameterData N ι B.C → ((N →ₐ[ℚ] B.C) → ι → ℤ) → Prop
  | start {π a} (h₀ : B.cm Q π a) (h : P Q π a) : Generated B (@P) Q π a
  | twist {π a b q ψ} (g : Generated B (@P) Q π a) (hq : q ≠ 0) (ht : InfinityType q b ψ) :
      Generated B (@P) Q (π.twisted (IdealValues ψ)) (translate a b)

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

variable {P : Tags B}

def fresh (B : Form.Catalogue.{u}) (P : Tags B) : Form.Catalogue.{u} :=
  { B with cm := Generated B (@P), real := fun _ ↦ False }

theorem fresh_le (h : B.Twist) {π : ParameterData N ι B.C}
    {a : (N →ₐ[ℚ] B.C) → ι → ℤ} (f : Generated B (@P) Q π a) :
    B.cm Q π a := by
  induction f with
  | start h₀ _ => exact h₀
  | twist _ hq ht ih => exact h ih hq ht

theorem fresh_twist (B : Form.Catalogue.{u}) (P : Tags B) : (fresh B (@P)).Twist := by
  intro L N ι _ _ _ _ _ _ _ Q π a b q ψ g hq hψ
  exact Generated.twist g hq hψ

theorem fresh_attachment (h : B.Twist) (a : Potential.Attachment B) :
    Potential.Attachment (fresh B (@P)) := by
  intro p hp K H ι _ _ _ _ _ _ _ V _ Q κ e c π b hr hi hd g
  exact a κ e c hr hi hd (fresh_le (P:=@P) h g)

theorem persist_generated (hs : Persists B (@P)) (hQ : CM Q)
    {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    (f : Generated B (@P) Q π a) :
    Next Q (fun {_ _} _ _ _ _ _ _ T _ ↦ ∃ τ, Generated B (@P) T τ (a ∘ Relative.lower N) ∧
      ExtendsValues π τ) := by
  induction f with
  | start h₀ h =>
    apply (hs Q _ _ hQ h₀ h).map
    rintro F K _ _ _ _ _ _ T Z _ ⟨τ,hτ,h',he⟩
    exact ⟨τ,.start hτ h',he⟩
  | @twist π a b q ψ _ hq ht ih =>
    apply ih.map
    rintro F K _ _ _ _ _ _ T Z _ ⟨τ,hτ,he⟩
    exact ⟨τ.twisted (IdealValues (ψ.comp (Relative.norm N))),
      hτ.twist hq (Relative.pullback K hq ht),he.twist ψ⟩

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

variable {P : Tags B} {S : Satake.Catalogue.{u}}

/-- Retain the trace description of the forms obtained by the first
application of potential automorphy, and allow algebraic twists. -/
def Origin (B : Form.Catalogue.{u}) (P : Tags B) (Q : FieldView L N) (R : Data N n) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (_ : LinearOrder ι) (π : ParameterData N ι B.C)
    (a : (N →ₐ[ℚ] B.C) → ι → ℤ), Fintype.card ι = n ∧ Generated B (@P) Q π a ∧
      weightZero a ∧ AtGood fun z : Frobenius N ↦ (R.good z.v).val.trace = B.complex (π.value z.v)

def branch (B : Form.Catalogue.{u}) (P : Tags B) (S : Satake.Catalogue.{u}) : Satake.Catalogue.{u} where
  real _ := False
  polarized Q R := S.polarized Q R ∧ Origin B (@P) Q R
  csd := S.csd

theorem branch_ambient (B : Form.Catalogue.{u}) (P : Tags B) (h : AmbientFamilies S D) :
    AmbientFamilies (branch B (@P) S) D where
  real _ _ a := False.elim a
  cm Q R a := h.cm Q R a.1

theorem branch_identify (B : Form.Catalogue.{u}) (P : Tags B) {X : Cuspidal.Spaces.{u}}
    (h : Cuspidal.Identification X S) : Cuspidal.Identification X (branch B (@P) S) where
  real _ _ a := False.elim a
  polarized Q R hc a := h.polarized Q R hc a.1
  conjugate Q R s hc hi a := h.conjugate Q R s hc hi a.1

theorem branch_forms (P : Tags B) (h : B.Twist) (ht : B.Identification S) :
    (fresh B (@P)).Identification (branch B (@P) S) where
  cm := by
    intro L N ι _ _ _ _ _ _ _ Q π a g ha
    obtain ⟨R,hR,he,hc⟩ := ht.cm (fresh_le (P:=@P) h g) ha
    exact ⟨R,⟨hR,ι,_,_,π,a,rfl,g,ha,he.values⟩,he,hc⟩
  real _ a := False.elim a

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

variable {P : Tags B} {S : Satake.Catalogue.{u}}

theorem branch_next (E : Arith.{u}) (hr : Families S D) (h : B.Twist)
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

open Cuspidal
theorem branch_weak (P : Tags Y.forms) (E : Arith.{u}) (hr : AmbientFamilies Y.packets D)
    (h : Y.Twisting) (ha : RayAvatar.ClassFieldTheorem.{u}) (hp : Persists Y.forms (@P)) :
    Weak (branch Y.forms (@P) Y.packets) where
  later := branch_next E hr.usual h.forms (Y.forms_identification h.toWeights) hp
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

open Cuspidal

/-- It suffices that the initial automorphic forms come with a family of
trace identities after further extensions. No base change assertion
for arbitrary cuspidal representations enters this assertion. -/
def PersistentPotential (Φ : Crystalline.Rings.{u}) (B : Form.Catalogue.{u}) : Prop :=
  ∃ P : Tags B, Persists B (@P) ∧ Potential.GaloisTraceTheorem Φ (fresh B (@P))

theorem arithmetic_of_inputs (E : BUFM.FrameAll.BUFM.PositiveBG.SerreInputs.{u}) : Arith.{u} :=
  E.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive
    (@BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity)
    BUFM.Incidence.Completion.at_maximal

def reuse (P : Tags B) (Z : Induction.CyclicTransfer.Catalogue B) :
    Induction.CyclicTransfer.Catalogue (fresh B (@P)) where
  cusp i H t v := Z.cusp i H t ⟨v.atPrime,v.original⟩
  level := Z.level

theorem from_persistent (E : BUFM.FrameAll.BUFM.PositiveBG.SerreInputs.{u})
    (L : AtCoefficient.DemushkinTheorem.{u}) (T : SolubleLaws.{u}) (Y : Classes.{u})
    (m₁ : Theorems Y.space) (hB : Y.Twisting) (D : DefiniteCatalogue.{u})
    (R₁ : PlaceRing.ReciprocitySystem.{u})
    (B₁ : BUFM.FrameFull.BUFM.PositiveBG.PlaceRing.Definite.BorelTheorem (arithmetic_of_inputs E))
    (R₂ : PlaceRing.LocalWeil.Reciprocity R₁) (hZ : PlaceRing.BZ.{u})
    (hL : BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.idelicFactors
      D R₁ R₂ B₁) (hd : D.classical) (hr : AmbientFamilies Y.packets D) (Φ : Crystalline.Rings.{u})
    (w : Potential.Attachment Y.forms) (A : PersistentPotential Φ Y.forms)
    (S : SignedAux.Split.{u}) (T₀ : Dwork.Pencils.Dyad.Direct.{u})
    (hT : Hodge.TateVanishing.{u}) (hc : RayAvatar.ClassFieldTheorem.{u})
    (g : CharacterPair.IntegralFamilies Φ) (Z : Induction.CyclicTransfer.Catalogue Y.forms)
    (I : Induction.ReciprocityLaws.{u}) (M : Specialization.Approximation.{u})
    (localFamilies : PotentialCM.RingStage Φ) : Torsion.{u,u} := by
  obtain ⟨P,hP,hpa⟩ := A
  have hj := Y.forms_identification hB.toWeights
  exact BUFM.Relay.BUFM.Theorem13.via_potential.part62 E L T _
    (branch_weak (@P) (arithmetic_of_inputs E) hr hB hc hP) Y.space m₁
    (branch_identify Y.forms (@P) (Y.identify m₁)) D R₁ B₁ R₂ hZ hL hd
    (branch_ambient Y.forms (@P) hr) Φ _ (fresh_attachment hB.forms w) hpa S T₀ hT
    (fresh_twist Y.forms (@P)) (branch_forms (@P) hB.forms hj) hc.reciprocity
    g (reuse (@P) Z) I M localFamilies

end AfterPotential
end BUFM.PositiveBG
end



end


-- CofinalInput
section


/-! Propagating the arithmetic and polarization hypotheses of a potential automorphy input. -/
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

omit [NumberField L] [NumberField A] in
theorem transport_real (j : AlgebraicClosure L ≃+* AlgebraicClosure A)
    (h : RealBase L) {x : GK A} {φ : A →+* ℂ} (hx : RealLift φ x) :
    ∃ (y : GK L) (χ : L →+* ℂ), RealLift χ y ∧
      ∀ s, j (actOn y s) = actOn x (j s) := by
  obtain ⟨f,_,hf⟩ := hx.lift
  let χ := (f.comp j.toRingHom).comp (algebraMap L (AlgebraicClosure L))
  let e := j.trans ((actOn x).toRingEquiv.trans j.symm)
  have he (s) : j (e s) = actOn x (j s) := j.apply_symm_apply _
  let y : GK L := AlgEquiv.ofRingEquiv (f:=e) (by
    intro a
    apply j.injective
    apply f.injective
    rw [he]
    exact (hf _).trans (h χ a))
  refine ⟨y,χ,⟨f.comp j.toRingHom,fun _ ↦ rfl,fun s ↦ ?_⟩,he⟩
  change f (j (e s)) = star (f (j s))
  rw [he]
  exact hf _

variable [Algebra N K] [Algebra A K]
def between (Q : FieldView L N) (Z : FieldView N K) (T : FieldView A K) :
    AlgebraicClosure L ≃+* AlgebraicClosure A :=
  Q.e.toRingEquiv.trans (Z.e.toRingEquiv.trans T.e.symm.toRingEquiv)

omit [NumberField L] [NumberField N] [NumberField A] [NumberField K] in
theorem between_comp (Q : FieldView L N) (Z : FieldView N K) (T : FieldView A K)
    (g : GK K) (s : AlgebraicClosure L) :
    between Q Z T (actOn (Q.emb (Z.emb g)) s) = actOn (T.emb g) (between Q Z T s) := by
  apply T.e.injective
  change T.e (T.e.symm (Z.e (Q.e _))) = T.e (actOn (T.emb g) (T.e.symm (Z.e (Q.e s))))
  rw [AlgEquiv.apply_symm_apply,Q.compat,Z.compat,T.compat,AlgEquiv.apply_symm_apply]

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

variable [Algebra N K] [Algebra A K]

theorem odd_later (e : AlgebraicClosure L ≃+* AlgebraicClosure A)
    (hl : RealBase L) (h : OddTate L κ d₀) : OddTate A κ d₀ := by
  intro φ x hx
  obtain ⟨y,χ,hy,_⟩ := transport_real e hl hx
  have he : epsilon A p x = epsilon L p y :=
    Units.ext ((hx.cyclo p).trans (hy.cyclo p).symm)
  have eq := h χ y hy
  change ((Units.map κ.toMonoidHom) (epsilon L p y)⁻¹) ^ d₀ = -1 at eq
  change ((Units.map κ.toMonoidHom) (epsilon A p x)⁻¹) ^ d₀ = -1
  rwa [he]

theorem pair_later (Z : FieldView N K) (T : FieldView A K)
    (hl : RealBase L) (hd : finrank A K = 2) (h : TatePairing Q κ r d₀) :
    TatePairing T κ (r.comp Z.emb) d₀ := by
  intro φ x hx
  obtain ⟨y,χ,hy,he⟩ := transport_real (between Q Z T) hl hx
  obtain ⟨σ,J,hσ,hs,ht⟩ := h χ y hy
  obtain ⟨τ,hτ⟩ := T.induced_action hd x
  refine ⟨τ,J,hτ,hs,fun g ↦ ?_⟩
  have hg : Z.emb (τ g) = σ (Z.emb g) := by
    apply Q.injective
    apply mul_right_cancel (b:=y)
    rw [hσ]
    apply AlgEquiv.ext
    intro t
    apply (between Q Z T).injective
    change between Q Z T (actOn (Q.emb (Z.emb (τ g))) (actOn y t)) =
      between Q Z T (actOn y (actOn (Q.emb (Z.emb g)) t))
    rw [between_comp,he,he,between_comp]
    exact congrArg (fun k : GK A ↦ actOn k (between Q Z T t)) (hτ g)
  have heq : cyclicPower K κ d₀ g = cyclicPower N κ d₀ (Z.emb g) := by
    change ((Units.map κ.toMonoidHom) (epsilon K p g)⁻¹) ^ d₀ =
      ((Units.map κ.toMonoidHom) (epsilon N p (Z.emb g))⁻¹) ^ d₀
    rw [Z.cyclotomic]
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hg,heq]
  exact ht _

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

open CutAt
/-- The entire antecedent of the one-system potential automorphy
theorem, recorded before choosing the field of automorphy. -/
structure Input (Φ : Crystalline.Rings.{u}) (Q : FieldView L N)
    (κ : ℤ_[p] →+* V.D) (j : FractionRing V.D →+* E)
    (r : GK N →* GL ι V.D) (d : ℤ) : Prop where
  cm : CM Q
  pos : 0 < Fintype.card ι
  odd : 2 < p
  rank : 2*(Fintype.card ι + 1) ≤ p
  root : ∀ ζ : N, ¬ IsPrimitiveRoot ζ p
  lc : ∀ m, IsLocallyConstant (modLevel r m)
  finite : FiniteRamification r
  alg : AlgebraicAt (j.comp ((inc V).comp κ))
  sign : OddTate L κ d
  dual : TatePairing Q κ r d
  simple : Simple (geometric (LargeResidual.restricted r)).range
  periods : AllPlaces Φ κ (fun g ↦ (r g).val)
  regular : Regular (j.comp ((inc V).comp κ)) (scalarExtension j r)
  lines : LocalLines j r

abbrev residual (r : GK N →* GL ι V.D) := geometric (LargeResidual.reduction r)

theorem Input.avoidance (h : Input Φ Q κ j r d₀) :
    ∃ D : AlgebraicField N, FiniteDimensional N D ∧ IsGalois N D ∧
      ∀ (K : Type u) [Field K] [NumberField K] [Algebra N K] (Z : FieldView N K),
      Z.subfield.fieldRange ⊓ D = ⊥ → SameValues p (residual r) Z :=
  finite_avoidance p (Potential.residue_lc h.lc)

variable [Algebra N K] {Z : FieldView N K}

theorem later_root (h : SameValues p (residual r) Z)
    (hr : ∀ ζ : N, ¬ IsPrimitiveRoot ζ p) (ζ : K) : ¬ IsPrimitiveRoot ζ p := by
  intro hζ
  have hm : (FieldView.choose N N).emb.range ≤ (epsBar N p).ker := by
    intro g _
    obtain ⟨x,_,he⟩ := h g
    apply MonoidHom.mem_ker.mpr
    have he' : epsBar K p x = 1 := by
      by_contra hf
      exact excludes_root hf ζ hζ
    rw [epsBar, MonoidHom.comp_apply,← he]
    exact he'
  obtain ⟨x,hx⟩ := (FieldView.choose N N).prime_root hm
  exact hr x hx

theorem later_simple (h : SameValues p (residual r) Z)
    (hs : Simple (geometric (LargeResidual.restricted r)).range) :
    Simple (geometric (LargeResidual.restricted (r.comp Z.emb))).range := by
  intro W hw
  apply hs W
  rintro _ ⟨g,rfl⟩
  obtain ⟨x,hx⟩ := h.kernel g
  change Keeps (residual r g.val) W
  rw [← hx]
  exact hw _ ⟨x,rfl⟩

theorem later_lines (Z : FieldView N K) (h : LocalLines j r) :
    LocalLines j (r.comp Z.emb) := by
  intro v w hw
  have hv : (p : OK N) ∈ (Reduction.below N v.val).val := by
    change algebraMap (𝓞 N) (𝓞 K) (p : 𝓞 N) ∈ v.val.val
    rw [map_natCast]
    exact v.prop
  obtain ⟨U,hu,hu',hs,hr⟩ := h ⟨_,hv⟩ _ (Z.above_below hw)
  exact ⟨U,hu,hu',fun i hi g ↦ hs i hi ⟨Z.emb g.val,Z.decomp_down g.prop⟩,hr⟩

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

def Crossing (Φ : Crystalline.Rings.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {N K ι : Type u} [Field N] [NumberField N] [Field K] [NumberField K]
    [Algebra N K] [Fintype ι] [LinearOrder ι]
    (κ : ℤ_[p] →+* V.D) (Z : FieldView N K) (r : GK N →* GL ι V.D),
    AllPlaces Φ κ (fun g ↦ (r g).val) →
      AllPlaces Φ κ (fun g ↦ (r (Z.emb g)).val)

variable [Algebra N K] [Algebra A K]

theorem Input.later (h : Input Φ Q κ j r d₀) (c : Crossing Φ)
    (Z : FieldView N K) {T : FieldView A K} (hc : CM T) (he : SameValues p (residual r) Z) :
    Input Φ T κ j (r.comp Z.emb) d₀ where
  cm := hc
  pos := h.pos
  odd := h.odd
  rank := h.rank
  root := later_root he h.root
  lc i := (h.lc i).comp_continuous Z.continuous
  finite := restrict_finite Z h.finite
  alg := h.alg
  sign := odd_later (between Q Z T) h.cm.real h.sign
  dual := pair_later Z T h.cm.real hc.degree h.dual
  simple := later_simple he h.simple
  periods := c κ Z r h.periods
  regular := by
    obtain ⟨b,hg,hb⟩ := h.regular
    exact ⟨_,Hodge.on_extension Z hg,fun σ ↦ hb _⟩
  lines := later_lines Z h.lines

end AfterPotential
end BUFM.PositiveBG
end



end


-- CofinalCrossing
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

open LocalIndices.Roster.CMFactors.SplitComparison.AtPrime 
open Crystalline.Rational SinglePlace.Induction Hodge.TateFixed
variable [Algebra N K]

theorem specific {z y : Induction.PointAt K p} (e : z.w = y.w) : z = y := by
  have h : z.v = y.v := by
    apply Subtype.ext
    apply Ideal.ext
    intro a
    rw [z.above.2 a, y.above.2 a, e]
  cases z
  cases y
  congr

theorem point_over (s : Arith.{u}) (J : FieldView N K) (q : Induction.PointAt K p)
    (V : Curves.Valuation.{u} p) [CharZero V.D] :
    ∃ (v : Induction.PointAt N p) (t : G p),
      Position.Aligned J (Rational.position v) (Rational.position q) t ∧
      ∀ f : decomp q.w, ∃ g : decomp v.w, J.emb f.val = g.val := by
  have hc : Primes.below (Reduction.below N q.v) = p := by
    apply not_iff_not.mp Primes.below_ne |>.mpr
    exact (FieldView.residue_below q.v p).mpr ((not_iff_not.mp Primes.below_ne).mp q.char)
  obtain ⟨φ,hφ⟩ := s.fields.frobenius N _ _ (J.above_below q.above)
  let z : Primes.Frobenius N := ⟨_,_,φ,hφ⟩
  obtain ⟨γ⟩ := comparison_exists V.D
  obtain ⟨t,ht⟩ := LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.aligned J z hc γ
  have ha : upperPoint J z hc = q := specific (J.transfer_back q.w)
  rw [ha] at ht
  exact ⟨_,t,ht,fun f ↦ ⟨⟨_,J.decomp_down f.property⟩,rfl⟩⟩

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

open LocalIndices.Roster.CMFactors.SplitComparison.AtPrime 
open Crystalline.Rational SinglePlace.Induction Hodge.TateFixed
variable [Algebra N K]

open scoped TensorProduct
section
variable (H : Type u) [Field H] [Algebra ℚ_[p] H] (M : Model p)
abbrev rise (t : G p) :=
  ScalarExtension.extend H ((Rational.action.{u} M) t).toAlgHom

theorem rise_comp (t g : G p) :
    rise H M (t*g) = (rise H M t).comp (rise H M g) := by
  unfold rise ScalarExtension.extend
  rw [map_mul, ← Algebra.TensorProduct.map_comp]
  rfl

variable {H}
theorem rise_twice (t g : G p) (Y : Matrix ι ι (H ⊗[ℚ_[p]] (ULift.{u} M.R))) :
    (rise H M t).toRingHom.mapMatrix ((rise H M g).toRingHom.mapMatrix Y) =
    (rise H M (t*g)).toRingHom.mapMatrix Y := by
  rw [rise_comp]
  rfl

theorem rise_fixed (t : G p) (a : V.D →+* H) (R : Matrix ι ι V.D) :
    (rise H M t).toRingHom.mapMatrix
        (((algebraMap H (H ⊗[ℚ_[p]] ULift.{u} M.R)).comp a).mapMatrix R) =
      ((algebraMap H (H ⊗[ℚ_[p]] ULift.{u} M.R)).comp a).mapMatrix R := by
  ext i j
  exact (rise H M t).commutes (a (R i j))
end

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

open LocalIndices.Roster.CMFactors.SplitComparison.AtPrime 
open Crystalline.Rational SinglePlace.Induction Hodge.TateFixed
variable [Algebra N K]

open scoped TensorProduct
theorem pass_coefficients {H : Type u} [Field H] [Algebra ℚ_[p] H] (M : Model p)
    (a : V.D →+* H) (R : Matrix ι ι V.D)
    (Y : GL ι (H ⊗[ℚ_[p]] ULift.{u} M.R))
    (t g f : G p) (e : t * f = g * t)
    (h : ((algebraMap H (H ⊗[ℚ_[p]] ULift.{u} M.R)).comp a).mapMatrix R *
      (rise H M g).toRingHom.mapMatrix Y.val = Y.val) :
    let X := Matrix.GeneralLinearGroup.map (rise H M t⁻¹).toRingHom Y
    ((algebraMap H (H ⊗[ℚ_[p]] ULift.{u} M.R)).comp a).mapMatrix R *
      (rise H M f).toRingHom.mapMatrix X.val = X.val := by
  have e' : f * t⁻¹ = t⁻¹ * g := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← e, inv_mul_cancel_left]
  have h' := congrArg (rise H M t⁻¹).toRingHom.mapMatrix h
  rw [map_mul, rise_fixed, rise_twice, ← e', ← rise_twice] at h'
  exact h'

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

open LocalIndices.Roster.CMFactors.SplitComparison.AtPrime 
open Crystalline.Rational SinglePlace.Induction Hodge.TateFixed
variable [Algebra N K]

theorem crossing (M : Models) (H : Valid M) (s : Arith.{u}) :
    Crossing.{u} (Rational.theory M H).rings := by
  intro l hl U hU F F' ω _ _ _ _ _ _ _ k J ρ h
  letI := (rationalScalar k).toAlgebra
  intro v w hw
  have hv : Primes.below v.val = l := (not_iff_not.mp Primes.below_ne).mpr v.property
  let q : Induction.PointAt F' l := ⟨v.val,w,hv,hw⟩
  obtain ⟨d,t,ht,hg⟩ := point_over s J q U
  let x : atPrime F l := ⟨d.v,(not_iff_not.mp Primes.below_ne).mp d.char⟩
  obtain ⟨Y,hY⟩ := h x d.w d.above
  refine ⟨Matrix.GeneralLinearGroup.map (rise (FractionRing U.D) (M l) t⁻¹).toRingHom Y, ?_⟩
  intro f
  obtain ⟨g,e⟩ := hg f
  dsimp only
  rw [show J.emb f.val = g.val from e]
  exact pass_coefficients (V := U) (M l) (OrderedFlag.inc U) (ρ g.val).val Y t _ _ (ht.act e) (hY g)


end AfterPotential
end BUFM.PositiveBG
end



end


-- CofinalSafe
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

variable {π : ParameterData N ι B.C} {a : (N →ₐ[ℚ] B.C) → ι → ℤ}
    {e : Closure V.D ≃+* B.C}

theorem Input.graded (h : Input Φ Q κ j r d₀) (c : Chebotarev N)
    (w : Potential.Attachment B) (hp : B.cm Q π a) (hm : Seed.MatchesAtGood (B := B) π e r)
    (q : Closure V.D ≃+* E) (hq : ∀ x, q (Coefficient.base V x) = j x) :
    Hodge.graded (j.comp ((OrderedFlag.inc V).comp κ))
      (q.symm.trans e).toRingHom (scalarExtension j r) a := by
  obtain ⟨d⟩ := comparison_exists V.D
  letI := Valued.mk' d.A.valuation
  obtain ⟨t,ht,hw⟩ := w κ e d h.cm.real h.cm.2 h.cm.degree hp
  have hs := OrdinaryDual.OrdinaryPair.generic_irreducible (Potential.simple_full h.simple)
  obtain ⟨P,hP⟩ := Potential.identify c hs.completely_reducible h.lc d hm ht
  exact Hodge.Transport.transfer (i := e.toRingHom) q (fun x ↦ hq _) h.alg _
    (fun x ↦ congrArg e (q.symm_apply_apply x)) (Seed.mapped_conjugacy q hq hP) hw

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

variable [Algebra N K] [Algebra A K] {T₁ : FieldView A K} {Z : FieldView N K}
   {τ : ParameterData K ι B.C} {b₁ : (K →ₐ[ℚ] B.C) → ι → ℤ}

theorem Input.both (h : Input Φ Q κ j r d₀) (g : Input Φ T₁ κ j (r.comp Z.emb) d₀)
    (c : ∀ (H : Type u) [Field H] [NumberField H], Chebotarev H)
    (van : Hodge.TateVanishing.{u}) (w : Potential.Attachment B)
    (hp : B.cm Q π a) (hm : Seed.MatchesAtGood (B := B) π e r)
    (hp' : B.cm T₁ τ b₁) (hm' : Seed.MatchesAtGood (B := B) τ e (r.comp Z.emb)) :
    Hodge.SameWeights b₁ (a ∘ Relative.lower N) := by
  obtain ⟨q,hq⟩ := Seed.compare_closure h.alg
  exact (g.graded (c _) w hp' hm' q hq).same van
    (Hodge.on_extension Z (h.graded (c _) w hp hm q hq))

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

variable [Algebra N K] {τ : ParameterData K ι B.C}

theorem Input.first (h : Input Φ Q κ j r d₀) (Z : FieldView N K)
    (hm : Seed.MatchesAtGood (B := B) π e r)
    (hm' : Seed.MatchesAtGood (B := B) τ e (r.comp Z.emb)) :
    ExtendsValues π τ := by
  obtain ⟨U,hU,hu⟩ := h.finite
  obtain ⟨D,hD,hd⟩ := hm
  obtain ⟨S,hS,hs⟩ := hm'
  refine ⟨_,(above_finite (L:=K) (hU.union hD)).union hS,?_⟩
  intro z hz hn
  obtain ⟨f,d,_,hf,he,hdown⟩ := RelativeFrobenius.downstairs Z z
  rw [hf] at he
  have hx : f.v ∉ U ∪ D := by rw [hf]; exact fun hx ↦ hz (.inl hx)
  have hu' := hdown r (hu _ (fun hw ↦ hx (.inl hw)))
  rw [degree_eq hn he, pow_one] at hu'
  rw [← hs z (fun y ↦ hz (.inr y)), ← hf, ← hd f (fun y ↦ hx (.inr y))]
  unfold scalarExtension
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply _ r, hu']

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

inductive Focused (B : Form.Catalogue.{u}) (Q : FieldView L N)
    (r : GK N →* GL ι V.D) (e : Closure V.D ≃+* B.C) (C : AlgebraicField N) : Prop
  | extend {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
      [Algebra L A] [Algebra N K] [Algebra A K] [IsGalois N K]
      (Y : FieldView L A) (Z : FieldView N K) (T : FieldView A K)
      (ht : CM T) (sq : ∀ g, Q.emb (Z.emb g) = Y.emb (T.emb g))
      (hz : Z.subfield.fieldRange ⊓ C = ⊥)
      (hm : ∀ {H : Type u} [Field H] [NumberField H] [Algebra H K] (Q' : FieldView H K),
        CM Q' → ∃ π a, B.cm Q' π a ∧ Seed.MatchesAtGood (B:=B) π e (r.comp Z.emb))

def Precise (Φ : Crystalline.Rings.{u}) (B : Form.Catalogue.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L N E ι : Type u} [Field L] [NumberField L] [Field N]
    [NumberField N] [Algebra L N] [Field E] [CharZero E] [IsAlgClosed E]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {Q : FieldView L N} {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
    {r : GK N →* GL ι V.D} {d : ℤ},
    Input Φ Q κ j r d → ∀ C : AlgebraicField N, FiniteDimensional N C → IsGalois N C →
    ∀ e : Closure V.D ≃+* B.C, Focused B Q r e C

def seed (Φ : Crystalline.Rings.{u}) (B : Form.Catalogue.{u}) : Tags B :=
  fun {_ N ι} _ _ _ _ _ _ _ Q π _ ↦
    ∃ (p : ℕ) (_ : Fact p.Prime) (V : Curves.Valuation.{u} p) (_ : CharZero V.D)
      (E : Type u) (_ : Field E) (_ : CharZero E) (_ : IsAlgClosed E)
      (κ : ℤ_[p] →+* V.D) (j : FractionRing V.D →+* E)
      (r : GK N →* GL ι V.D) (d : ℤ) (e : Closure V.D ≃+* B.C),
      Input Φ Q κ j r d ∧ Seed.MatchesAtGood (B:=B) π e r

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

inductive Safe (Φ : Crystalline.Rings.{u}) (B : Form.Catalogue.{u}) (Q : FieldView L N)
    (κ : ℤ_[p] →+* V.D) (j : FractionRing V.D →+* E) (r : GK N →* GL ι V.D) (d : ℤ)
    (e : Closure V.D ≃+* B.C) (C : AlgebraicField N) : Prop
  | extend {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
      [Algebra L A] [Algebra N K] [Algebra A K] [IsGalois N K]
      (Y : FieldView L A) (Z : FieldView N K) (T : FieldView A K)
      (ht : CM T) (sq : ∀ g, Q.emb (Z.emb g) = Y.emb (T.emb g))
      (hz : Z.subfield.fieldRange ⊓ C = ⊥)
      (hm : ∀ {H : Type u} [Field H] [NumberField H] [Algebra H K] (Q' : FieldView H K),
        CM Q' → Input Φ Q' κ j (r.comp Z.emb) d ∧
          ∃ π a, B.cm Q' π a ∧ Seed.MatchesAtGood (B:=B) π e (r.comp Z.emb))

theorem Precise.safeguard (t : Precise Φ B) (c : Crossing Φ)
    (h : Input Φ Q κ j r d₀) (C : AlgebraicField N) (hf : FiniteDimensional N C) (hg : IsGalois N C)
    (e : Closure V.D ≃+* B.C) : Safe Φ B Q κ j r d₀ e C := by
  obtain ⟨D,hD,hd,ha⟩ := h.avoidance
  haveI := IntermediateField.finiteDimensional_sup C D
  haveI := IntermediateField.normal_sup N _ C D
  haveI : IsGalois N (C ⊔ D : AlgebraicField N) := ⟨⟩
  cases t h (C ⊔ D) inferInstance inferInstance e with
  | extend Y Z T ht sq hz hm =>
    rw [← le_bot_iff] at hz
    refine .extend Y Z T ht sq (le_bot_iff.mp ((inf_le_inf_left _ le_sup_left).trans hz)) ?_
    intro H _ _ _ Q' h'
    exact ⟨h.later c Z h' (ha _ Z (le_bot_iff.mp ((inf_le_inf_left _ le_sup_right).trans hz))),
      hm Q' h'⟩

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

theorem Input.tagged (h : Input Φ Q κ j r d₀)
    (hm : Seed.MatchesAtGood (B:=B) π e r) (a : (N →ₐ[ℚ] B.C) → ι → ℤ) :
    seed Φ B Q π a :=
  ⟨p,inferInstance,V,inferInstance,E,inferInstance,inferInstance,inferInstance,
    κ,j,r,d₀,e,h,hm⟩

theorem Precise.first (t : Precise Φ B) (c : Crossing Φ) :
    GaloisTraceTheorem Φ (fresh B (seed Φ B)) := by
  intro p hp K H E fK nK fH nH u fE zE cE V zV ι fi li Q κ j r d
    hK hi hd hn hp' hl hz hc hr he ho ht hs hφ hreg hlines C hf hg
  let h : Input Φ Q κ j r d :=
    ⟨⟨hK,hi,hd⟩,hn,hp',hl,hz,hc,hr,he,ho,ht,hs,hφ,hreg,hlines⟩
  let c₀ := (Coefficient.comparison_exists V.D).some.j.symm.trans B.complex.symm
  cases t.safeguard c h C hf hg c₀ with
  | extend Y Z T hT sq ha hm =>
    refine .extend Y Z T hT.real hT.degree sq ha ?_
    intro H _ _ _ P h₁ h₂ h₃
    obtain ⟨i,π,a,hp,hq⟩ := hm P ⟨h₁,h₂,h₃⟩
    exact ⟨c₀,π,a,Generated.start hp (i.tagged hq a),hq⟩

end AfterPotential
end BUFM.PositiveBG
end



end
