import CofinalConstruction




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # Using one definite spectrum in both residue characteristics -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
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
namespace AuxiliaryCM

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

open DescentPrime Primes.Marking.Ambient.Projection
set_option maxHeartbeats 10200000
set_option synthInstance.maxHeartbeats 800000


open AfterPotential
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
def UniformSupply (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (_ : PotentialCMData s I Q W₀) : Prop :=
  ∀ [NumberField M], LocalLaws.{u} → SolubleLaws.{u} → 2 ≤ n →
    ∀ {φ : F →+* ℂ}, RealLift φ c → SinglePrime.FullInertia F p → BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed E Y

theorem PotentialCMData.finishUniform (b : PotentialCMData s I Q W₀)
    (B : LocalLaws.{u}) (Z₀ : SolubleLaws.{u})
    (hn : 2 ≤ n) {φ : F →+* ℂ} (hc : RealLift φ c) (hf : SinglePrime.FullInertia F p)
    (h : UniformSupply E b) : BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed E Y :=
  h B Z₀ hn hc hf

def Centered.UniformMatrix {b₁ : PotentialCMData s I Q W₀} (_ : Centered A₀ b₁)
    (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (_ : LocalLaws.{u}) : Prop :=
  let _ := (inferInstance : NumberField L)
  UniformSupply E b₁

def Centered.UniformLevel {b₁ : PotentialCMData s I Q W₀} (_ : Centered A₀ b₁)
    (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) : Prop :=
  let _ := (inferInstance : NumberField L)
  UniformSupply E b₁

omit [NumberField M] in
theorem Centered.keepMatrix {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {L₀ : LocalLaws.{u}} (h : r.UniformMatrix E L₀) : r.UniformMatrix E L₀ := h

omit [NumberField M] in
theorem Centered.toLevel {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {L₀ : LocalLaws.{u}} (h : r.UniformMatrix E L₀) : r.UniformLevel E := h

omit [NumberField M] in
theorem Centered.keepLevel {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    (h : r.UniformLevel E) : r.UniformLevel E := h

omit [NumberField M] in
theorem Centered.toSupply {b₁ : PotentialCMData s I Q W₀} (r : Centered A₀ b₁)
    (_ : 2 ≤ n) (_ : SinglePrime.FullInertia F p) (h : r.UniformLevel E) :
    UniformSupply E b₁ := h

end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # Using one definite spectrum in both residue characteristics -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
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
namespace AuxiliaryCM

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

open DescentPrime Primes.Marking.Ambient.Projection
set_option maxHeartbeats 10200000
set_option synthInstance.maxHeartbeats 800000


open AfterPotential
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
/-- A sufficient cofinality condition, imposed only on a twisted
    Steinberg system which has a self-dual cuspidal realization. -/
def FurtherTransfer {A₀ : Spectra.{u}} (Φ : WeilSpectrum A₀) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    (Q : FieldView L N) (κ : ℤ_[p] →+* V.D) (r : GK N →* GL ι V.D)
    (θ : GK N →* V.Dˣ),
    CyclicTower.CM Q → SteinbergModel p r →
    A₀.selfDual.models.realizes Q κ (twist r θ) →
      AfterPotential.Cofinal Φ Q κ (twist r θ)

omit [NumberField M] in
theorem Centered.uniform_of_catalogue {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {L₀ : LocalLaws.{u}} (hy : Y.Standard) (Φ : WeilSpectrum A₀) (_ : Φ.lift) (h₂ : FurtherTransfer Φ)
    (D₀ : DefiniteCatalogue.{u})
    (hL : BUFM.Torsion.BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.levels D₀ E)
    (hd₀ : D₀.descends) (hr : D₀.realizes Φ) : r.UniformMatrix E L₀ := by
  intro _ B T₀ hn φ hc hf
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  haveI : Nonempty (Rows (D.JAny × Fin n) O) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by have := U.pos; omega) (D.lowerAny O))
  exact r.construct_uniform E B hy Φ D₀ hL hd₀ hr T₀ hn hc hf
    (h₂ Q b₁.ring s.r r.ξ⁻¹ ⟨b₁.real,b₁.first.nonreal,b₁.first.degree⟩ s.steinberg r.auto)

end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # Using one definite spectrum in both residue characteristics -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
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
namespace AuxiliaryCM

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

open DescentPrime Primes.Marking.Ambient.Projection
set_option maxHeartbeats 10200000
set_option synthInstance.maxHeartbeats 800000


open AfterPotential
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
def UniformResponse (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (b : PotentialCMData s I Q W₀) : Prop :=
  let _ := (inferInstance : NumberField N)
  UniformSupply E b
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


open Lean HypothesisTransfer
set_option maxHeartbeats 2000000000
set_option maxRecDepth 65000
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  let replacements := #[
    ("BUFM.Control.FlagQuotient.AtDepth", "BUFM.Control.FlagQuotient.BoundedFlags"),
    ("BUFM.Control.FlagQuotient.AtDepth.fixed_flags", "BUFM.Control.FlagQuotient.BoundedFlags.fixed_flags"),
    ("BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.levels", "BUFM.Torsion.BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.levels"),
    ("BUFM.PositiveBG.OrdinaryData", "BUFM.Weighted.BUFM.PositiveBG.OrdinaryData"),
    ("BUFM.PositiveBG.OrdinaryData.ring", "BUFM.Weighted.BUFM.PositiveBG.OrdinaryData.ring"),
    ("BUFM.PositiveBG.OrdinaryData.χ", "BUFM.Weighted.BUFM.PositiveBG.OrdinaryData.χ"),
    ("BUFM.PositiveBG.OrdinaryData.exponent", "BUFM.Weighted.BUFM.PositiveBG.OrdinaryData.exponent"),
    ("BUFM.PositiveBG.OrdinaryData.X", "BUFM.Weighted.BUFM.PositiveBG.OrdinaryData.X"),
    ("BUFM.PositiveBG.OrdinaryData.f", "BUFM.Weighted.BUFM.PositiveBG.OrdinaryData.f"),
    ("BUFM.PositiveBG.OrdinaryData.finite", "BUFM.Weighted.BUFM.PositiveBG.OrdinaryData.finite"),
    ("BUFM.PositiveBG.OrdinaryData.initial", "BUFM.Weighted.BUFM.PositiveBG.OrdinaryData.initial"),
    ("BUFM.FrameFull.BUFM.PositiveBG.ClassicalData.mk", "BUFM.Weighted.BUFM.FrameFull.BUFM.PositiveBG.ClassicalData.mk"),
    ("BUFM.FrameFull.BUFM.PositiveBG.ClassicalData", "BUFM.Weighted.BUFM.FrameFull.BUFM.PositiveBG.ClassicalData"),
    ("BUFM.PositiveBG.FieldLevel", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel"),
    ("BUFM.PositiveBG.FieldLevel.O", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.O"),
    ("BUFM.PositiveBG.FieldLevel.b", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.b"),
    ("BUFM.PositiveBG.FieldLevel.X", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.X"),
    ("BUFM.PositiveBG.FieldLevel.f", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.f"),
    ("BUFM.PositiveBG.FieldLevel.t", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.t"),
    ("BUFM.PositiveBG.FieldLevel.lift", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.lift"),
    ("BUFM.PositiveBG.FieldLevel.B", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.B"),
    ("BUFM.PositiveBG.FieldLevel.flags", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.flags"),
    ("BUFM.PositiveBG.FieldLevel.S₀", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.S₀"),
    ("BUFM.PositiveBG.FieldLevel.θ", "BUFM.Weighted.BUFM.PositiveBG.FieldLevel.θ"),
    ("BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.data", "BUFM.Weighted.BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.data"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Realized", "BUFM.Weighted.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Realized"),
    ("BUFM.FrameFull.BUFM.IntegralProof.BUFM.GraphProof.BUFM.Reduction.InductionDomain.LaunchAny.of_forms", "BUFM.Weighted.BUFM.FrameFull.BUFM.IntegralProof.BUFM.GraphProof.BUFM.Reduction.InductionDomain.LaunchAny.of_forms"),
    ("BUFM.PositiveBG.CMChoice", "BUFM.Weighted.BUFM.PositiveBG.CMChoice"),
    ("BUFM.PositiveBG.CMChoice.level", "BUFM.Weighted.BUFM.PositiveBG.CMChoice.level"),
    ("BUFM.FrameFull.BUFM.MarkedProof.BUFM.DiskProof.BUFM.GraphProof.BUFM.NormalizedProof.BUFM.PureTrace.BUFM.Reduction.InductionDomain.LaunchAny.Realized.exclude", "BUFM.Weighted.BUFM.FrameFull.BUFM.MarkedProof.BUFM.DiskProof.BUFM.GraphProof.BUFM.NormalizedProof.BUFM.PureTrace.BUFM.Reduction.InductionDomain.LaunchAny.Realized.exclude"),
    ("BUFM.Control.Cover.Hyperspecial", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial"),
    ("BUFM.Control.Cover.Hyperspecial.hyp", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial.hyp"),
    ("BUFM.Control.Cover.Hyperspecial.action", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial.action"),
    ("BUFM.Control.Cover.Hyperspecial.level", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial.level"),
    ("BUFM.Control.Cover.Hyperspecial.fibres", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial.fibres"),
    ("BUFM.Control.Cover.Across", "BUFM.Spread.BUFM.Control.Cover.Across"),
    ("BUFM.Control.Cover.Hyperspecial.rel", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial.rel"),
    ("BUFM.Control.Cover.Hyperspecial.cell", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial.cell"),
    ("BUFM.Control.Cover.Hyperspecial.maps", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial.maps"),
    ("BUFM.Control.Cover.Hyperspecial.stable", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial.stable"),
    ("BUFM.Control.Cover.Hyperspecial.pos", "BUFM.Spread.BUFM.Control.Cover.Hyperspecial.pos"),
    ("BUFM.Control.Cover.Square", "BUFM.Spread.BUFM.Control.Cover.Square"),
    ("BUFM.Control.Cover.Tower.levels", "BUFM.Spread.BUFM.Control.Cover.Tower.levels"),
    ("BUFM.Control.Cover.Tower", "BUFM.Spread.BUFM.Control.Cover.Tower"),
    ("BUFM.Control.Cover.Tower.casesOn", "BUFM.Spread.BUFM.Control.Cover.Tower.casesOn"),
    ("BUFM.Primes.Marking.Ambient.Projection.InitialLevel.UncutAt", "BUFM.Spread.BUFM.Primes.Marking.Ambient.Projection.InitialLevel.UncutAt"),
    ("BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels", "BUFM.Spread.BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels"),
    ("BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.Forms", "BUFM.Spread.BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.Forms"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed.over", "BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed.over"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed", "BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.matrices_of_catalogue", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.uniform_of_catalogue"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.Matrices", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.UniformMatrix"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.Jacquet", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.UniformMatrix"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.Packets", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.UniformLevel"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.Levels", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.UniformLevel"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.Matrices.jacquet", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.keepMatrix"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.Jacquet.packets", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.toLevel"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.Packets.levels", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.keepLevel"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.supplies", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.toSupply"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.SuppliesLevels", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.UniformResponse"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.PotentialCMData.construct", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.PotentialCMData.finishUniform"),
    ("BUFM.PositiveBG.SinglePlace.WeilSpectrum.cyclic", "BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.FurtherTransfer"),
    ("BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed.rec", "BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed.rec")]
  let src := #[
    "BUFM.Control.Cover.Across.pull",
    "BUFM.Control.Cover.Across.sum",
    "BUFM.Control.Cover.Hyperspecial.depth",
    "BUFM.Control.Cover.Hyperspecial.weyl_link",
    "BUFM.Control.Cover.Hyperspecial.flags",
    "BUFM.Control.Cover.Square.top",
    "BUFM.Control.Cover.Square.right",
    "BUFM.Control.Cover.Square.left",
    "BUFM.Control.Cover.Square.flags",
    "BUFM.Control.Cover.Square.bottom",
    "BUFM.Control.Cover.Square.good",
    "BUFM.Control.Cover.Square.spaces",
    "BUFM.Control.Cover.Square.appearing",
    "BUFM.Control.Cover.Tower.spaces",
    "BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.Forms.levels",
    "BUFM.FrameFull.BUFM.PositiveBG.AdelicData.mk",
    "BUFM.FrameFull.BUFM.PositiveBG.AdelicData",
    "BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.Forms.unit",
    "BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.adelic",
    "BUFM.FrameFull.BUFM.PositiveBG.AdelicData.spaces",
    "BUFM.FrameFull.BUFM.PositiveBG.AdelicData.tame",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.Ω",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.K₂",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.field",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.zero",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.top'",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.top",
    "BUFM.Primes.Marking.Ambient.Projection.InitialLevel.from_uncut",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.algebra",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.u₀",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.compact",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.group",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.base",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.t2'",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.exponent",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.powers",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.closed",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.cont",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.t2",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.ring",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.finite",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.embeds",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.η",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.ring'",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.levels",
    "BUFM.Primes.Marking.Ambient.Projection.UnprojectedLevels.cut",
    "BUFM.FrameFull.BUFM.PositiveBG.AdelicData.order",
    "BUFM.FrameFull.BUFM.PositiveBG.AdelicData.localize",
    "BUFM.FrameFull.BUFM.IntegralProof.BUFM.GraphProof.BUFM.Reduction.InductionDomain.LaunchAny.of_adelic",
    "BUFM.FrameFull.BUFM.IntegralProof.BUFM.GraphProof.BUFM.Reduction.InductionDomain.LaunchAny.of_field_level",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed.casesOn",
    "BUFM.FrameFull.BUFM.IntegralProof.BUFM.GraphProof.BUFM.Reduction.InductionDomain.LaunchAny.Constructed.realize",
    "BUFM.FrameFull.BUFM.PositiveBG.OddConstructions",
    "BUFM.FrameFull.BUFM.PositiveBG.DyadicConstructions",
    "BUFM.FrameFull.BUFM.IntegralProof.BUFM.MarkedProof.BUFM.DiskProof.BUFM.GraphProof.BUFM.NormalizedProof.BUFM.PureTrace.BUFM.PositiveBG.torsion_of_cm",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Supplied.point",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Supplied",
    "BUFM.FrameFull.BUFM.PositiveBG.OddPoints",
    "BUFM.FrameFull.BUFM.PositiveBG.DyadicPoints",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Supplied.rec",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Supplied.casesOn",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Supplied.construct",
    "BUFM.FrameFull.BUFM.IntegralProof.BUFM.MarkedProof.BUFM.DiskProof.BUFM.GraphProof.BUFM.NormalizedProof.BUFM.PureTrace.BUFM.PositiveBG.torsion_of_points",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.CenteredObligation",
    "BUFM.FrameFull.BUFM.PositiveBG.DyadicCentered",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.JacquetObligation",
    "BUFM.FrameFull.BUFM.PositiveBG.DyadicJacquet",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.LevelObligation",
    "BUFM.FrameFull.BUFM.PositiveBG.DyadicLevels",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.MatrixObligation",
    "BUFM.FrameFull.BUFM.PositiveBG.DyadicMatrices",
    "BUFM.FrameFull.BUFM.PositiveBG.OddCentered",
    "BUFM.FrameFull.BUFM.PositiveBG.OddJacquet",
    "BUFM.FrameFull.BUFM.PositiveBG.OddLevels",
    "BUFM.FrameFull.BUFM.PositiveBG.OddMatrices",
    "BUFM.FrameFull.BUFM.PositiveBG.odd_matrices",
    "BUFM.FrameFull.BUFM.PositiveBG.two_matrices",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Fields.supply",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Fields.from_source",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.PacketObligation",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.JacquetObligation.packets",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.MatrixObligation.jacquet",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.PacketObligation.centered",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.dyadic_from_traces",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.DyadicTraceFibre.supply",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.centered_obligation",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.odd_supply",
    "BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.OddFibre.supply",
    "BUFM.Theorem13.via_potential.part0",
    "BUFM.Theorem13.via_potential.part1",
    "BUFM.Theorem13.via_potential.part2",
    "BUFM.Theorem13.via_potential.part3",
    "BUFM.Theorem13.via_potential.part4",
    "BUFM.Theorem13.via_potential.part5",
    "BUFM.Theorem13.via_potential.part6",
    "BUFM.Theorem13.via_potential.part7",
    "BUFM.Theorem13.via_potential.part8",
    "BUFM.Theorem13.via_potential.part9"]
  let fixed := replacements.map fun (x,y) ↦ (x.toName,y.toName)
  let _ ← Propagate.build (`BUFM.Further ++ ·) fixed (src.map String.toName)

