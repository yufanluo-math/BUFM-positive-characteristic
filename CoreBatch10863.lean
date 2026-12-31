import CoreBatch10848
import Packed743.B0084
import CoreBatch10854
import Extended755.E250
import CoreBatch10338
import Extended755.E272
import BUFM.QuadraticSign
import BUFM.ViewCyclotomy
import CoreBatch10326
import CoreBatch00561
import BUFM.SignedSplit


-- Extended755.E265
section





/-! # The smooth Steinberg criterion on the original cuspidal spectrum -/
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
/-- A choice of smooth local factors on the given global classes. -/
structure SmoothFactors (X : Classes.{u}) where
  localSpace : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ},
    (X.classes K n).Rep → ∀ v : Place K, LocalSpace (panel v) (ULift.{u} (Fin n))

def SmoothFactors.atPrime {X : Classes.{u}} (H : SmoothFactors X)
    (π : (X.classes N d).Rep) (p : ℕ) : Prop :=
  ∀ v : Place N, (p : OK N) ∈ v.val → SteinbergTwist (H.localSpace π v)

def SmoothFactors.detection {X : Classes.{u}} (H : SmoothFactors X) : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ}
    (π : (X.classes K n).Rep) (p : ℕ), ((X.classes K n).parameter π).full p →
      H.atPrime π p

def original (W : Published.CuspidalData.{u}) (E : ArtinInputs.{u}) :
    SmoothFactors (W.packets.spectrum.catalogue.intrinsic E).data where
  localSpace {K} _ _ {n} π v := (W.factors.all K n).space π v

/-- This is the forward correspondence on the local factor present in
the original cuspidal spectrum. -/
theorem original_detection (W : Published.CuspidalData.{u}) (E : ArtinInputs.{u})
    (hL : W.withClassTransfer) : (original W E).detection := by
  obtain ⟨_,_,b,h,_⟩ := hL
  intro K _ _ n π p hp v hv
  let F := W.factors.all K n
  have hn : 0 < n := F.positive π
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  obtain ⟨_,ht⟩ := h v
  have hm : (F.parameter W.correspondence π v).N ^ (n-1) ≠ 0 :=
    (hp v hv).2 (n-1) (by omega)
  exact forward_steinberg W.symbols.family E W.correspondence (W.inductionFromParameters b)
    ht (F.space π v) (F.simple π v) (F.parameter W.correspondence π v) hn
    (W.semisimple_at π v) hm (F.parameter_label W.correspondence π v)

end BUFM.PositiveBG.SameSpectrum
end
end


-- Extended755.E266
section



/-! # Both sets of local factors on the same conjugate self-dual, polarized class -/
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

def SmoothStart (q : ℕ) (X : Classes.{u}) (W : X.WeilTable) (H : SmoothFactors X)
    (J₁ : DefiniteCatalogue.{u}) (Y : D.LaunchAny P J c η O) (A : AlgebraicField M) : Prop :=
  let A₀ := X.packets.initialSpectra
  ∃ (N L : Type u) (_ : Field N) (_ : NumberField N) (_ : Field L) (_ : NumberField L)
    (_ : Algebra F L) (_ : Algebra L N) (_ : Algebra M N)
    (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L)
    (b : PotentialCMData s I Q W₀) (r : Centered A₀ b) (C : s.Control)
    (_ : s.Prescriptions I Q W₀ C) (b₀ : ℕ),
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
          ∃ B : GL (Rows (D.JAny × Fin n) O) (Coefficient.Closure s.R.D),
            ∀ g, B * t g * B⁻¹ = scalarExtension (Coefficient.base s.R) w g) ∧
        ∀ (E' : Type u) [Field E'] (i : s.R.D →+* E'), Function.Injective i →
          ∀ V₀ : Subgroup (GK N), V₀.FiniteIndex →
            Simple (((epsilon N p).ker ⊓ V₀).map (byMap i w))
omit [NumberField M] in
theorem ClassStart.on_smooth {q : ℕ} {A : AlgebraicField M}
    {X : Classes.{u}} {W : X.WeilTable} {H : SmoothFactors X} (h : ClassStart q X W J₁ Y A)
    (hs : H.detection) : SmoothStart q X W H J₁ Y A := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,r,C,a,b₀,h₀,h₁,h₂,he,h₃,h₄,hb,π,
    hπ,hw,hc,hp,hq,rest⟩ := h
  exact ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,r,C,a,b₀,h₀,h₁,h₂,he,h₃,h₄,hb,π,
    hπ,hw,hc,hp,hq,hs π p hp,hs π q hq,rest⟩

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
structure SmoothStarts (X : Satake.Cuspidal.Classes.{u}) (W : X.WeilTable) (H : SmoothFactors X)
    (D : DefiniteCatalogue.{u}) : Prop where
  odd : ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}) (A : Avoidance.AlgebraicField F),
        FiniteDimensional F A → ∀ bad : Set ℕ, bad.Finite →
          ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ bad) ∧
            SmoothStart q X W H D Y A
  dyadic : ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ (Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1})
        (A : Avoidance.AlgebraicField Z.E),
        FiniteDimensional Z.E A → ∀ bad : Set ℕ, bad.Finite →
          ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ bad) ∧
            SmoothStart q X W H D Y A


theorem smooth_starts {X : Satake.Cuspidal.Classes.{u}} {W : X.WeilTable}
    {H : SmoothFactors X} {D : DefiniteCatalogue.{u}}
    (h : ClassStarts X W D) (hs : H.detection) : SmoothStarts X W H D := by
  constructor
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y A hA bad hb
    obtain ⟨q,hq,z⟩ := h.odd p n hp hn F hF hf φ c hc U V P Y A hA bad hb
    exact ⟨q,hq,z.on_smooth hs⟩
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y A hA bad hb
  obtain ⟨q,hq,z⟩ := h.dyadic p n hp hn F hF hf φ c hc U V P Z hi hr Y A hA bad hb
  exact ⟨q,hq,z.on_smooth hs⟩

end BUFM.PositiveBG.SameSpectrum
end
end


-- Extended755.E273
section




/-! # The prescribed centering character on the lattice giving the actual parameter -/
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

/-- The centering formula and the recovery of the original polarized
lattice for the precise twist whose Galois comparison is used. -/
def ExplicitCenter (r : Centered A₀ b₁) : Prop :=
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  let w := twist s.r r.ξ⁻¹
  let m := Fintype.card (Rows (D.JAny × Fin n) O)
  (p ≠ 2 → ∀ g : GK N, residue s.R.D (r.ξ g).val = 1 ∧
    r.ξ g ^ 2 = (Tate.cyc N b₁.ring g / Tate.teich N b₁.ring g) ^ ((m : ℤ)-1) ∧
    ∀ t : s.R.Dˣ, residue s.R.D t.val = 1 →
      t ^ 2 = (Tate.cyc N b₁.ring g / Tate.teich N b₁.ring g) ^ ((m : ℤ)-1) → t = r.ξ g) ∧
  (p = 2 → seedFactor s.f η s.j = 1 ∧
    ∃ l : ℕ, m = 2*l+1 ∧ ∀ g : GK N, r.ξ g = Tate.cyc N b₁.ring g ^ l) ∧
  A₀.selfDual.models.realizes Q b₁.ring w ∧
  Equation s.σ w s.q (cyclicPower N b₁.ring ((m : ℤ)-1)) ∧
  (∀ v : atPrime N p, ∀ x, Above x v.val → Nonempty (SteinbergInput r.j b₁.ring w x 1)) ∧
  twist w r.ξ = s.r ∧
  OriginLattice (D.modelAny P) (D.conjugate c) η s.f s.j s.σ (twist w r.ξ) s.q

omit [NumberField M] in
theorem explicit_center (r : Centered A₀ b₁) (hy : Y.Standard) : ExplicitCenter r := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  have ht : twist (twist s.r r.ξ⁻¹) r.ξ = s.r := by
    rw [twist_pair,show r.ξ⁻¹ * r.ξ = 1 by ext g : 1; simp]
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact one_smul s.R.D (s.r g).val
  refine ⟨r.odd_formula hy,r.dyadic_formula hy,r.auto,
    r.central.csd s.match_at_origin.pairing,r.localAt,ht,?_⟩
  rw [ht]
  exact s.match_at_origin

end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end
end


-- Extended755.E274
section



/-! # The single comparison, both sets of places, and both regular cosets on the same object -/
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

def InitialCusp (q : ℕ) (X : Classes.{u}) (W : X.WeilTable) (H : SmoothFactors X)
    (J₁ : DefiniteCatalogue.{u}) (Y : D.LaunchAny P J c η O) (A : AlgebraicField M) : Prop :=
  let A₀ := X.packets.initialSpectra
  ∃ (N L : Type u) (_ : Field N) (_ : NumberField N) (_ : Field L) (_ : NumberField L)
    (_ : Algebra F L) (_ : Algebra L N) (_ : Algebra M N)
    (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L)
    (b : PotentialCMData s I Q W₀) (r : Centered A₀ b) (C : s.Control)
    (_ : s.Prescriptions I Q W₀ C) (b₀ : ℕ),
    ExplicitCenter r ∧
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

omit [NumberField M] in
theorem SmoothStart.with_cosets {q : ℕ} {A : AlgebraicField M}
    {X : Classes.{u}} {W : X.WeilTable} {H : SmoothFactors X}
    (h : SmoothStart q X W H J₁ Y A) (hy : Y.Standard) (R : Arithmetic.{u}) :
    InitialCusp q X W H J₁ Y A := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  haveI : Nonempty (Rows (D.JAny × Fin n) O) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by have := U.pos; omega) (D.lowerAny O))
  obtain ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,r,C,a,b₀,h₀,h₁,h₂,he,h₃,h₄,hb,π,
    hπ,hw,hc,hp,hq,sp,sq,σ,c₀,hσ,hm,ha,hg,⟨t,ht,B,hB⟩,rest⟩ := h
  have hs : cosetConclusions p t :=
    (for_twisted_model R s.steinberg r.ξ⁻¹).conjugate B hB
  exact ⟨N,L,_,_,_,_,_,_,_,s,I,Q,W₀,b,r,C,a,b₀,explicit_center r hy,
    h₀,h₁,h₂,he,h₃,h₄,hb,π,hπ,hw,hc,hp,hq,sp,sq,σ,c₀,hσ,hm,ha,hg,
    ⟨t,ht,hs,B,hB⟩,rest⟩

end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end
end


-- Extended755.E277
section




/-! # The two explicit multipliers on the real field and their signs -/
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


variable {R : Curves.Valuation.{u} p}

theorem teich_at_real (κ : ℤ_[p] →+* R.D) (hp : p ≠ 2)
    {x : GK L} {ψ : L →+* ℂ} (hx : RealLift ψ x) :
    Tate.teich L κ x = -1 := by
  have h₂ : ((2 : ℕ) : ResidueField R.D) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using odd_residue_two (ResidueField R.D) hp
  refine tame_same h₂ ?_ (by simp) ?_
  · rw [sq,← map_mul,hx.square,map_one]
  rw [← Tate.red]
  change residue R.D (κ (epsilon L p x).val) = residue R.D (-1)
  rw [hx.cyclo p,map_neg,map_one]

theorem teich_restrict (Q : FieldView L N) (κ : ℤ_[p] →+* R.D) (g : GK N) :
    Tate.teich L κ (Q.emb g) = Tate.teich N κ g := by
  let i := RingHom.id (ResidueField R.D)
  refine tame_same (unit_number i)
    ((lift_tame i (Tate.digitChar L κ)).choose_spec.1 (Q.emb g))
    ((lift_tame i (Tate.digitChar N κ)).choose_spec.1 g) ?_
  rw [← Tate.red,← Tate.red]
  change residue R.D (κ (epsilon L p (Q.emb g)).val) = residue R.D (κ (epsilon N p g).val)
  rw [Q.cyclotomic]


end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end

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


def realQuadratic (b : PotentialCMData s I Q W₀) : GK L →* s.R.Dˣ :=
  (Units.map (Int.castRingHom s.R.D).toMonoidHom).comp (Q.quadratic b.first.degree)

def PrescribedMultiplier (b : PotentialCMData s I Q W₀) (χ : GK L →* s.R.Dˣ) : Prop :=
  IsLocallyConstant χ ∧
  (∀ (ψ : L →+* ℂ) (x : GK L), RealLift ψ x → χ x = -1) ∧
  χ.comp Q.emb = seedFactor s.f η s.j ∧
  (p ≠ 2 → χ = Tate.finitePart L b.ring (Fintype.card (Rows (D.JAny × Fin n) O))) ∧
  (p = 2 → χ = realQuadratic b)

omit [NumberField M] in
theorem prescribed_multiplier (r : Centered A₀ b₁) (hy : Y.Standard)
    (he : p ≠ 2 → Even (Fintype.card (Rows (D.JAny × Fin n) O))) :
    ∃ χ, PrescribedMultiplier b₁ χ := by
  by_cases hp : p = 2
  · refine ⟨realQuadratic b₁,?_,?_,?_,fun h ↦ (h hp).elim,fun _ ↦ rfl⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
        (Q.quadratic_lc b₁.first.degree) g] with y h
      exact congrArg (Units.map (Int.castRingHom s.R.D).toMonoidHom) h
    · intro ψ x hx
      apply Units.ext
      change Int.castRingHom s.R.D (Q.quadratic b₁.first.degree x).val = (-1 : s.R.D)
      rw [Q.negative b₁.first.degree b₁.first.nonreal hx]
      change Int.castRingHom s.R.D (-1) = _
      rw [map_neg,map_one]
    rw [(r.dyadic_formula hy hp).1]
    ext g : 1
    have hm : Q.emb g ∈ (Q.quadratic b₁.first.degree).ker := by
      rw [Q.quadratic_kernel b₁.first.degree]
      exact ⟨g,rfl⟩
    change Units.map (Int.castRingHom s.R.D).toMonoidHom
      (Q.quadratic b₁.first.degree (Q.emb g)) = 1
    rw [MonoidHom.mem_ker.mp hm,map_one]
  let m := Fintype.card (Rows (D.JAny × Fin n) O)
  refine ⟨Tate.finitePart L b₁.ring m,?_,?_,?_,fun _ ↦ rfl,fun h ↦ (hp h).elim⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (Tate.is_lc L b₁.ring) g] with y h
    exact congrArg (fun z : s.R.Dˣ ↦ z ^ ((1 : ℤ)-m)) h
  · intro ψ x hx
    change Tate.teich L b₁.ring x ^ ((1 : ℤ)-m) = -1
    rw [teich_at_real b₁.ring hp hx,odd_signed_power (he hp)]
  rw [b₁.first.finite_multiplier hy hp b₁.ring]
  ext g : 1
  exact congrArg (fun z : s.R.Dˣ ↦ z ^ ((1 : ℤ)-m)) (teich_restrict Q b₁.ring g)


end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end
end


-- Extended755.E267
section


/-! # The odd and dyadic initial classes with their actual smooth local factors -/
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
def SmoothInitialFor (W : Published.CuspidalData.{u}) : Prop :=
  ∃ (E : ArtinInputs.{u}) (D : DefiniteCatalogue.{u}),
    let X := W.packets.spectrum.catalogue
    InitialAt (X.intrinsic E) (X.table E) D ∧
      SmoothStarts (X.intrinsic E).data (X.table E) (original W E) D

theorem SmoothInitialFor.forget {W : Published.CuspidalData.{u}}
    (h : SmoothInitialFor W) : ClassStartsOnOneSpectrum.{u} := by
  obtain ⟨E,D,h₀,_⟩ := h
  exact InitialFor.forget (W:=W.packets.spectrum) ⟨E,D,h₀⟩

theorem initial_cusps_with_the_smooth_steinberg_twists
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
    SmoothInitialFor W := by
  obtain ⟨E,D,h⟩ := SameSpectrum.class_starts_from_the_normalized_bruhat_filtration
    W E₁ U iC m₁ B Φ hΦ hP hS hL hr A S T₀ g c' a₀ r e M
  exact ⟨E,D,h,smooth_starts h.2.2.2.2 (original_detection W E hL)⟩

end BUFM.PositiveBG.SameSpectrum
end
end


-- Extended755.E275
section



/-! # Field avoidance and all initial comparisons in both cases -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SameSpectrum
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 550000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM
open SinglePlace.BaseChange Primes.Marking.Ambient.Projection
structure InitialCusps (X : Satake.Cuspidal.Classes.{u}) (W : X.WeilTable) (H : SmoothFactors X)
    (D : DefiniteCatalogue.{u}) : Prop where
  odd : ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}) (A : Avoidance.AlgebraicField F),
        FiniteDimensional F A → ∀ bad : Set ℕ, bad.Finite →
          ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ bad) ∧
            InitialCusp q X W H D Y A
  dyadic : ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ (Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1})
        (A : Avoidance.AlgebraicField Z.E),
        FiniteDimensional Z.E A → ∀ bad : Set ℕ, bad.Finite →
          ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ bad) ∧
            InitialCusp q X W H D Y A


theorem keep_all_comparisons {X : Satake.Cuspidal.Classes.{u}} {W : X.WeilTable}
    {H : SmoothFactors X} {D : DefiniteCatalogue.{u}}
    (h : SmoothStarts X W H D) (R : Arithmetic.{u}) : InitialCusps X W H D := by
  constructor
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y A hA bad hb
    obtain ⟨q,hq,z⟩ := h.odd p n hp hn F hF hf φ c hc U V P Y A hA bad hb
    exact ⟨q,hq,z.with_cosets (odd_standard hp Y) R⟩
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y A hA bad hb
  obtain ⟨q,hq,z⟩ := h.dyadic p n hp hn F hF hf φ c hc U V P Z hi hr Y A hA bad hb
  exact ⟨q,hq,z.with_cosets (two_standard hp Y) R⟩

end BUFM.PositiveBG.SameSpectrum
end
end


-- Extended755.E280
section




/-! # The actual involution and the full paired residual representation -/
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

omit [NumberField M] [NumberField N] in
theorem actual_involution (b : PotentialCMData s I Q W₀) (hc : RealLift φ c) :
    ∃ (x : GK L) (ψ : L →+* ℂ) (τ : GK N ≃* GK N),
      RealLift ψ x ∧ W₀.emb x = c ∧ (∀ g, τ g = s.σ g) ∧
      SplitOver Q.emb τ (MonoidHom.id (GK L)) (Q.quadratic b.first.degree) x := by
  obtain ⟨x,ψ,hx,he⟩ := W₀.choose_lift hc b.real
  have ht (g : GK N) : Q.emb (s.σ g) * x = x * Q.emb g := by
    apply W₀.injective
    rw [map_mul,map_mul,he,← b.first.right,s.action,← b.first.right]
    change c * D.j (s.j g) * c⁻¹ * c = _
    rw [inv_mul_cancel_right]
  have hi (g : GK N) : s.σ (s.σ g) = g := by
    apply Q.injective
    apply mul_right_cancel (b := x)
    rw [ht]
    have h := congrArg (fun z ↦ x * z * x) (ht g)
    simp only [mul_assoc,hx.square,mul_one] at h
    rw [h,← mul_assoc,hx.square,one_mul]
  let τ : GK N ≃* GK N := ⟨⟨s.σ,s.σ,hi,hi⟩,map_mul s.σ⟩
  refine ⟨x,ψ,τ,hx,he,fun _ ↦ rfl,Q.injective,
    Q.negative b.first.degree b.first.nonreal hx,hx.square,?_,?_⟩
  · intro g
    change Q.emb (s.σ g) = x * Q.emb g * x⁻¹
    rw [← ht,mul_inv_cancel_right]
  intro y hy
  rw [Q.quadratic_kernel b.first.degree] at hy
  exact hy


end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end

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

/-- The prescribed residual representation on the whole real Galois
group. Its specification only uses the initial paired model, the
chosen embedding and the coefficient map on residue fields. -/
def PairedReduction (s : AuxiliaryCM Y N) (Q : FieldView L N) (x : GK L)
    (t : GK L →* Target (Rows (D.JAny × Fin n) O) (ResidueField s.R.D)) : Prop :=
  t x = reflection exchangeUnit ∧
  ∀ g : GK N,
    (t (Q.emb g)).tag = (Units.map s.f.toMonoidHom (reducedFactor η s.j g),1) ∧
    (t (Q.emb g)).mat.val = s.f.mapMatrix
      (reductionOf (matrix O (D.modelAny P) (D.conjugate c) η) (s.j g))

omit [NumberField M] [NumberField N] [NumberField L] [Algebra F L] [Algebra M N] in
theorem polarized_reduction {x : GK L} {τ : GK N ≃* GK N} {δ : GK L →* ℤˣ}
    (S : SplitOver Q.emb τ (MonoidHom.id (GK L)) δ x)
    {t : GK L →* Target (Rows (D.JAny × Fin n) O) s.R.D}
    (ht : t.comp Q.emb = inclusion s.r (seedFactor s.f η s.j)) (hx : t x = reflection s.q) :
    let t₀ := (coefficients (residue s.R.D)).comp t
    PairedReduction s Q x t₀ ∧ ∀ t', PairedReduction s Q x t' → t' = t₀ := by
  let t₀ := (coefficients (residue s.R.D)).comp t
  have h₀ : PairedReduction s Q x t₀ := by
    constructor
    · change coefficients (residue s.R.D) (t x) = _
      rw [hx]
      apply Point.ext
      · change (Units.map (residue s.R.D).toMonoidHom 1,(-1 : ℤˣ)) = (1,-1)
        rw [map_one]
      apply Units.ext
      change (residue s.R.D).mapMatrix s.q.val = Pattern.perm PairedModel.flip
      rw [s.match_at_origin.form]
      ext i j
      simp [Pattern.perm]
    intro g
    have h : t (Q.emb g) = inclusion s.r (seedFactor s.f η s.j) g := DFunLike.congr_fun ht g
    dsimp only [t₀,MonoidHom.comp_apply]
    rw [h]
    refine ⟨?_,s.match_at_origin.pass g⟩
    refine Prod.ext ?_ rfl
    apply Units.ext
    exact (tameCharacter.scalar s.f (reducedFactor η s.j) g).symm
  refine ⟨h₀,fun t' ht' ↦ split_ext S ?_ (ht'.1.trans h₀.1.symm)⟩
  intro g
  exact Point.ext ((ht'.2 g).1.trans (h₀.2 g).1.symm)
    (Units.ext ((ht'.2 g).2.trans (h₀.2 g).2.symm))


end BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM
end
end
