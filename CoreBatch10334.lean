import CoreBatch10272
import CoreBatch10321
import CoreBatch10323
import CoreBatch10280
import CoreBatch10316
import CoreBatch10281
import CoreBatch10330
import CoreBatch10306


-- Positive.ArtinUniformizer
section


/-! # The uniformizer determined by an arithmetic Frobenius lift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Primes.Marking.Ambient.Projection Topology
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

open Primes Reduction
namespace LocalWeil
variable {z : Frobenius K} (b : Primes.Pair z)

variable {A : ReciprocitySystem.{u}} (D : ArtinMap A z)

theorem change_uniformizer : ∃ x : (panel z.v).Oˣ,
    D.toUnits (lifted b) = (withUnit (panel z.v) x).uniformizer⁻¹ := by
  let t := (panel z.v).uniformizer
  obtain ⟨x,hx⟩ := unit_of_zero (panelVal z.v) (t⁻¹ * (D.toUnits (lifted b))⁻¹) (by
    unfold t
    rw [(panelVal z.v).mul,(panelVal z.v).inverse,(panelVal z.v).inverse,
      (panelVal z.v).uniformizer,D.on_lift]
    decide)
  have he : (withUnit (panel z.v) x).uniformizer = t * (panel z.v).unitEmbed x :=
    Units.ext rfl
  refine ⟨x,?_⟩
  rw [he,hx,mul_inv_cancel_left,inv_inv]

open Control.Panel
namespace Reciprocity
variable (R : Reciprocity A)

def multiple : (panel z.v).Oˣ := (change_uniformizer b (R.atFrob z)).choose

theorem at_lifted :
    (R.atFrob z).toUnits (lifted b) = (withUnit (panel z.v) (R.multiple b)).uniformizer⁻¹ :=
  (change_uniformizer b (R.atFrob z)).choose_spec

def choices {p : ℕ} {J : Type u} (Z : MarkedSet p J) [NumberField Z.K] (k : J) :
    (panels Z k).Oˣ := R.multiple (Z.b k)

end Reciprocity

end LocalWeil

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.JointCentered
section



/-! # Both branches with the centered automorphic representations -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization

def OddCentered (A₀ : Spectra.{u}) (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}), CenteredObligation A₀ E Y

def DyadicCentered (A₀ : Spectra.{u}) (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        CenteredObligation A₀ E Y

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (A : SymplecticSpecialization A₀) (B : DyadicTraceFibres A₀)
    (G : OddCentered A₀ E) (H : DyadicCentered A₀ E)

include L T C A B G H

theorem torsion_of_centered : Torsion.{u,u} := by
  apply torsion_of_systems E L T A₀ C A B
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
    exact centered_obligation A₀ E hn hc hf C (G p n hp hn F hF hf φ c hc U V P Y)
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y
  exact centered_obligation A₀ E hn hc hf C (H p n hp hn F hF hf φ c hc U V P Z hi hr Y)

theorem away_of_centered : Unramified.{u,u} :=
  away (torsion_of_centered E L T A₀ C A B G H)

end BUFM.PositiveBG

end
end


-- Positive.CenteredJacquet
section




/-! # Power torsion and Jacquet calculations on the selected fields -/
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
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

set_option maxHeartbeats 8000000

def Centered.AtJacquet {b₁ : PotentialCMData s I Q W₀} (r : Centered A₀ b₁)
    (E : Arithmetic.{u}) (L₀ : LocalLaws.{u}) (a : s.Prescriptions I Q W₀ C)
    (H₀ : OpenNormalSubgroup (GK N)) : Prop :=
  ∀ (A : Type u) [Field A] [NumberField A] [Algebra L A]
    [Algebra F A] [IsScalarTower F L A] (R : FieldView L A)
    (K : Type u) [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    (V' : FieldView A K) (Z : FieldView N K) {T : Type u} [Fintype T]
    (X : Catalogue (atField A a.d) T) (e : Selected a R V' Z X)
    {b j : ℕ} {U₀ : OpenNormalSubgroup (GK L)},
    (∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup) →
    ∀ ho : Outcome a.B U₀ a.d p a.threshold (Requirements.copies (D.JAny × Fin n) O) j b b₁.l R,
    BUFM.Control.sizeBound p j (Fintype.card (Rows (D.JAny × Fin n) O)) ≤ b →
    ∀ (hc : CharacterBounds N p b) (H : Primes.Ground X p (result Y e.base))
      (w : e.LocalData H b b₁.l) (f : w.FramesAt b₁.ring),
      (w.atSystem E f hc).WithJacquet E (w.central_weights E r f hc)
        (w.all_scalars E r f hc L₀ ho.toSpecification)

def Centered.Jacquet {b₁ : PotentialCMData s I Q W₀}
    (r : Centered A₀ b₁) (E : Arithmetic.{u}) (L₀ : LocalLaws.{u}) : Prop :=
  ∀ (C : s.Control) (a : s.Prescriptions I Q W₀ C) (H : OpenNormalSubgroup (GK N)),
    ∃ V : OpenNormalSubgroup (GK N), V.toSubgroup ≤ H.toSubgroup ∧ r.AtJacquet E L₀ a V


omit [NumberField M] in
theorem Centered.Jacquet.packets {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {L₀ : LocalLaws.{u}} (h : r.Jacquet E L₀) : r.Packets E := by
  intro C a H
  obtain ⟨V,hV,hp⟩ := h C a H
  refine ⟨V,hV,?_⟩
  intro A _ _ _ _ _ R K _ _ _ _ _ _ _ _ V' Z T _ X e b j U₀ hu hd hs hc H₁ w f
  exact FieldLevel.WithJacquet.weights _ (w.compared E f hc L₀ hd.toSpecification)
    (hp A R K V' Z X e hu hd hs hc H₁ w f)

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CenteredMatrices
section



/-! # Matrix levels on the selected fields -/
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
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

set_option maxHeartbeats 8000000

def Centered.AtMatrices {b₁ : PotentialCMData s I Q W₀} (r : Centered A₀ b₁)
    (E : Arithmetic.{u}) (L₀ : LocalLaws.{u}) (a : s.Prescriptions I Q W₀ C)
    (H₀ : OpenNormalSubgroup (GK N)) : Prop :=
  ∀ (A : Type u) [Field A] [NumberField A] [Algebra L A]
    [Algebra F A] [IsScalarTower F L A] (R : FieldView L A)
    (K : Type u) [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    (V' : FieldView A K) (Z : FieldView N K) {T : Type u} [Fintype T]
    (X : Catalogue (atField A a.d) T) (e : Selected a R V' Z X)
    {b j : ℕ} {U₀ : OpenNormalSubgroup (GK L)},
    (∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup) →
    ∀ ho : Outcome a.B U₀ a.d p a.threshold (Requirements.copies (D.JAny × Fin n) O) j b b₁.l R,
    BUFM.Control.sizeBound p j (Fintype.card (Rows (D.JAny × Fin n) O)) ≤ b →
    ∀ (hc : CharacterBounds N p b) (H : Primes.Ground X p (result Y e.base))
      (w : e.LocalData H b b₁.l) (f : w.FramesAt b₁.ring),
      (w.atSystem E f hc).WithMatrices E (w.central_weights E r f hc)
        (w.all_scalars E r f hc L₀ ho.toSpecification)

def Centered.Matrices {b₁ : PotentialCMData s I Q W₀}
    (r : Centered A₀ b₁) (E : Arithmetic.{u}) (L₀ : LocalLaws.{u}) : Prop :=
  ∀ (C : s.Control) (a : s.Prescriptions I Q W₀ C) (H : OpenNormalSubgroup (GK N)),
    ∃ V : OpenNormalSubgroup (GK N), V.toSubgroup ≤ H.toSubgroup ∧ r.AtMatrices E L₀ a V


omit [NumberField M] in
theorem Centered.Matrices.jacquet {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {L₀ : LocalLaws.{u}} (h : r.Matrices E L₀) : r.Jacquet E L₀ := by
  intro C a H
  obtain ⟨V,hV,hp⟩ := h C a H
  refine ⟨V,hV,?_⟩
  intro A _ _ _ _ _ R K _ _ _ _ _ _ _ _ V' Z T _ X e b j U₀ hu hd hs hc H₁ w f
  exact FieldLevel.WithMatrices.jacquet _ (hp A R K V' Z X e hu hd hs hc H₁ w f)

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.PacketObligation
section



/-! # Spectral data required over the final CM field -/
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
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})
def PacketObligation (Y : D.LaunchAny P J c η O) : Prop :=
  ∀ {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] [Algebra M N] {s : AuxiliaryCM Y N}
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    (b : PotentialCMData s I Q W₀)
    (r : Centered A₀ b), r.Packets E₀


omit [NumberField M] in
theorem PacketObligation.centered (h : PacketObligation A₀ E₀ Y) :
    CenteredObligation A₀ E₀ Y := by
  intro L N _ _ _ _ _ _ _ s I Q W₀ b r
  exact Centered.Packets.levels E₀ (h b r)

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.JacquetObligation
section



/-! # Jacquet data before the spectral reduction -/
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
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u}) (L₀ : LocalLaws.{u})
def JacquetObligation (Y : D.LaunchAny P J c η O) : Prop :=
  ∀ {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] [Algebra M N] {s : AuxiliaryCM Y N}
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    (b : PotentialCMData s I Q W₀)
    (r : Centered A₀ b), r.Jacquet E₀ L₀


omit [NumberField M] in
theorem JacquetObligation.packets (h : JacquetObligation A₀ E₀ L₀ Y) :
    PacketObligation A₀ E₀ Y := by
  intro L N _ _ _ _ _ _ _ s I Q W₀ b r
  exact Centered.Jacquet.packets E₀ (h b r)

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.MatrixObligation
section



/-! # The matrix-level input for a centered spectrum -/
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
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u}) (L₀ : LocalLaws.{u})
def MatrixObligation (Y : D.LaunchAny P J c η O) : Prop :=
  ∀ {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] [Algebra M N] {s : AuxiliaryCM Y N}
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    (b : PotentialCMData s I Q W₀)
    (r : Centered A₀ b), r.Matrices E₀ L₀


omit [NumberField M] in
theorem MatrixObligation.jacquet (h : MatrixObligation A₀ E₀ L₀ Y) :
    JacquetObligation A₀ E₀ L₀ Y := by
  intro L N _ _ _ _ _ _ _ s I Q W₀ b r
  exact Centered.Matrices.jacquet E₀ (h b r)

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ProjectorObservation
section



/-! # Constructing the normalized observations for every Hecke character -/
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
    {M : Type u} [Field M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
namespace AuxiliaryCM
open Completions SinglePlace Requirements
namespace Realization
variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
    [Algebra H K] {Q' : FieldView H K} {x' : GK H}
open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
set_option synthInstance.maxHeartbeats 800000
open OrderedFlag SingleBlock
open AuxiliaryPrime Specialization
variable {A₀ : Spectra.{u}} {Λ : CoefficientTheory.{u}} {U₀ : Parameters.{u}}
    {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
    {D' : Dwork.Numbers} {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ℓ : ℕ} [Fact ℓ.Prime] {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D]
    {κ : ℤ_[ℓ] →+* V₁.D} {j : FractionRing V₁.D →+* E}
    {r : GK K →* GL (Rows (D.JAny × Fin n) O) V₁.D}
    {t : GK K → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {J₀ : GL (Rows (D.JAny × Fin n) O) (ResidueField k)}

open SinglePlace.MoveLattice

theorem observe_projectors (h : ParameterLaws U₀ Λ A₀) (hc : U₀.characters) (hp : p = 2)
    (hr : RealBase H) (hi : Nonreal K) (hd : Module.finrank H K = 2)
    (ha : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Λ.automorphic κ j r ((D'.m : ℤ)-2))
    (w : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      PairedProjectors p U₀ Q' x' t J₀ e₀ ζ κ j r) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    ObservationsAt A₀ Y Q' x' t J₀ e₀ ζ ℓ (scalarExtension j r) := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  cases w with
  | @pair Ω _ _ _ i ξ hξ z hz ht family =>
    obtain ⟨π,hπ,hl⟩ := h.recognize Q' hr hi hd ha ht
    refine ⟨Ω,inferInstance,inferInstance,inferInstance,ξ,hξ,?_⟩
    intro σ hσ C
    obtain ⟨Z⟩ := family σ hσ
    obtain ⟨A⟩ := hc Z.coefficients Z.adic C.prime.ne_zero C.infinity
    rw [← C.same_indices hξ hz] at hπ
    obtain ⟨R,B,hB⟩ := Z.packet h C A hπ hl
    haveI : CharP (ResidueField A.B.D) 2 :=
      hp ▸ (inferInstance : CharP (ResidueField A.B.D) p)
    exact .fibre (κ := A.f.comp Z.κ) (i := (ResidueField.map A.f).comp Z.f)
      (ν := (Units.map A.f.toMonoidHom).comp Z.ν)
      (fun g ↦ MoveLattice.reduction A.f (Z.reduced g)) (MoveLattice.reduction A.f Z.matrix)
      (symmetric A.f Z.symmetric) (pairing A.f Z.equation) B hB

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.AdicOverring
section


/-! # Continuity for every finite extension of the coefficient DVR -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open Avoidance IsDiscreteValuationRing
namespace RayAvatar
variable {W : Curves.Valuation.{u} p} [CharZero W.D] {d : FractionRing W.D →+* E}

variable [TopologicalSpace E] [T2Space E]

omit [IsAlgClosed E] [T2Space E] in
theorem continuous_extension (C : AdicField i) (hC : SmallBalls C)
    (κ₁ : ℤ_[p] →+* W.D) (h : d.comp ((inc W).comp κ₁) = i) : AdicMap d := by
  subst i
  intro U hU x hx
  obtain ⟨n,hn⟩ := hC U hU _ hx
  have hp : (p : W.D)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨π,hπ⟩ := exists_irreducible W.D
  obtain ⟨m,u,hu⟩ := eq_unit_mul_pow_irreducible hp hπ
  refine ⟨m,fun y hy ↦ hn _ ?_⟩
  rw [truncate,Ideal.Quotient.eq,hπ.maximalIdeal_eq,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hy
  have hs : (p : W.D)^n ∣ y-x := by
    rw [hu]
    exact (mul_dvd_mul (isUnit_iff_dvd_one.mp u.isUnit) (dvd_refl (π ^ m))).trans (by simpa using hy)
  obtain ⟨z,hz⟩ := hs
  rw [← map_sub,← map_sub,hz,map_mul,map_mul,map_pow,map_natCast,map_pow,map_natCast,map_mul]
  exact mul_le_of_le_one_right zero_le' (C.bound z)

end RayAvatar
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FiniteValueOverring
section


/-! # A coefficient ring containing any prescribed finite set in its fraction field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open Avoidance IsDiscreteValuationRing
namespace RayAvatar
variable {W : Curves.Valuation.{u} p} [CharZero W.D] {d : FractionRing W.D →+* E}

variable [TopologicalSpace E] [T2Space E]

theorem contain (X : FiniteExtensions.{u} p)
    (h : AlgebraicComparison (b.comp ((inc V).comp κ)) j) {S : Set Ω} (hs : S.Finite) :
    ∃ (W : Curves.Valuation.{u} p) (_ : CharZero W.D)
      (f : V.D →+* W.D) (_ : IsLocalHom f) (d : FractionRing W.D →+* E),
      (∀ x, d (inc W (f x)) = b (inc V x)) ∧ AdicMap d ∧ S ⊆ Set.range (j.comp d) := by
  obtain ⟨hj,C,hC⟩ := practical h
  obtain ⟨_,e,he,_⟩ := C.comparison
  let a := RingEquiv.ofBijective j hj
  obtain ⟨W,f,g,hf,hl,hg,hg'⟩ := X V _ (hs.image fun x ↦ e (a.symm x))
  let d := e.symm.toRingHom.comp g
  haveI : CharZero W.D := charZero_of_injective_ringHom (f := f) hf
  have h₀ : ∀ x, d (inc W (f x)) = b (inc V x) := by
    intro x
    change e.symm (((g.comp (inc W)).comp f) x) = _
    rw [hg]
    apply e.injective
    rw [e.apply_symm_apply,he]
    rfl
  refine ⟨W,inferInstance,f,hl,d,h₀,continuous_extension C hC (f.comp κ)
    (RingHom.ext fun x ↦ h₀ (κ x)),?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hg' (Set.mem_image_of_mem _ hx)
  refine ⟨y,?_⟩
  change a (e.symm (g y)) = x
  rw [hy,e.symm_apply_apply,a.apply_symm_apply]

end RayAvatar
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.EmbeddedIntegerBasis
section


/-! # Integral realizations of all embeddings of the number field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open Avoidance IsDiscreteValuationRing
namespace RayAvatar
variable {W : Curves.Valuation.{u} p} [CharZero W.D] {d : FractionRing W.D →+* E}

open NumberField
open scoped NumberField Classical
variable {q m n : ℕ} {a : (K →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals K →* Ωˣ}

def basisValues (K Ω : Type u) [Field K] [NumberField K] [Field Ω] [CharZero Ω] :=
  Set.range fun t : (K →ₐ[ℚ] Ω) × Free.ChooseBasisIndex ℤ (𝓞 K) ↦
    t.1 ((RingOfIntegers.basis K t.2 : 𝓞 K) : K)

omit [IsAlgClosed Ω] in
theorem basis_finite : (basisValues K Ω).Finite := Set.finite_range _

variable {g : FractionRing W.D →+* Ω}

omit [Fact p.Prime] [CharZero W.D] [IsAlgClosed Ω] in
theorem mapped_basis (hb : basisValues K Ω ⊆ Set.range g)
    (φ : K →ₐ[ℚ] Ω) (x : 𝓞 K) : φ (x : K) ∈ g.range := by
  let f := φ.toRingHom.comp (algebraMap (𝓞 K) K)
  let B := RingOfIntegers.basis K
  change f x ∈ _
  rw [← B.sum_repr x,map_sum]
  apply g.range.sum_mem
  intro i _
  rw [map_zsmul,zsmul_eq_mul]
  refine g.range.mul_mem ?_ (hb ⟨(φ,i),rfl⟩)
  exact ⟨_, map_intCast g _⟩

omit [Fact p.Prime] [CharZero W.D] [CharZero Ω] [IsAlgClosed Ω] in
theorem integral_preimage {z : Ω} (h : z ∈ g.range) (hz : IsIntegral ℤ z) :
    ∃ t, g (inc W t) = z := by
  obtain ⟨y,rfl⟩ := h
  letI : Algebra ℤ (FractionRing W.D) := Ring.toIntAlgebra _
  have hy : IsIntegral ℤ y := (isIntegral_algHom_iff g.toIntAlgHom g.injective).mp hz
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hy.tower_top (A := W.D))
  exact ⟨x,congrArg g hx⟩

end RayAvatar
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.EmbeddedPrincipalUnits
section


/-! # Congruences at the embeddings of the integer ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open Avoidance IsDiscreteValuationRing
namespace RayAvatar
variable {W : Curves.Valuation.{u} p} [CharZero W.D] {d : FractionRing W.D →+* E}

open NumberField
open scoped NumberField Classical
variable {q m n : ℕ} {a : (K →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals K →* Ωˣ}

open AtCoefficient
variable {g : FractionRing W.D →+* Ω}

omit [Fact p.Prime] [CharZero W.D] [IsAlgClosed Ω] in
theorem embedded (hb : basisValues K Ω ⊆ Set.range g)
    (φ : K →ₐ[ℚ] Ω) (x : 𝓞 K) : ∃ t, g (inc W t) = φ (x : K) :=
  integral_preimage (mapped_basis hb φ x)
    ((RingOfIntegers.isIntegral_coe x).map φ.toRingHom.toIntAlgHom)

omit [Fact p.Prime] [CharZero W.D] [IsAlgClosed Ω] in
theorem principal_unit (hb : basisValues K Ω ⊆ Set.range g)
    (φ : K →ₐ[ℚ] Ω) {x : 𝓞 K} (hx : (p : 𝓞 K)^(n+1) ∣ x-1) :
    ∃ t : W.Dˣ, g (inc W t.val) = φ (x : K) ∧ coeffMod W.D n t = 1 := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨y,hy⟩ := embedded hb φ z
  let u := (p : W.D)^(n+1)*y+1
  have hu : IsUnit u := by
    rw [← residue_ne_zero_iff_isUnit]
    simp [u,CharP.cast_eq_zero (ResidueField W.D) p]
  refine ⟨hu.unit,?_,?_⟩
  · change g (inc W u) = _
    rw [eq_add_of_sub_eq hz,RingOfIntegers.coe_eq_algebraMap]
    simp only [u,map_add,map_one,map_mul,map_pow,map_natCast,hy]
  apply Units.ext
  change truncate W.D n u = 1
  rw [← map_one (truncate W.D n),truncate,Ideal.Quotient.eq]
  have hp : (p : W.D) ∈ maximalIdeal W.D := by
    rw [← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero]
  simp only [u,add_sub_cancel_right,pow_succ,mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp _)

end RayAvatar
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RayMonomialValues
section


/-! # Integral monomials on a principal ray including negative exponents -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open Avoidance IsDiscreteValuationRing
namespace RayAvatar
variable {W : Curves.Valuation.{u} p} [CharZero W.D] {d : FractionRing W.D →+* E}

open NumberField
open scoped NumberField Classical
variable {q m n : ℕ} {a : (K →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals K →* Ωˣ}

open AtCoefficient
variable {g : FractionRing W.D →+* Ω}

omit [Fact p.Prime] [CharZero W.D] [IsAlgClosed Ω] in
theorem principal_fraction (hb : basisValues K Ω ⊆ Set.range g)
    (φ : K →ₐ[ℚ] Ω) {x : Kˣ} (hx : InRay (p^(n+1)) x) :
    ∃ t : W.Dˣ, g (inc W t.val) = φ x.val ∧ coeffMod W.D n t = 1 := by
  obtain ⟨u,v,_,_,hu,hv,he⟩ := hx
  rw [Nat.cast_pow] at hu hv
  obtain ⟨s,hs,hs'⟩ := principal_unit hb φ hu
  obtain ⟨t,ht,ht'⟩ := principal_unit hb φ hv
  refine ⟨s / t,?_,by rw [map_div,hs',ht',div_one]⟩
  have hn : g (inc W t.val) ≠ 0 := (t.isUnit.map (g.comp (inc W))).ne_zero
  apply mul_right_cancel₀ hn
  rw [← map_mul,← map_mul,← Units.val_mul,div_mul_cancel,hs,ht,he,map_mul]

omit [Fact p.Prime] [CharZero W.D] [IsAlgClosed Ω] in
theorem principal_monomial (hb : basisValues K Ω ⊆ Set.range g)
    (a : (K →ₐ[ℚ] Ω) → ℤ) {x : Kˣ} (hx : InRay (p^(n+1)) x) :
    ∃ t : W.Dˣ, Units.map (g.comp (inc W)).toMonoidHom t = monomial a x ∧
      coeffMod W.D n t = 1 := by
  choose t ht ht' using fun φ : K →ₐ[ℚ] Ω ↦ principal_fraction hb φ hx
  refine ⟨∏ φ, (t φ) ^ a φ,?_,?_⟩
  · rw [map_prod,monomial,MonoidHom.finset_prod_apply]
    refine Finset.prod_congr rfl fun φ _ ↦ ?_
    rw [map_zpow]
    exact congrArg (fun z : Ωˣ ↦ z ^ a φ) (Units.ext (ht φ))
  simp only [map_prod,map_zpow,ht',one_zpow,Finset.prod_const_one]

end RayAvatar
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RayValueUnits
section


/-! # A class group exponent turns coefficient field membership into integrality -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open Avoidance IsDiscreteValuationRing
namespace RayAvatar
variable {W : Curves.Valuation.{u} p} [CharZero W.D] {d : FractionRing W.D →+* E}

open NumberField
open scoped NumberField Classical
variable {q m n : ℕ} {a : (K →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals K →* Ωˣ}

open AtCoefficient
variable {g : FractionRing W.D →+* Ω}

omit [Fact p.Prime] [CharZero W.D] [CharZero Ω] [IsAlgClosed Ω] in
theorem root_unit (hn : 0 < n) {z : Ωˣ} (hz : z.val ∈ Set.range g)
    {t : W.Dˣ} (ht : Units.map (g.comp (inc W)).toMonoidHom t = z ^ n) :
    z ∈ (Units.map (g.comp (inc W)).toMonoidHom).range := by
  obtain ⟨y,hy⟩ := hz
  have he : y ^ n = inc W t.val := by
    apply g.injective
    rw [map_pow,hy,← Units.val_pow_eq_pow_val,← ht]
    rfl
  have hi : IsIntegral W.D y := IsIntegral.of_pow hn (he.symm ▸ isIntegral_algebraMap)
  obtain ⟨s,hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have h : s ^ n = t.val := by
    apply IsFractionRing.injective W.D (FractionRing W.D)
    rw [map_pow,hs,he]
  have hu : IsUnit s := isUnit_iff_dvd_one.mpr
    ((dvd_pow_self s hn.ne').trans (by rw [h]; exact isUnit_iff_dvd_one.mp t.isUnit))
  exact ⟨hu.unit,Units.ext ((congrArg g hs).trans hy)⟩

omit [Fact p.Prime] [CharZero W.D] [IsAlgClosed Ω] in
theorem unit_value (hb : basisValues K Ω ⊆ Set.range g) (hp : p ∣ q)
    (hq : q ≠ 0) (h : InfinityType q a ψ) (I : Dwork.Hecke.away K q)
    (hI : (ψ I.val).val ∈ Set.range g) :
    ψ I.val ∈ (Units.map (g.comp (inc W)).toMonoidHom).range := by
  obtain ⟨x,hx,he⟩ := ray_power I.property
  obtain ⟨t,ht,_⟩ := principal_monomial (n := 0) hb a (hx.lower (by simpa using hp))
  rw [← h _ hx,he,map_pow] at ht
  exact root_unit (bound_pos hq) hI ht

end RayAvatar
end SinglePlace
end BUFM.PositiveBG

end
end
