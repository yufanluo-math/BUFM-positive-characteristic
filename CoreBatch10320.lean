import CoreBatch10309
import CoreBatch10307
import CoreBatch10306
import CoreBatch10304
import CoreBatch10285
import CoreBatch10313
import CoreBatch10296
import CoreBatch10311
import CoreBatch10292
import CoreBatch00755
import CoreBatch10270


-- Positive.ExplicitRealPencil
section





/-! # The local formulas for the real family without an abstract ordinarity predicate -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (Z : LinePaths π m) [CharZero V.D]
def Specializations : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [Algebra K F] (Y : FieldView K F),
    RealBase F → ∀ (a : F) (ha : a^m ≠ 1),
    OddBoundary m p a (S.avatar Z Y a ha) ∧
    ((∀ w : Place F, Primes.below w = p → Small w a 1) →
      OrdinaryExponents S.embed (S.avatar Z Y a ha))
end Sheaf

inductive OrdinaryActions (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (S : Sheaf π ι V) (S' : Sheaf π ι W)
    (full : Full π S.bar S.matrix S'.bar S'.matrix) {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    {a : (Sheaf.world V)ˣ} {b : (Sheaf.world W)ˣ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (h₁ : S.Lefschetz Z hω a) (h₂ : S'.Lefschetz Z hω b) (hl : S'.Specializations Z)

def OrdinaryFamilies : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → OrdinaryActions p ℓ m K ι

theorem OrdinaryFamilies.geometric (h : OrdinaryFamilies.{u})
    (B : SinglePlace.Form.Catalogue.{u}) (D : Induction.InductionSpectrum.{u}) :
    GeometricFamilies (D.real (B.realData D)) := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases h hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv h₁ h₂ ht =>
    refine .sheaves V W hV π hπ Z hZ S S' full hω hu hv h₁ h₂ ?_
    intro F _ _ _ Y hF a ha
    obtain ⟨hb,ho⟩ := ht Y hF a ha
    exact ⟨hb,fun hs ↦ ⟨closed_point S'.κ,Function.bijective_id,ordinary_order.mpr (ho hs)⟩⟩


end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.AmbientRealSystems
section



/-! # The two real sheaves from full correspondences and the local theorems of BLGHT -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


inductive AmbientActions (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (S : Sheaf π ι V) (S' : Sheaf π ι W)
    (full : Full π S.bar S.matrix S'.bar S'.matrix) {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    {a : (Sheaf.world V)ˣ} {b : (Sheaf.world W)ˣ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (M : S.Ambient hω a) (N : S'.Ambient hω b)
    (h₁ : M.good Z) (h₂ : N.good Z) (hl : S'.Specializations Z)

def AmbientFamilies : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → AmbientActions p ℓ m K ι

theorem AmbientFamilies.ordinary (h : AmbientFamilies.{u}) : OrdinaryFamilies.{u} := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases h hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv M N h₁ h₂ ht =>
    exact .sheaves V W hV π hπ Z hZ S S' full hω hu hv
      (M.lefschetz Z hu h₁) (N.lefschetz Z hv h₂) ht

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RealOrdinaryAtZero
section




/-! # Crystalline and ordinary specializations of the real pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

namespace Sheaf
variable [CharZero V.D]

/-- The two assertions in BLGHT, Lemma 5.3(2) and (3), have different
reduction conditions. The character formula is required on open units. -/
def LocalSpecializations (S : Sheaf π ι V) (Z : LinePaths π m)
    (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [Algebra K F] (Y : FieldView K F),
    RealBase F → ∀ (a : F) (ha : a^m ≠ 1),
    OddBoundary m p a (S.avatar Z Y a ha) ∧
    ((∀ w : atPrime F p, Nonempty (GoodPencil.ReductionAt w.val a m)) →
      rationalComparison B S.κ (fun g ↦ (S.specialized Z Y a ha g).val)) ∧
    (m ∣ p-1 → (∀ w : Place F, Primes.below w = p → Small w a 1) →
      OnOpenUnits A S.embed (S.avatar Z Y a ha))

variable {S : Sheaf π ι V}

omit [NumberField K] in
theorem LocalSpecializations.all_units [NeZero m] (h : S.LocalSpecializations Z B A)
    (hA : CyclotomicNorm A) (hB : CrystallineOrdinary B A) (hd : m ∣ p-1) :
    S.Specializations Z := by
  intro F _ _ _ Y hr x hx
  obtain ⟨h₀,h₁,h₂⟩ := h Y hr x hx
  refine ⟨h₀,fun hs ↦ (units_iff hA).mp ?_⟩
  have hc : ∀ v : atPrime F p, Nonempty (GoodPencil.ReductionAt v.val x m) := by
    intro v
    obtain ⟨t,_⟩ := GoodPencil.at_zero (hs v.val (GoodPencil.at_coefficient v))
      (GoodPencil.degree_unit hd v)
    exact ⟨t⟩
  exact hB S.κ _ (S.levels Z Y x hx) (h₁ hc) (h₂ hd hs)

end Sheaf

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.CrystallineRealPencil
section


/-! # The real system with separate local inputs for good reduction and ordinarity -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

inductive Realizations (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (S : Sheaf π ι V) (S' : Sheaf π ι W)
    (full : Full π S.bar S.matrix S'.bar S'.matrix) {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    {a : (Sheaf.world V)ˣ} {b : (Sheaf.world W)ˣ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (M : S.Ambient hω a) (N : S'.Ambient hω b)
    (h₁ : M.good Z) (h₂ : N.good Z) (hl : S'.LocalSpecializations Z B A)

def CrystallineFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → Realizations B A p ℓ m K ι

theorem CrystallineFamilies.ambient (e : CrystallineFamilies B A)
    (hA : CyclotomicNorm A) (hB : CrystallineOrdinary B A) : AmbientFamilies.{u} := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases e hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv M N h₁ h₂ ht =>
    exact .sheaves V W hV π hπ Z hZ S S' full hω hu hv M N h₁ h₂
      (ht.all_units hA hB ha)

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.GeometricRealPencil
section



/-! # Applying the full fixed point comparison in both odd residue characteristics -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

inductive GeometricRealizations (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (S : Sheaf π ι V) (S' : Sheaf π ι W)
    (full : Full π S.bar S.matrix S'.bar S'.matrix) {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    {a : (Sheaf.world V)ˣ} {b : (Sheaf.world W)ˣ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (M : S.Ambient hω a) (N : S'.Ambient hω b)
    (h₁ : M.allDegrees Z) (h₂ : N.allDegrees Z) (hl : S'.LocalSpecializations Z B A)

def GradedFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → GeometricRealizations B A p ℓ m K ι

theorem GradedFamilies.crystalline (e : GradedFamilies B A) : CrystallineFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases e hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv M N h₁ h₂ ht =>
    have ho := im.out.odd_of_ne_two (by omega)
    exact .sheaves V W hV π hπ Z hZ S S' full hω hu hv M N
      (M.good_reduction Z hm ho h₁) (N.good_reduction Z hm ho h₂) ht

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RealCharacterCoordinates
section





/-! # A character component of the untwisted middle cohomology and its descent -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open Middle Control.Adeles.Pieces Dwork.DualPair.Integral
open Sheaf
open scoped Classical
variable [NeZero m] {S : Untwisted π ι V m}
    {ω : AlgebraicClosure K} {u : (world V)ˣ} {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}

/-- A basis of one diagonal character summand. Transport either
preserves this character or sends it to the opposite one by reversal.
The matrix of the real projector is not part of these data. -/
structure CharacterSpace (S : Untwisted π ι V m)
    (hω : IsPrimitiveRoot ω m) (hu : IsPrimitiveRoot u m) where
  C : Mirror.Stalk m (AlgebraicClosure K) (world V)
  r : Γ →* Matrix C.W C.W (world V)
  j : (ι → world V) ≃ₗ[world V] Diamond.weight (linear C.ρ) (Mirror.character (Fintype.card ι) hω hu)
  commutes : ∀ g, r g * C.J = C.J * r g
  transport : ∀ g,
    r g * Reversal.column j = Reversal.column j * (toWorld V).mapMatrix (S.r g).val ∨
    r g * Reversal.column j = C.J * (Reversal.column j * (toWorld V).mapMatrix (S.r g).val)

namespace CharacterSpace
variable (M : CharacterSpace S hω hu) (hm : Odd m) (hn : Even (Fintype.card ι))
    (hd : Fintype.card ι + 1 < m)

def reversal :
    Reversal M.C.ρ (Mirror.character (Fintype.card ι) hω hu) where
  J := M.C.J
  square := M.C.inv
  flip g := ⟨_,M.C.flip g,Mirror.character_rev hω hu g⟩
  distinct := Mirror.distinct (by
    obtain ⟨a,ha⟩ := hm
    obtain ⟨b,hb⟩ := hn
    omega) hω hu

theorem projected :
    M.C.projector hω u (Fintype.card ι) = (M.reversal hm hn hd).idempotent :=
  (M.reversal hm hn hd).real_sum (Mirror.evaluation hω hu)

variable [CharZero V.D]

def coordinates :
    Frame (M.C.projector hω u (Fintype.card ι)) ι where
  U := ((M.reversal hm hn hd).frame M.j).U
  L := ((M.reversal hm hn hd).frame M.j).L
  ul := ((M.reversal hm hn hd).frame M.j).ul.trans (M.projected hm hn hd).symm
  lu := ((M.reversal hm hn hd).frame M.j).lu

theorem unshifted (g : Γ) :
    (M.coordinates hm hn hd).U * (toWorld V).mapMatrix (S.r g).val =
      M.r g * (M.coordinates hm hn hd).U :=
  (M.reversal hm hn hd).in_coordinates M.j _ _ (M.commutes g) (M.transport g)

end CharacterSpace

end Untwisted

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RealProjectorFromOneComponent
section


/-! # The full real projector and the Tate twist from the untwisted component -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open Middle Control.Adeles.Pieces Dwork.DualPair.Integral
open Sheaf
open scoped Classical
variable [NeZero m] {S : Untwisted π ι V m}
    {ω : AlgebraicClosure K} {u : (world V)ˣ} {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}

namespace CharacterSpace
variable [CharZero V.D] (M : CharacterSpace S hω hu) (hc : Continuous π)
    (hm : Odd m) (hn : Even (Fintype.card ι)) (hd : Fintype.card ι + 1 < m)

def ambient : (S.lattice hc hm hn hd).Ambient hω u where
  C := M.C
  r := M.r
  P := M.coordinates hm hn hd
  image g := by
    have e : (toWorld V).mapMatrix (S.twisted g).val =
        (toWorld V) (S.shift g).val • (toWorld V).mapMatrix (S.r g).val :=
      Matrix.map_smul' _ _ _ (map_mul (toWorld V))
    change (M.coordinates hm hn hd).U * (toWorld V).mapMatrix (S.twisted g).val = _
    rw [e,Matrix.mul_smul,M.unshifted hm hn hd,S.shift_value,Units.val_pow_eq_pow_val,map_pow]
    rfl

end CharacterSpace

variable {T : Untwisted π ι W m}

omit [NumberField K] [NeZero m] in
theorem joint (hc : Continuous π) (hm : Odd m) (hn : Even (Fintype.card ι))
    (hd : Fintype.card ι + 1 < m)
    (h : Full π S.reduction S.pairing T.reduction T.pairing) :
    Full π (S.lattice hc hm hn hd).bar (S.lattice hc hm hn hd).matrix
      (T.lattice hc hm hn hd).bar (T.lattice hc hm hn hd).matrix := by
  intro a b
  obtain ⟨g,hg,h₁,h₂⟩ := h a b
  exact ⟨g,hg,(S.geometric hc hm hn hd hg).trans h₁,(T.geometric hc hm hn hd hg).trans h₂⟩

end Untwisted

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.CohomologyBeforeProjection
section


/-! # The cohomology comparisons before projection and Tate twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open Middle Control.Adeles.Pieces Dwork.DualPair.Integral
open Sheaf
open scoped Classical
variable [NeZero m] {S : Untwisted π ι V m}
    {ω : AlgebraicClosure K} {u : (world V)ˣ} {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}

open Mirror GoodPencil RelativeFrobenius
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField

open Hypersurface

variable (M : CharacterSpace S hω hu) (Z : LinePaths π m)

def CharacterSpace.allDegrees : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      AtGood fun z : Frobenius L ↦
        (∀ w, Above w z.v → ∀ g, InertiaAt w g → M.r (Z.path Y x hx g) = 1) ∧
        ∀ h : ReductionAt z.v x m,
          Nonempty (Hypersurface.Fibre m (Primes.norm z.v) (down z h.value)
            (reversed (m:=m)) (M.r (Z.path Y x hx z.φ⁻¹))
            (fun g ↦ M.C.act (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective))
              hω g)))


end Untwisted

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.UntwistedPencilSystems
section


/-! # Real Dwork systems from two untwisted cohomology lattices -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

inductive UntwistedSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (S : Untwisted π ι V m) (S' : Untwisted π ι W m)
    (full : Full π S.reduction S.pairing S'.reduction S'.pairing) {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    {a : (Sheaf.world V)ˣ} {b : (Sheaf.world W)ˣ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (M : S.CharacterSpace hω ha) (N : S'.CharacterSpace hω hb)
    (h₁ : M.allDegrees Z) (h₂ : N.allDegrees Z)
    (hl : ∀ (ho : Odd m) (he : Even (Fintype.card ι)) (hd : Fintype.card ι + 1 < m),
      (S'.lattice hπ ho he hd).LocalSpecializations Z B A)

def UntwistedFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → UntwistedSystems B A p ℓ m K ι

theorem UntwistedFamilies.graded (e : UntwistedFamilies B A) : GradedFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases e hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv M N h₁ h₂ ht =>
    have ho := im.out.odd_of_ne_two (by omega)
    exact .sheaves V W hV π hπ Z hZ (S.lattice hπ ho he hn) (S'.lattice hπ ho he hn)
      (Untwisted.joint hπ ho he hn full) hω hu hv (M.ambient hπ ho he hn) (N.ambient hπ ho he hn)
      h₁ h₂ (ht ho he hn)

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RealBoundaryBeforeTwist
section



/-! # The boundary in the untwisted coefficient field suffices for the real pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open SinglePlace.Middle Polynomial
variable {S : Untwisted π ι V m} {Y : FieldView K L}
    {x : L} {hx : x ^ m ≠ 1}

def initial (S : Untwisted π ι V m) (Z : LinePaths π m) (Y : FieldView K L) (x : L)
    (hx : x ^ m ≠ 1) := (GeneralLinearGroup.map (inc V)).comp (S.r.comp (Z.path Y x hx))

theorem unchanged (hc : Continuous π) (ho : Odd m) (he : Even (Fintype.card ι))
    (hd : Fintype.card ι + 1 < m) (z : Frobenius L) (hv : Primes.below z.v ≠ p)
    (g : inertia z.w) :
    (S.lattice hc ho he hd).avatar Z Y x hx g.val =
      GeneralLinearGroup.map (base V) (S.initial Z Y x hx g.val) := by
  let t := Z.path Y x hx g.val
  have h : S.shift t = 1 := by
    rw [S.shift_value,show π t = Y.emb g.val from Z.square Y x hx g.val,Y.cyclotomic,
      Primes.inertia_law z.frob.1 (below_ne.mp hv) g.property,map_one,one_pow]
  have ht : S.twisted t = S.r t := Units.ext (by
    change (S.shift t).val • (S.r t).val = _
    rw [h,Units.val_one,one_smul])
  change GeneralLinearGroup.map ((base V).comp (inc V)) (S.twisted t) = _
  rw [ht]
  rfl

theorem boundary (hc : Continuous π) (ho : Odd m) (he : Even (Fintype.card ι))
    (hd : Fintype.card ι + 1 < m) (h : OddBoundary m p x (S.initial Z Y x hx)) :
    OddBoundary m p x ((S.lattice hc ho he hd).avatar Z Y x hx) := by
  intro z h₂ hm hv ht
  obtain ⟨g,hg⟩ := h z h₂ hm hv ht
  refine ⟨g,?_⟩
  rw [unchanged hc ho he hd z hv]
  exact extend_polynomial (base V) hg

end Untwisted

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RealPlacewiseComparison
section


/-! # Placewise good reduction, ordinarity and the untwisted boundary for the real pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open SinglePlace.Middle Polynomial
variable {S : Untwisted π ι V m} {Y : FieldView K L}
    {x : L} {hx : x ^ m ≠ 1}

open scoped TensorProduct
open Induction AtCoefficient.Origin Periods Periods.Weil
variable [CharZero V.D]

def normalized (S : Untwisted π ι V m) (Z : LinePaths π m) (Y : FieldView K L) (x : L)
    (hx : x ^ m ≠ 1) := S.twisted.comp (Z.path Y x hx)

def goodAt (S : Untwisted π ι V m) (B : RationalTheory.{u}) (T : GK L →* GL ι V.D)
    (v : atPrime L p) : Prop :=
  letI := (rationalScalar S.κ).toAlgebra
  ∀ (w : RootIdeal L) (hw : Above w v.val),
    let D := B.atPlace v w hw
    let C := FractionRing V.D ⊗[ℚ_[p]] D.R
    let j := (algebraMap (FractionRing V.D) C).comp (inc V)
    ∃ P : GL ι C, ∀ g : decomp w,
      j.mapMatrix (T g.val).val *
        (ScalarExtension.extend (FractionRing V.D) (D.σ g).toAlgHom).toRingHom.mapMatrix P.val = P.val

def ordinaryAt (S : Untwisted π ι V m) (A : ReciprocitySystem.{u}) (T : GK L →* GL ι V.D)
    (v : PointAt L p) : Prop :=
  let i := (base V).comp ((inc V).comp S.κ)
  let R := scalarExtension (base V) T
  ∃ F : OrdinaryGrading.Filtered R v, ∃ U : OpenSubgroup (O v.v)ˣ,
    ∀ j, ∀ x ∈ U, ∀ g : inertia v.w, (reciprocity v A).δ g = x →
      (F.χ j (AtCoefficient.incl v.w g)).val = labels v i x (F.exponent j)

/-- BLGHT, Lemma 5.1(2) on the original stalk and Lemma 5.3(2),(3)
on the Tate twist. Each test concerns just the indicated place. -/
def placeLaws (S : Untwisted π ι V m) (Z : LinePaths π m)
    (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [Algebra K F] (Y : FieldView K F),
    RealBase F → ∀ (x : F) (hx : x^m ≠ 1),
    OddBoundary m p x (S.initial Z Y x hx) ∧
    (∀ v : atPrime F p, Nonempty (GoodPencil.ReductionAt v.val x m) →
      S.goodAt B (S.normalized Z Y x hx) v) ∧
    (m ∣ p-1 → ∀ v : PointAt F p, Small v.v x 1 →
      S.ordinaryAt A (S.normalized Z Y x hx) v)

theorem specializations (hc : Continuous π) (ho : Odd m) (he : Even (Fintype.card ι))
    (hd : Fintype.card ι + 1 < m) (hl : S.placeLaws Z B A) :
    (S.lattice hc ho he hd).LocalSpecializations Z B A := by
  intro F _ _ _ Y hr a ha
  obtain ⟨h₀,h₁,h₂⟩ := hl Y hr a ha
  exact ⟨boundary hc ho he hd h₀, fun hg v ↦ h₁ v (hg v),
    fun hm hs v ↦ h₂ hm v (hs v.v v.char)⟩

end Untwisted

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.LocalPencilSystems
section


/-! # Local comparison data on the two raw cohomology lattices -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

inductive LocalSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (S : Untwisted π ι V m) (S' : Untwisted π ι W m)
    (full : Full π S.reduction S.pairing S'.reduction S'.pairing) {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    {a : (Sheaf.world V)ˣ} {b : (Sheaf.world W)ˣ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (M : S.CharacterSpace hω ha) (N : S'.CharacterSpace hω hb)
    (h₁ : M.allDegrees Z) (h₂ : N.allDegrees Z)
    (hl : S'.placeLaws Z B A)

def LocalFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 1 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → LocalSystems B A p ℓ m K ι

theorem LocalFamilies.untwisted (e : LocalFamilies B A) : UntwistedFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases e hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv M N h₁ h₂ ht =>
    exact .sheaves V W hV π hπ Z hZ S S' full hω hu hv M N h₁ h₂
      (fun ho he hd ↦ Untwisted.specializations hπ ho he hd ht)

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.SymmetricRootTrace
section




/-! # Descent of the inverse pair of characters to the real subfield -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

variable {k L : Type u} [Field k] [Field L]

theorem descent_power (i : k →+* L) {x : L} (hx : x ≠ 0) {b : k} (hb : i b = x + x⁻¹)
    (n : ℕ) : ∃ c : k, i c = x^n + (x^n)⁻¹ := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1+1,by rw [map_add,map_one,pow_zero,inv_one]⟩
  | one => exact ⟨b,by rw [pow_one,hb]⟩
  | more n ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨d,hd⟩ := jh
    refine ⟨b*d-a,?_⟩
    rw [map_sub,map_mul,hb,ha,hd,pow_succ x (n+1),pow_succ x n]
    generalize x^n = y
    simp only [mul_inv]
    linear_combination (y + y⁻¹) * mul_inv_cancel₀ hx

theorem descent_root (h : RootTrace m k) (i : k →+* L) {x : L} (hx : x^m = 1) :
    ∃ b : k, i b = x + x⁻¹ := by
  let j := algebraMap L (AlgebraicClosure L)
  letI := (j.comp i).toAlgebra
  let f : AlgebraicClosure k →ₐ[k] AlgebraicClosure L := IsAlgClosed.lift
  obtain ⟨z,hz,c,hc⟩ := h
  have hp := hz.map_of_injective f.injective
  have he : j (i c) = f z + (f z)⁻¹ := by
    change algebraMap k _ c = _
    rw [← f.commutes,hc,map_add,map_inv₀]
  obtain ⟨n,_,hn⟩ := hp.eq_pow_of_pow_eq_one (show (j x)^m = 1 by rw [← map_pow,hx,map_one])
  obtain ⟨b,hb⟩ := descent_power (j.comp i) (hp.ne_zero (NeZero.ne _)) he n
  refine ⟨b,j.injective ?_⟩
  rw [map_add,map_inv₀,← hn]
  exact hb

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end
