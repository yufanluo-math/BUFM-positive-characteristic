import CoreBatch10399
import CoreBatch10398
import CoreBatch10387
import CoreBatch10350
import CoreBatch10377
import CoreBatch10374
import CoreBatch10384
import CoreBatch10390
import CoreBatch10389
import CoreBatch10397


-- Positive.CMFiniteCoefficientTrace
section



/-! # The crystalline input over a finite coefficient field at the auxiliary prime -/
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

open SingleBlock Reduction.Avoidance Dwork.Binary

open AtCoefficient CutAt Crystalline
namespace Potential
variable {B : Form.Catalogue.{u}} {Φ : RationalTheory.{u}}

/-- Crystalline case of BLGGT, Theorem 4.5.1, with the sufficient
rank bound and the criterion in Lemma 1.4.3(1). -/
def FiniteCoefficientTrace (Φ : RationalTheory.{u}) (B : Form.Catalogue.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H E : Type u} [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra H K] [Field E] [CharZero E] [IsAlgClosed E]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
    {W : GK K →* GL ι V.D} {d : ℤ},
    RealBase H → Nonreal K → finrank H K = 2 →
    0 < Fintype.card ι → 2 < p → 2*(Fintype.card ι + 1) ≤ p →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ p) →
    (∀ n, IsLocallyConstant (modLevel W n)) → FiniteRamification W →
    LocalCoefficients κ j →
    OddTate H κ d → TatePairing Q κ W d →
    Simple (LargeResidual.geometric (LargeResidual.restricted W)).range →
    rationalComparison Φ κ (fun g ↦ (W g).val) →
    Regular (j.comp ((inc V).comp κ)) (scalarExtension j W) → LocalLines j W →
    ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
      Extension B Q W C

theorem FiniteCoefficientTrace.apply (A : FiniteCoefficientTrace Φ B) :
    GaloisTraceTheorem Φ.rings B := by
  intro p hp K H E fK nK fH nH t fE zE cE V zV ι fi li Q κ j W d
    hK hi hd hn hp' hl hz hc hr he ho ht hs hφ hreg hlines
  exact A hK hi hd hn hp' hl hz hc hr (local_coefficients κ j he) ho ht hs
    ((to_rational Φ κ _).mp hφ) hreg hlines

end Potential
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OneCMExtension
section





/-! # From a single CM automorphic class and an extension inside the algebraic closure -/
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

open SingleBlock Reduction.Avoidance Dwork.Binary

open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange.Satake.Cuspidal


variable {Y : Intrinsic.{u}} {W : GK K →* GL ι V.D} {C : AlgebraicField K}

/-- A finite Galois CM extension, disjointness, and equality of the first
Frobenius traces of a single regular algebraic polarized cuspidal class. -/
inductive InClosure (Y : Intrinsic.{u}) (W : GK K →* GL ι V.D) (C : AlgebraicField K) : Prop
  | extend (N : AlgebraicField K) [NumberField N] [IsGalois K N]
      (J : N ≃ₐ[ℚ] N) (hj : ActsAsConjugation J) (hz : N ⊓ C = ⊥)
      (e : Closure V.D ≃+* Y.C) (π : ParameterData N ι Y.C)
      (a : (N →ₐ[ℚ] Y.C) → ι → ℤ) (ha : Y.polarized π a)
      (ht : Seed.MatchesAtGood (B:=Y.data.forms) π e (W.comp (FieldView.fromSubfield N).emb))

omit [CharZero V.D] [Fact p.Prime] in
theorem InClosure.extension {H : Type u} [Field H] [NumberField H] [Algebra H K]
    (Q : FieldView H K) (hr : RealBase H) (hi : Nonreal K) (h : InClosure Y W C) :
    Extension Y.data.forms Q W C := by
  cases h with
  | extend N J hj hz e π a ha ht =>
    let Z := FieldView.fromSubfield N
    obtain ⟨A,_,_,_,_,V',P,ha',hd,hs⟩ := Q.cm_square Z hr hi hj
    have hz' : Z.subfield.fieldRange ⊓ C = ⊥ := by
      rw [FieldView.natural_range,hz]
    refine .extend V' Z P ha' hd hs hz' ?_
    intro H _ _ _ Q' h₁ h₂ h₃
    exact ⟨e,π,a,(Y.cm_iff Q' π a).mpr ⟨⟨h₁,h₂,h₃⟩,ha⟩,ht⟩


end Potential
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.PotentialCMInClosure
section


/-! # The single-system potential automorphy input -/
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

open SingleBlock Reduction.Avoidance Dwork.Binary

open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange.Satake.Cuspidal


variable {Y : Intrinsic.{u}} {Φ : RationalTheory.{u}}

/-- Crystalline case of BLGGT, Theorem 4.5.1, with the sufficient
rank bound and the criterion in Lemma 1.4.3(1). -/
def BLGGT (Φ : RationalTheory.{u}) (Y : Intrinsic.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H E : Type u} [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra H K] [Field E] [CharZero E] [IsAlgClosed E]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
    {W : GK K →* GL ι V.D} {d : ℤ},
    RealBase H → Nonreal K → finrank H K = 2 →
    0 < Fintype.card ι → 2 < p → 2*(Fintype.card ι + 1) ≤ p →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ p) →
    (∀ n, IsLocallyConstant (modLevel W n)) → FiniteRamification W →
    LocalCoefficients κ j →
    OddTate H κ d → TatePairing Q κ W d →
    Simple (LargeResidual.geometric (LargeResidual.restricted W)).range →
    rationalComparison Φ κ (fun g ↦ (W g).val) →
    Regular (j.comp ((inc V).comp κ)) (scalarExtension j W) → LocalLines j W →
    ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
      InClosure Y W C

theorem BLGGT.finiteTrace (A : BLGGT Φ Y) : FiniteCoefficientTrace Φ Y.data.forms := by
  intro p hp K H E fK nK fH nH t fE zE cE V zV ι fi li Q κ j W d
    hK hi hd hn hp' hl hz hc hr he ho ht hs hφ hreg hlines C hf hg
  exact (A hK hi hd hn hp' hl hz hc hr he ho ht hs hφ hreg hlines C hf hg).extension Q hK hi

end Potential
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FilteredRealizationWithFiniteCoefficientPeriods
section



/-! # The filtered realization with comparison on each line at finite level -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F] [T1Space F] [IsTopologicalRing F]

structure WithSpanning (κ : ℤ_[p] →+* F) (s : H →* Matrix (Fin n) (Fin n) F)
    (u₁ : I →* H)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (A : I → Matrix (Fin n) (Fin n) F)
    (F₀ : IntermediateField ℚ_[p] (TateFixed.A p)) (d : I →* TateFixed.G p) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  Y : Description κ ν Φ M
  weak : Y.period.forget.WeaklyAdmissible ⊤
  J : Y.SpanningComparison s u₁ B c F₀ d
  inertia : ∀ t z, Y.X.read (Y.X.op (J.restrict t) z) = A t *ᵥ Y.X.read z

def WithSpanning.lines (Z : WithSpanning κ s u₁ B c ν Φ A F₀ d) :
    WithLines κ s u₁ B c ν Φ A F₀ d := by
  letI := Z.scalar
  letI := Z.normal
  exact ⟨Z.M,Z.Y,Z.weak,Z.J.lines,Z.inertia⟩

end BUFM.Periods.LocalComparison

end
end


-- Positive.FilteredComparisonUsingTheGradedQuotients
section



/-! # A semistable comparison with the ordinary weak admissibility test -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F] [T1Space F] [IsTopologicalRing F]

structure WithDegrees (κ : ℤ_[p] →+* F) (s : H →* Matrix (Fin n) (Fin n) F)
    (u₁ : I →* H)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (A : I → Matrix (Fin n) (Fin n) F)
    (F₀ : IntermediateField ℚ_[p] (TateFixed.A p)) (d : I →* TateFixed.G p) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  Y : Description κ ν Φ M
  weak : Y.period.weak ⊤
  J : Y.GradedComparison s u₁ B c F₀ d
  inertia : ∀ t z, Y.X.read (Y.X.op (J.restrict t) z) = A t *ᵥ Y.X.read z

def WithDegrees.spanning (Z : WithDegrees κ s u₁ B c ν Φ A F₀ d) :
    WithSpanning κ s u₁ B c ν Φ A F₀ d := by
  letI := Z.scalar
  letI := Z.normal
  exact ⟨Z.M,Z.Y,(Z.Y.period.weak_iff ⊤).mp Z.weak,Z.J.spanning,Z.inertia⟩

end BUFM.Periods.LocalComparison

end
end


-- Positive.LocalComparisonWithSpanningPeriods
section



/-! # Comparison for a single de Rham realization with finite coefficient periods -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F] [T1Space F] [IsTopologicalRing F]

namespace DeRhamData
variable {D : DeRhamData H G S F} {g : G} {j : I →* G}

def fromSpanning (D : DeRhamData H G S F) (g : G) (j : I →* G)
    (κ : ℤ_[p] →+* F) (u₁ : I →* H)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (F₀ : IntermediateField ℚ_[p] (TateFixed.A p)) (d : I →* TateFixed.G p) : Prop :=
  ∀ {n : ℕ} [NeZero n] (s : H →* Matrix (Fin n) (Fin n) F)
    (ρ : G →* Matrix (Fin n) (Fin n) F),
    D.realizes s (fun _ ↦ counts (fun a : Fin n ↦ (a.val:ℤ))) ρ →
      Nonempty (WithSpanning κ s u₁ B c ν (ρ g) (fun x ↦ ρ (j x)) F₀ d)

omit [T1Space F] [IsTopologicalRing F] in
theorem fromSpanning.lines (h : D.fromSpanning g j κ u₁ B c ν F₀ d) :
    D.fromLines g j κ u₁ B c ν F₀ d := by
  intro n _ s ρ hr
  obtain ⟨Z⟩ := h s ρ hr
  exact ⟨Z.lines⟩

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.TheLocalPeriodInputWithTheOrdinaryDegrees
section



/-! # The local comparison using the original weak admissibility condition -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F] [T1Space F] [IsTopologicalRing F]

namespace DeRhamData
variable {D : DeRhamData H G S F} {g : G} {j : I →* G}

def fromDegrees (D : DeRhamData H G S F) (g : G) (j : I →* G)
    (κ : ℤ_[p] →+* F) (u₁ : I →* H)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (F₀ : IntermediateField ℚ_[p] (TateFixed.A p)) (d : I →* TateFixed.G p) : Prop :=
  ∀ {n : ℕ} [NeZero n] (s : H →* Matrix (Fin n) (Fin n) F)
    (ρ : G →* Matrix (Fin n) (Fin n) F),
    D.realizes s (fun _ ↦ counts (fun a : Fin n ↦ (a.val:ℤ))) ρ →
      Nonempty (WithDegrees κ s u₁ B c ν (ρ g) (fun x ↦ ρ (j x)) F₀ d)

omit [Nontrivial R] [T1Space F] [IsTopologicalRing F] in

theorem fromDegrees.spanning (h : D.fromDegrees g j κ u₁ B c ν F₀ d) :
    D.fromSpanning g j κ u₁ B c ν F₀ d := by
  intro n _ s ρ hr
  obtain ⟨Z⟩ := h s ρ hr
  exact ⟨Z.spanning⟩

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.TheUnnormalizedRationalLocalComparison
section



/-! # An unnormalized comparison over the rational base with rational subrepresentations -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F] [T1Space F] [IsTopologicalRing F]

structure WithRational (κ : ℤ_[p] →+* F) (s : H →* Matrix (Fin n) (Fin n) F)
    (u₁ : I →* H)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (A : I → Matrix (Fin n) (Fin n) F)
    (F₀ : IntermediateField ℚ_[p] (TateFixed.A p)) (d : I →* TateFixed.G p) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  Y : Description κ ν Φ M
  weak : Y.period.weak ⊤
  J : Y.RationalComparison s u₁ B c F₀ d
  inertia : ∀ t z, Y.X.read (Y.X.op (J.diagram.restriction t) z) = A t *ᵥ Y.X.read z

def WithRational.degrees (Z : WithRational κ s u₁ B c ν Φ A F₀ d)
    (hc : ∀ i j, Continuous (fun g ↦ s (u₁ g) i j)) :
    WithDegrees κ s u₁ B c ν Φ A F₀ d := by
  letI := Z.scalar
  letI := Z.normal
  exact ⟨Z.M,Z.Y,Z.weak,Z.J.graded hc,Z.inertia⟩

end BUFM.Periods.LocalComparison

end
end


-- Positive.AnUnnormalizedComparisonUsingOnlyRationalSubquotients
section



/-! # The unnormalized comparison using only rational subquotients -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F] [T1Space F] [IsTopologicalRing F]


structure WithUnderlying (κ : ℤ_[p] →+* F) (s : H →* Matrix (Fin n) (Fin n) F)
    (u₁ : I →* H)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (A : I → Matrix (Fin n) (Fin n) F)
    (d₀ : H →* TateFixed.G p) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  Y : Description κ ν Φ M
  weak : Y.period.weak ⊤
  J : Y.UnderlyingComparison s u₁ B c d₀
  inertia : ∀ t z, Y.X.read (Y.X.op (J.diagram.restriction t) z) = A t *ᵥ Y.X.read z

open Filter Topology
variable [IsTopologicalGroup I] {d₀ : H →* TateFixed.G p}

def WithUnderlying.rational (Z : WithUnderlying κ s u₁ B c ν Φ A d₀)
    (hi : ∀ t, Inertia (d₀ (u₁ t)))
    (hd : ∀ x, ∀ᶠ t in 𝓝 (1 : I), d₀ (u₁ t) x = x) :
    WithRational κ s u₁ B c ν Φ A F₀ (d₀.comp u₁) := by
  letI := Z.scalar
  letI := Z.normal
  exact ⟨Z.M,Z.Y,Z.weak,Z.J.rational hi hd,Z.inertia⟩

end BUFM.Periods.LocalComparison

end
end


-- Positive.DifferentiationOfThePeriodFactorAndItsRationalCoordinates
section


/-! # Differentiating the period factor commutes with rational coordinates -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
def diff (δ : R →ₗ[k] R) : R ⊗[k] W →ₗ[k] R ⊗[k] W :=
  TensorProduct.map δ LinearMap.id

theorem on_factor (δ : R →ₗ[k] R) (a : R) (x : W) :
    diff δ (a ⊗ₜ[k] x) = δ a ⊗ₜ[k] x :=
  TensorProduct.map_tmul _ _ _ _

theorem coefficient (δ : R →ₗ[k] R) (f : W →ₗ[k] k) (x : R ⊗[k] W) :
    component R f (diff δ x) = δ (component R f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [on_factor,component_tmul,component_tmul,← Algebra.smul_def,← Algebra.smul_def,
      map_smul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem natural (δ : R →ₗ[k] R) (f : W →ₗ[k] Y) (x : R ⊗[k] W) :
    diff δ (f.baseChange R x) = f.baseChange R (diff δ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [on_factor,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,on_factor]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheSimultaneousKernelOfFrobeniusMonodromyAndTheFiltration
section



/-! # Recognizing rational tensors by Frobenius, monodromy and the filtration -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
def constants (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (j : R →ₐ[k] D) (Λ : ℤ → Set D) : Prop :=
  ∀ z : R, φ z = z ∧ δ z = 0 ∧ j z ∈ Λ 0 ↔ ∃ c : k, algebraMap k R c = z

variable {δ : R →ₗ[k] R}

theorem zero_at_one (h : constants δ φ j Λ) : δ 1 = 0 :=
  ((h 1).mpr ⟨1,map_one _⟩).2.1

theorem horizontal_fixed [FiniteDimensional k W] (h : constants δ φ j Λ) (x : R ⊗[k] W) :
    push φ x = x ∧ diff δ x = 0 ∧ step Λ 0 (push j x) ↔ ∃ w : W, (1:R) ⊗ₜ[k] w = x := by
  constructor
  · rintro ⟨hx,hN,hy⟩
    apply rational
    intro f
    refine (h _).mp ⟨?_,?_,?_⟩
    · rw [← component_push,hx]
    · rw [← coefficient,hN,map_zero]
    · rw [← component_push]
      exact hy f
  · rintro ⟨w,rfl⟩
    refine ⟨push_one _ _,?_,fun f ↦ ?_⟩
    · rw [on_factor,zero_at_one h,zero_tmul]
    · rw [component_push,component_tmul,mul_one]
      exact ((h _).mpr ⟨_,rfl⟩).2.2

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.SemistableFramesRespectBothPeriodOperators
section



/-! # Frames intertwining both operators on matching subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy

variable {δ : R →ₗ[k] R} {N : (R ⊗[K] V) → (R ⊗[K] V)}
    {f : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {g : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}
def framed (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (j : R →ₐ[k] D) (i : R →ₐ[K] D)
    (Λ : ℤ → Set D) (T : (R ⊗[K] V) → (R ⊗[K] V)) (P : ℤ → Set (D ⊗[K] V))
    (N : (R ⊗[K] V) → (R ⊗[K] V)) (C : Submodule K V) : Prop :=
  ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module k Y) (_ : FiniteDimensional k Y)
    (f : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)) (g : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)),
      BasisOn φ j i Λ T P C f g ∧ ∀ x, N (f x) = f (diff δ x)

theorem of_match [FiniteDimensional k W] (H : Compatible φ j i Λ T P e d)
    (hn : ∀ x, e (N x) = diff δ (e x)) (h : Matched e C U) :
    framed δ φ j i Λ T P N C := by
  refine ⟨U,inferInstance,inferInstance,inferInstance,_,_,H.restrict h,?_⟩
  intro x
  apply e.injective
  simp only [hn,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,natural]

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheCanonicalSolutionTestForTheSemistableModule
section



/-! # Both canonical comparison maps for the filtered semistable module -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy

variable {δ : R →ₗ[k] R} {N : (R ⊗[K] V) → (R ⊗[K] V)}
    {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

open Canonical
attribute [local instance] Canonical.restricted Canonical.tower

def solutions (T N : (R ⊗[K] V) → (R ⊗[K] V)) (i : R →ₐ[K] D)
    (P : ℤ → Set (D ⊗[K] V)) (S : Submodule k (R ⊗[K] V)) : Prop :=
  ∀ x, x ∈ S ↔ T x = x ∧ N x = 0 ∧ push i x ∈ P 0

def canonical (T N : (R ⊗[K] V) → (R ⊗[K] V)) (i : R →ₐ[K] D)
    (j : R →ₐ[k] D) (h : ∀ z, j z = i z) (Λ : ℤ → Set D) (P : ℤ → Set (D ⊗[K] V)) : Prop :=
  ∃ S : Submodule k (R ⊗[K] V), solutions T N i P S ∧ FiniteDimensional k S ∧
    Function.Bijective (beta S) ∧ Function.Bijective (betaD i j h S) ∧
    ∀ a x, betaD i j h S x ∈ P a ↔ step Λ a x


end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheHorizontalFilteredSolutionsAreExactlyTheRationalColumns
section



/-! # A semistable frame recovers the simultaneous solution space -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy

variable {δ : R →ₗ[k] R} {N : (R ⊗[K] V) → (R ⊗[K] V)}
    {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

open Canonical
attribute [local instance] Canonical.restricted Canonical.tower

theorem solutions_eq_columns [FiniteDimensional k Y] (hf : constants δ φ j Λ)
    (B : BasisOn φ j i Λ T P ⊤ u w) (hN : ∀ x, N (u x) = u (diff δ x)) :
    solutions T N i P (LinearMap.range (column u)) := by
  have full : Function.Surjective u := LinearMap.range_eq_top.mp
    (B.image.trans (Submodule.baseChange_top R))
  intro x
  obtain ⟨y,rfl⟩ := full x
  rw [B.frobenius,B.inject.eq_iff,hN,map_eq_zero_iff u B.inject,
    B.extend,B.filtered,horizontal_fixed hf]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,B.inject hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheCanonicalSemistableMapIntertwinesBothOperators
section



/-! # Frobenius and monodromy on the natural map out of the solution space -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy

variable {δ : R →ₗ[k] R} {N : (R ⊗[K] V) → (R ⊗[K] V)}
    {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

open Canonical
attribute [local instance] Canonical.restricted Canonical.tower

omit [Algebra k D] in
theorem frobenius_map {S : Submodule k (R ⊗[K] V)} (hs : solutions T N i P S)
    (ha : ∀ x y, T (x+y) = T x + T y) (hf : ∀ (a : R) x, T (a • x) = φ a • T x)
    (x : R ⊗[k] S) :
    T (beta S x) = beta S (push (W:=↥S) φ x) := by
  have h₀ : T 0 = 0 := by simpa using ha 0 0
  unfold push
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,h₀]
  | add a b hy hz => rw [map_add,ha,hy,hz,map_add,map_add]
  | tmul a y =>
    rw [beta,LinearMap.liftBaseChange_tmul,hf,Submodule.subtype_apply,((hs _).mp y.property).1,
      map_tmul,AlgHom.toLinearMap_apply,LinearMap.id_apply,LinearMap.liftBaseChange_tmul]
    rfl

omit [Algebra k D] in
theorem derivative_map {S : Submodule k (R ⊗[K] V)} (hs : solutions T N i P S)
    (ha : ∀ x y, N (x+y) = N x + N y)
    (hf : ∀ (a : R) x, N (a • x) = δ a • x + a • N x)
    (x : R ⊗[k] S) : N (beta S x) = beta S (diff (W:=↥S) δ x) := by
  have hz : N 0 = 0 := by simpa using ha 0 0
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,hz]
  | add a b hy hz => rw [map_add,ha,hy,hz,map_add,map_add]
  | tmul a y =>
    rw [on_factor,beta,LinearMap.liftBaseChange_tmul,hf,Submodule.subtype_apply,
      ((hs _).mp y.property).2.1,smul_zero,add_zero,LinearMap.liftBaseChange_tmul]
    rfl

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheTwoCanonicalSemistablePeriodMapsFromAFrame
section



/-! # The semistable and de Rham maps of the solution space are isomorphisms -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy

variable {δ : R →ₗ[k] R} {N : (R ⊗[K] V) → (R ⊗[K] V)}
    {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

open Canonical
attribute [local instance] Canonical.restricted Canonical.tower

theorem canonical_of_basis [Nontrivial R] [FiniteDimensional k Y] (h : ∀ z, j z = i z)
    (hf : constants δ φ j Λ) (B : BasisOn φ j i Λ T P ⊤ u w)
    (hN : ∀ x, N (u x) = u (diff δ x)) :
    canonical T N i j h Λ P := by
  have hc := column_injective B.inject
  let e := LinearEquiv.ofInjective (column u) hc
  have hr : Function.Surjective (e.toLinearMap.baseChange R) :=
    (LinearEquiv.baseChange k R _ _ e).surjective
  have hd : Function.Surjective (e.toLinearMap.baseChange D) :=
    (LinearEquiv.baseChange k D _ _ e).surjective
  have hu : Function.Surjective u := LinearMap.range_eq_top.mp
    (B.image.trans (Submodule.baseChange_top R))
  have hw : Function.Surjective w := LinearMap.range_eq_top.mp
    (B.imageD.trans (Submodule.baseChange_top D))
  refine ⟨LinearMap.range (column u),solutions_eq_columns hf B hN,inferInstance,
    bijection _ _ _ hr ⟨B.inject,hu⟩ (crystalline_map hc),
    bijection _ _ _ hd ⟨B.injectD,hw⟩ (deRham_map h B hc),?_⟩
  intro a x
  obtain ⟨y,rfl⟩ := hd x
  rw [step_equiv,deRham_map h B hc,B.filtered]

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
