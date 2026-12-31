import Lean
import Verify
import CoreBatch10922


-- PointwisePeriods
section





/-! # Period comparisons on the Galois representation of each specialization -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}
    {T : GK L → Matrix W W ℤ_[p]}

/-- A comparison on a single stalk. The exceptional places can vary with the comparison. -/
def PointTest (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    {F : Type u} [Field F] [NumberField F] (y : GK F →* P.Γ)
    (f : (GK F →* Matrix W W ℤ_[p]) → Prop) : Prop :=
  ∃ ρ : GK F →* Matrix W W ℤ_[p], (∀ i j, Continuous fun g ↦ ρ g i j) ∧
    (∃ S : Set (Place F), S.Finite ∧ ∀ z : Frobenius F, z.v ∉ S →
      ObservedRead D r P c B (y z.φ⁻¹) (ρ z.φ⁻¹)) ∧ f ρ

omit [Fintype α] [NeZero n] in
theorem PointTest.apply {F : Type u} [Field F] [NumberField F] (E : Chebotarev F)
    {y : GK F →* P.Γ} (hc : Continuous y)
    {f : (GK F →* Matrix W W ℤ_[p]) → Prop} (h : PointTest D r P c B y f)
    (T : P.Γ →* Matrix W W ℤ_[p]) (hT : ∀ i j, Continuous fun g ↦ T g i j)
    (eval : ∀ g A, ObservedRead D r P c B g A → T g = A) : f (T.comp y) := by
  obtain ⟨ρ,hρ,⟨S,hS,hZ⟩,hf⟩ := h
  have he : T.comp y = ρ := by
    ext g i j
    by_contra hn
    have closed := isClosed_eq ((hT i j).comp hc) (hρ i j)
    obtain ⟨z,hz,hne⟩ := E.geometric hS closed.isOpen_compl ⟨g,hn⟩
    exact hne (congrArg (fun M : Matrix W W ℤ_[p] ↦ M i j) (eval _ _ (hZ z hz)))
  exact he.symm ▸ hf

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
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

variable {X : OddSamples C S O Q p}
theorem OddSamples.observed (E : Chebotarev L) (hp : ¬p ∣ D.m)
    (h : V.realizes O.a X.r) (ht : O.OneTurn)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (g : C.Γ) (A : Matrix O.W O.W ℤ_[p]) (hA : ObservedRead V O.a C S.circles O.circleMatrix g A) :
    (X.action ht hr hn d).s g = A := by
  have hh := ((hA.matrices E).pair E O.ranks (anchor_primitive hz) hp).separate E
    O.ranks (anchor_primitive hz) h
  exact (X.one ht hr hn d g (· = A)).mp
    ⟨A,X.covers.restore E O.ranks (anchor_primitive hz) hh,rfl⟩

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

variable {X : EvenSamples P U₀ p}
theorem EvenSamples.observed (E : Chebotarev K) (hω : IsPrimitiveRoot ω m) (hp : ¬p ∣ m)
    (h : Z₀.realizes B₀.a X.r) (ht : U₀.Geometric)
    (g : P.Γ) (A : Matrix C.W C.W ℤ_[p])
    (hA : ObservedRead Z₀ B₀.a P U₀.etale (fun i ↦ (U₀.betti i).val) g A) :
    (X.action ht).s g = A := by
  have hh := ((hA.matrices E).pair E B₀.ranks (Betti.chosen_primitive hω) hp).separate E
    B₀.ranks (Betti.chosen_primitive hω) h
  exact (X.one ht g (· = A)).mp
    ⟨A,X.covers.restore E B₀.ranks (Betti.chosen_primitive hω) hh,rfl⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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

def pointHodge
    (D₀ : Ground.Projective.Relative (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)
    (C : Cp.{u} p) (s : AlgebraicClosure K →+* TateFixed.A p) : Prop :=
  letI := (atSection (algebraMap N K) ht).toAlgebra
  letI := (valuesOnK C s).toAlgebra
  let V := K ⊗[Line N D.m] D₀.C.V
  ∃ U : (C.C ⊗[K] V) ≃ₗ[C.C] (O₁.W → C.C),
    (∀ (z : symmetry (labels D e) N) (v : V),
      (Int.castRingHom C.C).mapMatrix (O₁.a z.val) *ᵥ U (1 ⊗ₜ[K] v) =
        U (1 ⊗ₜ[K] (D₀.C.ρ z).baseChange K v)) ∧
    ∀ (a : stabilizer s) (j : ℤ) (v : V),
      let y := (D₀.C.d j).baseChange K v
      ((emb C).comp (algebraMap ℚ_[p] (TateFixed.A p))).mapMatrix
        ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (atEmbedding s a))) *ᵥ
        (TateFixed.operation C a.val ∘ U (1 ⊗ₜ[K] y)) =
          Inertial.factor C a.val (-j) • U (1 ⊗ₜ[K] y)

def pointSmooth (B : Rational.Models) (x : K) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a → IsUnit (a^D.m-1) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let d := Rational.position (Rational.Completion.point v w hw)
      Rational.Completion.localBasis (B p) d
        (fun σ ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (Rational.Completion.localMap d σ)))
def pointDiagonal (p : ℕ) [Fact p.Prime] (X₀ : Operators e hz)
    {E : Type u} [Field E] {ω : E} (hω : IsPrimitiveRoot ω D.m) :
    Diagonal.symmetry (labels D e) E →* Matrix X₀.W X₀.W ℚ_[p] :=
  ((Int.castRingHom ℚ_[p]).mapMatrix.toMonoidHom.comp X₀.a).comp
    (((Diagonal.symmetry (labels D e) N).subtype).comp
      (matchGroup (labels D e) hω (anchor_primitive hz)).toMonoidHom)

def pointLabel (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (Y : Ground.Family (labels D e) N)
    {x : K} (ht : x ^ D.m ≠ 1) : Prop :=
  letI : Algebra ℚ_[p] (Closure V.D) := (intoClosure (V:=V) κ.toRingHom).toAlgebra
  letI : IsAlgClosure ℚ_[p] (Closure V.D) := field_at_prime κ
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      let B := withEmbedding d₀ R₀ H₀ h₀ (Closure V.D)
      let b := originalSection d₀ (h₀ p) (H₀.all.stable p) (Closure V.D)
      let l := fraction_root (localMap V) (inject_local V) hx
      ∃ C : ReferenceLabel.One B (primitive κ hx B.embed) hz
        (show IsPrimitiveRoot (Units.map (localMap V).toMonoidHom ξ) D.m from
          IsPrimitiveRoot.coe_units_iff.mp l) ht Y b,
        ReferenceLabel.first Z (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype))
          (deRhamPlace.realize d₀ R₀ H₀ h₀ (Closure V.D) (P₀ w₀))
          (constant_compatibility d₀ R₀ H₀ h₀ (Closure V.D)) (pointDiagonal p O₁ l) C
end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [DecidableEq ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Untwisted
variable {W : Curves.Valuation.{u} p} [CharZero V.D] [CharZero W.D]
    {hω : IsPrimitiveRoot ω m} (f : V.D ≃+* W.D) (j : AlgebraicClosure K →+* world V)

variable [NumberField K]

namespace PrimeAction
variable (T : PrimeAction G p)
    {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (Z : LinePaths π m) (Y : FieldView K L) (x : L) (hx : x^m ≠ 1)
    {P : DirectArtin.Family.{u}}

variable {u : (world V)ˣ} {hu : IsPrimitiveRoot u m}

open Induction LocalParameter

open DirectArtin

variable (ρ : GK L →* Matrix ι ι ℤ_[p])

def pointFull (κ : ℤ_[p] →+* V.D) (d : ℕ) (g : GK L) :=
  ((toWorld V).comp κ).mapMatrix ((epsilon L p g).val ^ d • ρ g)

def pointPole (m : ℕ) (x : L) (κ : ℤ_[p] →+* V.D) (A : Matrix ι ι (world V)) (n : ℕ) : Prop :=
  ∀ v : Place L, 2 < Primes.below v → ¬ Primes.below v ∣ m → Primes.below v ≠ p →
    (atField v x)^m ≠ 1 → atField v x ∉ (into (O v)).range →
    ∃ w : RootIdeal L, Above w v ∧ ∃ g : inertia w,
      Summand.regular A (pointFull ρ κ 0 g.val) n

def pointCompletion (M : Rational.Models) (v : atPrime L p) : Prop :=
  ∀ (w : RootIdeal L) (hw : Above w v.val),
    let d := Rational.position (Rational.Completion.point v w hw)
    Rational.Completion.localBasis (M p) d (fun σ ↦
      (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (Rational.Completion.localMap d σ)))

def pointFlag (m : ℕ) (P : ReciprocitySystem.{u}) (κ : ℤ_[p] →+* V.D)
    (A : Matrix ι ι (world V)) (n : ℕ) (v : PointAt L p) : Prop :=
  let i := (base V).comp ((inc V).comp κ)
  ∃ (H : Summand.Flag A (fun g : decomp v.w ↦ pointFull ρ κ (degree m n) g.val) n)
    (U : OpenSubgroup (O v.v)ˣ), ∀ a : Fin n, ∀ y ∈ U, ∀ g : inertia v.w,
    (reciprocity v P).δ g = y → (H.χ a (AtCoefficient.incl v.w g)).val =
      labels v i y ((a.val : ℤ) + 1 - n)

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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

variable {X : OddSamples C S O Q p}

theorem OddSamples.point (E : Chebotarev L) (hp : ¬p ∣ D.m)
    (h : V.realizes O.a X.r) (ht : O.OneTurn) (hr : RealBase L)
    (hn : Nonreal N) (d : finrank L N = 2)
    {F : Type u} [Field F] [NumberField F] (E' : Chebotarev F)
    {y : GK F →* C.Γ} (hc : Continuous y) {f : (GK F →* Matrix O.W O.W ℤ_[p]) → Prop}
    (test : PointTest V O.a C S.circles O.circleMatrix y f) :
    OddComparison C S O Q p V d (fun T ↦ f (T.s.comp y)) := by
  let T := X.action ht hr hn d
  have he : ⇑(T.s.comp C.sections.zero) = X.r := funext (X.action_zero ht hr hn d)
  refine ⟨T,he.symm ▸ h,?_⟩
  exact test.apply E' hc T.s T.continuous (OddSamples.observed E hp h ht hr hn d)

def OddPointPeriods (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
    (hn : Nonreal N) (d : finrank L N = 2) (Y : Ground.Projective.Relative (labels D e) N) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt C.sections Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        PointTest (p:=p) V O.a C S.circles O.circleMatrix J.inside fun ρ ↦
          IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      (PointTest (p:=p) V O.a C S.circles O.circleMatrix J.inside fun ρ ↦
          IntegralStalk.pointSmooth O ρ R₀.cris (algebraMap H K t)) ∧
        ∀ {V₁ : Curves.Valuation.{u} p} [CharZero V₁.D] (κ : ℤ_[p] ≃+* V₁.D)
          {ξ : V₁.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        PointTest (p:=p) V O.a C S.circles O.circleMatrix J.inside fun ρ ↦
          IntegralStalk.pointLabel O ρ R₀ H₀ h₀ P₀ κ hx Y.coordinates ht'

theorem OddPointPeriods.global (E : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F)
    (hp : ¬p ∣ D.m) (h : V.realizes O.a X.r) (hT : O.OneTurn) (hr : RealBase L)
    {hn : Nonreal N} {d : finrank L N = 2} {Y : Ground.Projective.Relative (labels D e) N}
    (b : OddPointPeriods C S O Q p V R₀ H₀ h₀ P₀ hn d Y) :
    OddPeriods C S O Q p V R₀ H₀ h₀ P₀ hn d Y := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr' hdeg hs t ht
  obtain ⟨hY,hF,hG⟩ := b w Q' hr' hdeg hs t ht
  letI := matrixOrder ι
  let J := sectionAt C.sections Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
  have hc : Continuous J.inside := J.cont.comp Q'.continuous
  exact ⟨fun s ↦ OddSamples.point (E L) hp h hT hr hn d (E K) hc (hY s),
    OddSamples.point (E L) hp h hT hr hn d (E K) hc hF,
    fun κ _ hx ↦ OddSamples.point (E L) hp h hT hr hn d (E K) hc (hG κ hx)⟩
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

variable {X : EvenSamples P U₀ p}

theorem EvenSamples.point (E : Chebotarev K) (hω : IsPrimitiveRoot ω m) (hp : ¬p ∣ m)
    (h : Z₀.realizes B₀.a X.r) (ht : U₀.Geometric)
    {F : Type u} [Field F] [NumberField F] (E' : Chebotarev F)
    {y : GK F →* P.Γ} (hc : Continuous y) {f : (GK F →* Matrix C.W C.W ℤ_[p]) → Prop}
    (test : PointTest Z₀ B₀.a P U₀.etale (fun i ↦ (U₀.betti i).val) y f) :
    EvenComparison P U₀ p B₀ Z₀ (fun T ↦ f (T.s.comp y)) := by
  let T := X.action ht
  have he : ⇑(T.s.comp P.sections.zero) = X.r := funext (X.action_zero ht)
  refine ⟨T,he.symm ▸ h,?_⟩
  exact test.apply E' hc T.s T.continuous (EvenSamples.observed E hω hp h ht)

def EvenPointPeriods (P : PointedLine K m) (U₀ : Circles C P.pr) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C) (D : ReciprocitySystem.{u}) (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) :
    Prop :=
  m ∣ p-1 →
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A := (C.stalk (world V)).projector hω (Betti.chosenAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    (PointTest Z₀ B.a P U₀.etale (fun i ↦ (U₀.betti i).val) (P.sections.path Y x hx)
        fun ρ ↦ pointPole ρ m x κ.toRingHom A n) ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      PointTest Z₀ B.a P U₀.etale (fun i ↦ (U₀.betti i).val) (P.sections.path Y x hx)
        fun ρ ↦ pointCompletion ρ M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      PointTest Z₀ B.a P U₀.etale (fun i ↦ (U₀.betti i).val) (P.sections.path Y x hx)
        fun ρ ↦ pointFlag ρ m D κ.toRingHom A n v)

theorem EvenPointPeriods.global (E : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F)
    (hp : ¬p ∣ m) (h : Z₀.realizes B₀.a X.r) (hT : U₀.Geometric)
    {D : ReciprocitySystem.{u}} {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ}
    (b : EvenPointPeriods P U₀ p B₀ Z₀ D M hω n) :
    EvenPeriods P U₀ p B₀ Z₀ D M hω n := by
  haveI := (fixedLattice.{u} p).char
  intro he
  dsimp only
  intro L _ _ _ Y hr x hx
  obtain ⟨hu,hs,hg⟩ := b he Y hr x hx
  have hc := P.sections.continuous Y x hx
  exact ⟨EvenSamples.point (E K) hω hp h hT (E L) hc hu,
    fun v hv a ha hm ↦ EvenSamples.point (E K) hω hp h hT (E L) hc (hs v hv a ha hm),
    fun v hv a ha hm ↦ EvenSamples.point (E K) hω hp h hT (E L) hc (hg v hv a ha hm)⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

inductive EvenPointwise (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (U : Circles Y.betti (s₀.line K m).pr)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.NodalPresentation (Y.ranked hω) U)
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) U)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ Z : EvenValues Y.betti,
        EvenObservedFibre (s₀.line K m) U p (Y.entire hω) Z ∧
        EvenObservedMoving (s₀.line K m) U p (Y.entire hω) Z hω ∧
        EvenPointPeriods (s₀.line K m) U p (Y.entire hω) Z P M hω (Fintype.card ι))

theorem EvenPointwise.restrict (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    (∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) → EvenPointwise P s₀ M m K ι ht dim ho he →
    EvenObserved P s₀ M m K ι ht dim ho he := by
  rintro E ⟨Y,U,hω,hd,h,H⟩
  refine .sheaves Y U hω hd h ?_
  intro p fp hp hm
  obtain ⟨Z,hZ,hX,hP⟩ := H p hp hm
  have hG := (hd.deck hω ho).geometric ho
  obtain ⟨X,hX₀⟩ := ((hZ.matrices (E K) ht).pair (E K) hω hm).full (E K) hω
  exact ⟨Z,hZ,hX,EvenPointPeriods.global E hm hX₀ hG hP⟩

def EvenFromPointwise (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenPointwise Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFromPointwise.restrict {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromPointwise s₀ M) (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) :
    EvenFromObserved s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenPointwise.restrict _ _ _ _ _ _ _ _ _ _ E hQ.2⟩
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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

inductive OddPointwise (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) R (Y.ops hz) Q 2 Z ∧
        OddObservedZero (s₀.line L D.m) R (Y.ops hz) Q 2 Z ∧
        OddObservedMoving (s₀.line L D.m) R (Y.ops hz) Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) R (Y.ops hz) Q ℓ Z ∧
        OddObservedZero (s₀.line L D.m) R (Y.ops hz) Q ℓ Z ∧
        OddObservedMoving (s₀.line L D.m) R (Y.ops hz) Q ℓ Z hn d ∧
        OddPointPeriods (s₀.line L D.m) R (Y.ops hz) Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddPointwise.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    (∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) → OddPointwise R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      OddObserved R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro E ⟨R,Y,hb,hp,hi,h₂,H⟩
  refine .sheaves R Y hb hp hi ?_ ?_
  · exact h₂
  · obtain ⟨C,hC,b,h₁⟩ := H
    refine ⟨C,hC,b,?_⟩
    dsimp only
    intro ℓ fp hℓ hdim hsplit
    obtain ⟨Z,hZ,hf,hs,hw⟩ := h₁ ℓ hℓ hdim hsplit
    have hu : ¬ℓ ∣ D.m := by
      intro he
      have hl : ℓ ∣ ℓ-1 := he.trans hsplit
      have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) hl
      omega
    obtain ⟨X,hX⟩ := ((hZ.matrices (E L)).pair (E L) hu).full (E L)
    exact ⟨Z,hZ,hf,hs,OddPointPeriods.global R₀ H₀ h₀ P₀ E hu hX hp.turn hr hw⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromPointwise (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddPointwise F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromPointwise.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromPointwise T H)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : OddFromObserved T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddPointwise.restrict _ _ _ _ _ _ _ _ _ _ _ E (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMOnForms (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPointwise (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOnForms (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (e : RealCohomology.IntegralPencil.EvenFromPointwise.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_pointwise_periods : Boston.Inertial.{u,u} :=
  torsion_from_labelled_fibres d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem away_from_pointwise_periods : Boston.FiniteImage.{u,u} :=
  away_from_labelled_fibres d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem statements_from_pointwise_periods : Boston.FullResults.{u} :=
  statements_from_labelled_fibres d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem witt_from_pointwise_periods : Deformation.FullWittCorollary.{u} :=
  witt_from_labelled_fibres d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

end BUFM.PositiveBG

end



end


-- HeckeCongruences
section





/-! # Automorphy at good primes and independence of the chosen attachment -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 465000
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E₀ : ArtinInputs.{u}} {W : LocalWD.Polar.Spectra.{u}}
    {Z : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity Z}
    {Φ : RationalTheory.{u}}
    {r : GK K →* GL ι V.D} {C : AlgebraicField K}
    {c : Closure V.D ≃+* Cplx.{u}} {π : (W.systems K (Fintype.card ι)).Rep}
    {a : Highest.Weight K (Fintype.card ι)}
    {t : GK K →* GL ι (Closure V.D)}
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁}

variable {E L : Type u} [Field E] [Field L] [CharZero E] [IsAlgClosed E]
    {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open BUFM.Periods.Weil.Splitting
variable {G : Type u} [Group G]

open LargeResidual LargeResidual.CompactSylow

open Hodge.TensorLabel.Weights
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData

open LocalWD.Polar Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Dwork.Correction Filter
variable {D : Coefficient.Comparison V.D} {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {s : GK K →* GL ι (Closure V.D)}

/-- First spherical eigenvalue in the normalization of geometric Frobenius. -/
def firstValue {n : ℕ} (v : Place K) (a : Ix.{u} n → ℂ) : ℂ :=
  (LocalWD.factor v n).val * ∑ i, a i

theorem firstValue_eq {n : ℕ} (l : LocalClassification Y)
    {π : (Y.factors.all K n).Rep} {v : Place K} {a : Ix.{u} n → ℂ}
    (h : (A.cusps.π π).hecke v a) :
    firstValue v a = (Dwork.Correction.scale (LocalWD.factor v n)
      (((Y.packets.spectrum.systems K _).finitePart π).raw v)).val.trace := by
  have he := A.power_sum l h 1
  simp only [pow_one] at he
  unfold firstValue
  rw [he]
  change _ = ((LocalWD.factor v n).val • (((Y.packets.spectrum.systems K _).finitePart π).raw v).val).trace
  rw [Matrix.trace_smul,smul_eq_mul]
  rfl

def FirstAt (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (s : GK K →* GL ι (Closure V.D)) : Prop :=
  AtGood fun z : Frobenius K ↦ ∃ a : Ix.{u} (Fintype.card ι) → ℂ,
    (A.cusps.π x).hecke z.v a ∧ (s z.φ⁻¹).val.trace = D.j (firstValue z.v a)

omit [Fact p.Prime] [CharZero V.D] in
theorem attached_first (l : LocalClassification Y)
    (ht : AttachedAt Y.packets.spectrum D x t) :
    FirstAt Y A D x t := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp ((Y.factors.all K _).positive x)
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,Fintype.card_pos⟩⟩
  obtain ⟨S,hS,hs⟩ := ht.polynomials
  let R := (Y.system.data K (Fintype.card ι)).finitePart x
  refine ⟨_,hS.union R.finite,fun z hz ↦ ?_⟩
  have hu := A.satake l x z.v (by exact Classical.byContradiction (fun e ↦ hz (.inr e)))
  refine ⟨_,hu,?_⟩
  rw [firstValue_eq l hu,trace_eq_neg_charpoly_coeff,hs z (fun e ↦ hz (.inl e)),
      trace_eq_neg_charpoly_coeff,Polynomial.coeff_map,map_neg]
  simp only [Fintype.card_fin,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_trans_apply,RingEquiv.symm_symm,RingEquiv.apply_symm_apply]

omit [Fact p.Prime] in
theorem FirstAt.unique (l : LocalClassification Y) (C : Chebotarev K)
    (ht : AttachedAt Y.packets.spectrum D x t)
    (hs : Semisimple s.range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (s g).val)
    (e : FirstAt Y A D x s) : ∃ X, ∀ g, X * t g * X⁻¹ = s g := by
  letI := Valued.mk' D.A.valuation
  obtain ⟨S,hS,he⟩ := (attached_first (A:=A) l ht).pair e
  apply TraceCriterion.conjugate ht.semisimple hs
  apply dense_equality (f:=fun g ↦ (t g).val.trace) (g:=fun g ↦ (s g).val.trace)
    C ht.continuous.matrix_trace hc.matrix_trace hS
  intro z hz
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := he z hz
  rw [ea,eb,firstValue_eq l ha,firstValue_eq l hb]

inductive PotentialTrace (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (r : GK K →* GL ι V.D) (D : Coefficient.Comparison V.D) (C : AlgebraicField K) : Prop
  | over (N : AlgebraicField K) [NumberField N] [IsGalois K N] (hz : N.LinearDisjoint C)
      (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι))
      (hp : CMFunctions A π)
      (hw : Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a)
      (agree : FirstAt Y A D π (scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb)))

theorem PotentialTrace.attach (J : FinitePairs.FunctionalAttachment Φ₀ Y A)
    (l : LocalClassification Y) (E : ArtinInputs.{u})
    (dense : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F)
    (hs : Simple (scalarExtension (base V) r).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : PotentialTrace Y A r D C) : FromCMForms Y A J r D C := by
  cases h with
  | over N hz π a hp hw agree =>
    let F := FieldView.fromSubfield N
    haveI : F.emb.range.Normal := Completions.normal_range F
    have ss := NormalBaseChange.restrict_ss F.emb (semisimple_simple hs)
    obtain ⟨X,hX⟩ := agree.unique l (dense N) (J.atCM_attached D E hp hw)
      ss (by letI := Valued.mk' D.A.valuation; exact hc.comp F.continuous)
    exact .over N hz π a hp hw X hX

def CMAtGoodPrimes (M : Rational.Models) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H : Type u} [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra H K]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K}
    {r : GK K →* GL ι V.D},
    let κ := (Coefficient.canonical p V.D).exists.choose
    RealBase H → Nonreal K → finrank H K = 2 →
    0 < Fintype.card ι → 2 < p →
    ∀ m : ℕ, 0 < m → IsGreatest (sectionSizes
      ((sylowPart (GK K) p).map (geometric (LargeResidual.reduction r)))) m → 2*(m+1) ≤ p →
    FiniteRamification r →
    LocalCoefficients κ (base V) →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ p) →
    (∀ F : FieldView K (cyclotomicField K p),
      let H' := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H' ∧ Simple H' ∧ Simple ((scalarExtension (base V) r).comp F.emb).range) →
    Simple (scalarExtension (base V) r).range →
    Rational.Completion.isCrystalline M κ r →
    Hodge.TensorLabel.LocalGround.regular ((base V).comp ((inc V).comp κ)) (scalarExtension (base V) r) → Rational.Completion.hasLines (base V) r →
    ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    (∃ (d : ℤ) (χ : GK H →* V.Dˣ),
      (∀ g, χ g = (Units.map κ.toMonoidHom (epsilon H p g)) ^ (-d)) ∧
      Polarization.TotallyOdd D Q.emb (scalarExtension (base V) r) (Polarization.extended χ)) →
      PotentialTrace Y A r D C

theorem CMAtGoodPrimes.attach {M : Rational.Models} (H : CMAtGoodPrimes M Y A)
    (J : FinitePairs.FunctionalAttachment Φ₀ Y A)
    (l : LocalClassification Y) (E : ArtinInputs.{u})
    (dense : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    CMOnForms M Y A J := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  have a := H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD
  obtain ⟨d,χ,hχ,hpol⟩ := hD
  exact a.attach J l E dense hsimple hpol.2.1

end Potential
end BUFM.PositiveBG.SinglePlace
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}

/-- A single residue embedding is used at all unramified places. -/
def FirstCongruence (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D) (x : (Y.factors.all K (Fintype.card ι)).Rep)
    (s : GK K →* GL ι (AlgebraicClosure (ResidueField V.D))) : Prop :=
  ∃ f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D),
    Extends f ∧ Function.Surjective f ∧ (∀ x, f x = 0 ↔ D.A.valuation x.val < 1) ∧
    AtGood fun z : Frobenius K ↦ ∃ a : Ix.{u} (Fintype.card ι) → ℂ, (A.cusps.π x).hecke z.v a ∧
      ∃ b : Integers V.D (Closure V.D), b.val = D.j (firstValue z.v a) ∧
        f b = (s z.φ⁻¹).val.trace

omit [CharZero V.D] in
theorem matches_first {s : GK K →* GL ι (AlgebraicClosure (ResidueField V.D))}
    {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}
    (l : LocalClassification Y) (ht : AttachedAt Y.packets.spectrum D x t)
    (h : MatchesAt D s η t) :
    η = trivialTwist K V (Fintype.card ι) ∧ FirstCongruence Y A D x s := by
  obtain ⟨_,⟨w,hw⟩,⟨f,hf⟩,hall⟩ := h
  obtain ⟨sur,ker,_,_,e,X,hX⟩ := hall w hw f hf
  obtain ⟨C,hC⟩ := hw
  obtain ⟨S,hS,hg⟩ := attached_first (A:=A) l ht
  refine ⟨e,f,hf,sur,ker,S,hS,?_⟩
  intro z hz
  obtain ⟨a,ha,he⟩ := hg z hz
  refine ⟨a,ha,(w z.φ⁻¹).val.trace,?_,?_⟩
  · have eq := IntegralModels.trace_conjugate (hC z.φ⁻¹)
    rw [IntegralModels.trace_map] at eq
    exact eq.trans he
  · rw [IntegralModels.trace_conjugate (hX _),IntegralModels.trace_map]

def ModFirst (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (s : GK K →* GL ι (AlgebraicClosure (ResidueField V.D)))
    (η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ) : Prop :=
  ResiduallyOdd s η ∧
  ∃ (π : (Y.packets.spectrum.systems K (Fintype.card ι)).Rep)
    (_he : (A.cusps.π π).byDual (A.cusps.π π))
    (_hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes π 0),
    (Y.packets.spectrum.systems K _).classes.level ℓ π ∧
    (∀ v : Place K, (ℓ : OK K) ∈ v.val → OrdinaryOperators.UniformMaximal V
      D.j v (((Y.packets.spectrum.systems K _).finitePart π).raw v)) ∧
    η = trivialTwist K V (Fintype.card ι) ∧ FirstCongruence Y A D π s

theorem ModOnForms.hecke (l : LocalClassification Y) (E : ArtinInputs.{u})
    {s : GK K →* GL ι (AlgebraicClosure (ResidueField V.D))}
    {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}
    {hK : RealBase K} (h : ModOnForms Y A J hK D s η) :
    ModFirst Y A D s η := by
  obtain ⟨ho,π,he,hw,hl,hu,hm⟩ := h
  exact ⟨ho,π,he,hw,hl,hu,matches_first l (J.atReal_attached D E hK he hw) hm⟩

def eulerAt {n : ℕ} (v : Place K) (a : Ix.{u} n → ℂ) : Polynomial ℂ :=
  ((LocalWD.factor v n).val • Matrix.diagonal (fun i : Fin n ↦ a ⟨i⟩)).charpoly

theorem eulerAt_eq {n : ℕ} (l : LocalClassification Y)
    {π : (Y.factors.all K n).Rep} {v : Place K} {a : Ix.{u} n → ℂ}
    (h : (A.cusps.π π).hecke v a) :
    eulerAt v a = (Dwork.Correction.scale (LocalWD.factor v n)
      (((Y.packets.spectrum.systems K _).finitePart π).raw v)).val.charpoly := by
  haveI : Nonempty (Fin n) := ⟨⟨0,(Y.factors.all K _).positive π⟩⟩
  unfold eulerAt
  change _ = ((LocalWD.factor v n).val • (((Y.packets.spectrum.systems K _).finitePart π).raw v).val).charpoly
  apply TracePairing.charpoly
  intro m _
  rw [TracePairing.scalar_trace,TracePairing.scalar_trace,diagonal_pow,trace_diagonal]
  have e := (Equiv.sum_comp (Equiv.ulift.symm : Fin n ≃ Ix.{u} n) (fun j ↦ a j ^ m)).trans
    (A.power_sum l h m)
  exact congrArg (fun t : ℂ ↦ (LocalWD.factor v n).val ^ m * t) e

def HeckePolynomial (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (r : GK K →* GL ι V.D) : Prop :=
  AtGood fun z : Frobenius K ↦ ∃ a : Ix.{u} (Fintype.card ι) → ℂ, (A.cusps.π x).hecke z.v a ∧
    (scalarExtension (base V) r z.φ⁻¹).val.charpoly =
      Polynomial.map D.j.toRingHom (eulerAt z.v a)

omit [Fact ℓ.Prime] [CharZero V.D] in
theorem HeckePolynomial.attached (l : LocalClassification Y)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (hs : Simple (scalarExtension (base V) r).range) (h : HeckePolynomial Y A D x r) :
    AttachedAt Y.packets.spectrum D x (scalarExtension (base V) r) := by
  obtain ⟨S,hS,e⟩ := h
  refine ⟨semisimple_simple hs,hc,S,hS,fun z hz ↦ ?_⟩
  obtain ⟨a,ha,hx⟩ := e z hz
  have eq : ((D.j.symm.trans std.{u}.symm).trans std).symm = D.j := by
    ext y
    simp only [RingEquiv.symm_trans_apply,RingEquiv.symm_symm,RingEquiv.apply_symm_apply]
  rw [hx,eulerAt_eq l ha,eq]

def LiftedHecke (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D) (r : GK K →* GL ι V.D) : Prop :=
  ∃ (π : (Y.factors.all K (Fintype.card ι)).Rep) (a : Highest.Weight K (Fintype.card ι)),
    Highest.OfWeight (Y.packets.spectrum.systems K _).classes π a ∧ HeckePolynomial Y A D π r

omit [Fact ℓ.Prime] [CharZero V.D] in
theorem LiftedHecke.output (l : LocalClassification Y)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (hs : Simple (scalarExtension (base V) r).range) (h : LiftedHecke Y A D r) :
    OrdinaryOutput Y.packets.spectrum D r := by
  obtain ⟨π,a,ha,hπ⟩ := h
  exact ⟨π,a,scalarExtension (base V) r,ha,hπ.attached l hc hs,1,fun g ↦ by simp⟩

omit [Fact ℓ.Prime] [NumberField K] [CharZero V.D] in
theorem integralTrace (hw : Model t w) (g : GK K) :
    (w g).val.trace.val = (t g).val.trace := by
  obtain ⟨X,hX⟩ := hw
  have h := IntegralModels.trace_conjugate (hX g)
  rw [IntegralModels.trace_map] at h
  exact h

omit [Fact ℓ.Prime] [NumberField K] in
theorem trace_residue_lc (D : Coefficient.Comparison V.D) (hw : Model t w) (hf : Extends f)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (t g).val) :
    IsLocallyConstant (fun g ↦ f (w g).val.trace) := by
  letI := Valued.mk' D.A.valuation
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  let b := fun y ↦ (t y).val.trace - (t g).val.trace
  have hb : Continuous b := hc.matrix_trace.sub continuous_const
  refine ⟨_,(Valued.isOpen_ball (Closure V.D) 1).preimage hb,?_,?_⟩
  · change D.A.valuation (b g) < 1
    simp only [b,sub_self,map_zero,zero_lt_one]
  intro y hy
  change D.A.valuation (b y) < 1 at hy
  rw [← sub_eq_zero,← map_sub,D.reduction_zero hf]
  change D.A.valuation ((w y).val.trace.val - (w g).val.trace.val) < 1
  rw [integralTrace hw,integralTrace hw]
  exact hy

omit [Fact ℓ.Prime] [NumberField K] in
theorem geometricTrace_lc (D : Coefficient.Comparison V.D) (hf : Extends f)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val) :
    IsLocallyConstant (fun g ↦ geometricMap V.D (r g).val.trace) := by
  letI := Valued.mk' D.A.valuation
  apply lc_reduction D hf
  have he (g : GK K) : base V (inc V (r g).val.trace) =
      (scalarExtension (base V) r g).val.trace :=
    (IntegralModels.trace_map ((base V).comp (inc V)) (r g)).symm
  simp_rw [he]
  exact hc.matrix_trace

omit [Fact ℓ.Prime] in
/-- Even when the residue characteristic divides the rank, no ambiguity of
semisimplification remains against an absolutely irreducible representation. -/
theorem FirstCongruence.identify [Nonempty ι] (l : LocalClassification Y) (C : Chebotarev K)
    (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : FirstCongruence Y A D x (geometric (LargeResidual.reduction r)))
    (ht : AttachedAt Y.packets.spectrum D x t) (hw : Model t w) (hf : Extends f) :
    ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
      ∀ g, X * GeneralLinearGroup.map f (w g) * X⁻¹ =
        geometric (LargeResidual.reduction r) g := by
  obtain ⟨f₀,h₀,_,_,hZ⟩ := h
  obtain ⟨S,hS,e⟩ := (attached_first (A:=A) l ht).pair hZ
  have hu := trace_residue_lc D hw hf ht.continuous
  have hv := geometricTrace_lc D hf hc
  refine SingleBlock.same_realization (r:=(GeneralLinearGroup.map f).comp w)
    Reduction.Density.image_spanning hs ?_
  intro g
  rw [MonoidHom.comp_apply,IntegralModels.trace_map,residue_trace]
  by_contra hn
  obtain ⟨z,hz,he,he'⟩ := C.geometric hS ((hu.isOpen_fiber (f (w g).val.trace)).inter
    (hv.isOpen_fiber (geometricMap V.D (r g).val.trace))) ⟨g,rfl,rfl⟩
  apply hn
  change f (w z.φ⁻¹).val.trace = f (w g).val.trace at he
  change geometricMap V.D (r z.φ⁻¹).val.trace = geometricMap V.D (r g).val.trace at he'
  rw [← he,← he']
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,u,eu,er⟩⟩ := e z hz
  have eu' : (w z.φ⁻¹).val.trace = u := by
    apply Subtype.ext
    rw [integralTrace hw,ea,eu,firstValue_eq l ha,firstValue_eq l hb]
  rw [residue_trace] at er
  rw [eu']
  exact change_map D h₀ hf er

def FirstModulo (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D) (x : (Y.factors.all K (Fintype.card ι)).Rep)
    (r : GK K →* GL ι V.D) : Prop :=
  AtGood fun z : Frobenius K ↦ ∃ a : Ix.{u} (Fintype.card ι) → ℂ, (A.cusps.π x).hecke z.v a ∧
    D.A.valuation (D.j (firstValue z.v a) - (scalarExtension (base V) r z.φ⁻¹).val.trace) < 1

omit [Fact ℓ.Prime] [NumberField K] in
theorem below_one_iff (D : Coefficient.Comparison V.D) (hf : Extends f)
    (r : GK K →* GL ι V.D) (g : GK K) (b : Integers V.D (Closure V.D)) :
    D.A.valuation (b.val - (scalarExtension (base V) r g).val.trace) < 1 ↔
      f b = (geometric (LargeResidual.reduction r) g).val.trace := by
  have he : base V (inc V (r g).val.trace) = (scalarExtension (base V) r g).val.trace :=
    (IntegralModels.trace_map ((base V).comp (inc V)) (r g)).symm
  rw [residue_trace,← hf,← sub_eq_zero,← map_sub,D.reduction_zero hf,← he]
  change _ ↔ D.A.valuation (b.val - (integralRing V).subtype (integerMap V (r g).val.trace)) < 1
  rw [integral_coefficient]

omit [Fact ℓ.Prime] in
theorem FirstCongruence.modulo
    (h : FirstCongruence Y A D x (geometric (LargeResidual.reduction r))) :
    FirstModulo Y A D x r := by
  obtain ⟨f,hf,_,_,S,hS,h⟩ := h
  refine ⟨S,hS,?_⟩
  intro z hz
  obtain ⟨a,ha,b,hb,e⟩ := h z hz
  exact ⟨a,ha,by rw [← hb]; exact (below_one_iff D hf r z.φ⁻¹ b).mpr e⟩

omit [Fact ℓ.Prime] in
theorem FirstModulo.in_model (l : LocalClassification Y)
    (h : FirstModulo Y A D x r) (ht : AttachedAt Y.packets.spectrum D x t)
    (hw : Model t w) (hf : Extends f) :
    FirstCongruence Y A D x (geometric (LargeResidual.reduction r)) := by
  obtain ⟨S,hS,e⟩ := (attached_first (A:=A) l ht).pair h
  refine ⟨f,hf,hf.onto,D.reduction_zero hf,S,hS,?_⟩
  intro z hz
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := e z hz
  have eq : (w z.φ⁻¹).val.trace.val = D.j (firstValue z.v b) := by
    rw [integralTrace hw,ea,firstValue_eq l ha,firstValue_eq l hb]
  refine ⟨b,hb,(w z.φ⁻¹).val.trace,eq,?_⟩
  rw [← below_one_iff D hf,eq]
  exact eb

omit [Fact ℓ.Prime] in
theorem FirstModulo.identify [Nonempty ι] (l : LocalClassification Y) (C : Chebotarev K)
    (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : FirstModulo Y A D x r)
    (ht : AttachedAt Y.packets.spectrum D x t) (hw : Model t w) (hf : Extends f) :
    ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
      ∀ g, X * GeneralLinearGroup.map f (w g) * X⁻¹ =
        geometric (LargeResidual.reduction r) g :=
  (h.in_model l ht hw hf).identify l C hs hc ht hw hf

def OrdinarySeed (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (r : GK K →* GL ι V.D)
    (η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ) : Prop :=
  ResiduallyOdd (geometric (LargeResidual.reduction r)) η ∧
  ∃ (π : (Y.packets.spectrum.systems K (Fintype.card ι)).Rep)
    (_he : (A.cusps.π π).byDual (A.cusps.π π))
    (_hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes π 0),
    (Y.packets.spectrum.systems K _).classes.level ℓ π ∧
    (∀ v : Place K, (ℓ : OK K) ∈ v.val → OrdinaryOperators.UniformMaximal V
      D.j v (((Y.packets.spectrum.systems K _).finitePart π).raw v)) ∧
    η = trivialTwist K V (Fintype.card ι) ∧ FirstModulo Y A D π r

theorem ModFirst.seed {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}
    (h : ModFirst Y A D (geometric (LargeResidual.reduction r)) η) :
    OrdinarySeed Y A D r η := by
  obtain ⟨ho,π,he,hw,hl,hu,hm,hc⟩ := h
  exact ⟨ho,π,he,hw,hl,hu,hm,hc.modulo⟩

def OrdinaryAtGoodPrimes (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    RealBase K → 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (WithSeparateMaps fun Q ↦ OnField Q.family (fieldInc κ) (scalarExtension (base V) r)) →
    Simple (geometric (LargeResidual.reduction r)).range →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    (∀ F : FieldView K (cyclotomicField K ℓ),
      let H := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H ∧ Adequate H ℓ) →
    Simple (scalarExtension (base V) r).range →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    Potential.Polarization.TotallyOdd D (MonoidHom.id (GK K))
      (scalarExtension (base V) r) (Potential.Polarization.extended μ) →
    OrdinarySeed Y A D r (specialCharacter μ) →
      LiftedHecke Y A D r

theorem OrdinaryAtGoodPrimes.lift (H : OrdinaryAtGoodPrimes Y A)
    (l : LocalClassification Y) (E : ArtinInputs.{u}) (J : FinitePairs.FunctionalAttachment Φ₀ Y A) :
    OrdinaryOnForms Y A J := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  have hu := H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd
    (hres.hecke l E).seed
  exact hu.output l hodd.2.1 ht
end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPointwise (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryAtGoodPrimes (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromPointwise.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_hecke_congruences : Boston.Inertial.{u,u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  torsion_from_pointwise_periods d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    (A.attach hr hL.1 E (fun K _ _ ↦ (E₁.split K).quotients))
    S T₀ g c' a₀ (r.lift hL.1 E hr) e M

theorem away_from_hecke_congruences : Boston.FiniteImage.{u,u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  away_from_pointwise_periods d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    (A.attach hr hL.1 E (fun K _ _ ↦ (E₁.split K).quotients))
    S T₀ g c' a₀ (r.lift hL.1 E hr) e M

theorem statements_from_hecke_congruences : Boston.FullResults.{u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  statements_from_pointwise_periods d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    (A.attach hr hL.1 E (fun K _ _ ↦ (E₁.split K).quotients))
    S T₀ g c' a₀ (r.lift hL.1 E hr) e M

theorem witt_from_hecke_congruences : Deformation.FullWittCorollary.{u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  witt_from_pointwise_periods d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    (A.attach hr hL.1 E (fun K _ _ ↦ (E₁.split K).quotients))
    S T₀ g c' a₀ (r.lift hL.1 E hr) e M
end BUFM.PositiveBG

end



end
