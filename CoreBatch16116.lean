import TransitionMaps
import CoreBatch10462
import CoreBatch16112
import CoreBatch16113
import BUFM.DualCoefficients


-- IntegralFibreAction
section





/-! # The continuous stalk representation over any smooth parameter -/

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

open Meridians.ComplexPoints PadicInt BUFM.PositiveBG
namespace SeparateLevels

variable {β : AlgebraicClosure L →+* ℂ} {V : Compass.Integral m W}
    {E : Type u} [Field E] [NumberField E] [Algebra L E]
    {u₀ : FieldView L E} {t : E} {ht : t^m ≠ 1}


namespace Level
open FibrePairs

variable (T : Level β V p a) (η : Between u₀ t ht)

omit [NumberField E] [Fintype W] [DecidableEq W] in
theorem transported (h : T.hasAddition) :
    let B := GroundLine.changeBase p (chosen L m) T.V
    ∃ δ : FibrePairs.square B ⟶ B, ∀ v w,
      T.label η (v+w) = push δ (FibrePairs.pair B (T.label η v) (T.label η w)) := by
  let B := GroundLine.changeBase p (chosen L m) T.V
  obtain ⟨δ,hd⟩ := h
  refine ⟨δ,fun v w ↦ ?_⟩
  change η.send B (T.zero (v+w)) =
    push (B:=FibrePairs.square B) (C:=B) δ (FibrePairs.pair B (η.send B (T.zero v)) (η.send B (T.zero w)))
  rw [hd]
  exact FibrePairs.natural B (ht:=initial L m) (hs:=ht) (fun D ↦ η.send D)
    (fun j x ↦ η.natural j x) δ (T.zero v) (T.zero w)

def finiteAction (h : T.hasAddition) : GK E →* Matrix W W (ZMod (p^a)) :=
  FibrePairs.columns (T.label η) (T.transported η h).choose (T.transported η h).choose_spec

omit [NumberField E] in
theorem on_vectors (h : T.hasAddition) (g : GK E) (v) :
    T.action η g v = T.finiteAction η h g *ᵥ v :=
  FibrePairs.matrix_orbit (T.label η) (T.transported η h).choose
    (T.transported η h).choose_spec g v

omit [NumberField E] in
theorem on_entries (h : T.hasAddition) (i j : W) :
    IsLocallyConstant fun g ↦ T.finiteAction η h g i j :=
  (FibrePairs.orbit_lc (T.label η) (Pi.single j 1)).comp (fun x ↦ x i)

end Level
namespace Levels

open ResidueColumns

structure Tower (T : Levels β V p) : Prop where
  transitions : T.Transitions
  addition : ∀ a ha, (T a ha).hasAddition

namespace Tower
variable {T : Levels β V p} (c : T.Tower) (η : Between u₀ t ht)

def finiteSystem : PositiveLevels (GK E) W p where
  r a ha := (T a ha).finiteAction η (c.addition a ha)
  lc a ha i j := (T a ha).on_entries η (c.addition a ha) i j
  complete := Transitions.along c.transitions η

def stalk : GK E →* Matrix W W ℤ_[p] := (c.finiteSystem η).representation

theorem continuous (i j : W) : Continuous fun g ↦ c.stalk η g i j :=
  (c.finiteSystem η).continuous i j

theorem agrees (g : GK E) : T.inFibre η g (c.stalk η g) := by
  intro a ha v
  change (T a ha).action η g v =
    (toZModPow a).mapMatrix ((c.finiteSystem η).representation g) *ᵥ v
  rw [(c.finiteSystem η).reduction g a ha]
  exact (T a ha).on_vectors η (c.addition a ha) g v

theorem entries (g : GK E) : T.entries η g (c.stalk η g) :=
  (c.agrees η g).entries

include c in
theorem recovers : T.recovers := by
  constructor
  · intro g
    obtain ⟨A,hA⟩ := Transitions.origin c.transitions g
    refine ⟨A,fun a ha v ↦ ?_⟩
    change (T a ha).origin g v = (toZModPow a).mapMatrix A *ᵥ v
    rw [hA a ha]
    exact (c.addition a ha).linear _ g v
  intro E _ _ _ u₀ t ht η
  exact ⟨c.stalk η,c.continuous η,c.agrees η⟩

end Tower
end Levels
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- ResidueTrace
section



/-! # From fixed-point counts modulo powers of p to the integral trace identity -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F}

open Pullbacks PadicInt Twist.FixedChart

/-- Only an equality in the finite coefficient ring is required. -/
def CountTest {k : ℕ} (m q : ℕ) (x : F) (w : G → Twist I F)
    (X : Matrix V V (ZMod k)) (b : G → Matrix V V ℤ) : Prop :=
  IsAlgClosed F → Fintype.card I = m → Nonsingular I m x →
    ∀ (l : List (Option G)) (T : Twist I F) (r : ℕ), 0 < r →
      T.Homogeneous r → T.Everywhere → T.Preserves m x r →
      (∀ {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B),
        applyWord w q φ y l = T.extend r φ y) →
      (∀ i : I, Module.Finite F (RingAt T m x r i) ∧ Algebra.Etale F (RingAt T m x r i)) →
      Finite (Points T m x r) → (Nat.card (Points T m x r) : ZMod k) =
        number X (fun g ↦ (Int.castRingHom (ZMod k)).mapMatrix (b g)) (m-2) q l

variable {p : ℕ} [Fact p.Prime] {A : Matrix V V ℤ_[p]} {b : G → Matrix V V ℤ}

theorem EtaleTrace.of_counts (hn : Odd (m-2))
    (h : ∀ a : ℕ, 0 < a → CountTest m q x w ((toZModPow a).mapMatrix A) b) :
    Nonempty (EtaleTrace m q x w ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix A)
      (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (b g))) := by
  refine ⟨⟨TraceGrading.model _ _ hn q,?_⟩⟩
  intro hc hi hs l D r hr hm he hp ew ht hf
  have result : (Nat.card (Points D m x r) : ℤ_[p]) =
      integralNumber A b (m-2) q l := by
    apply ext_of_toZModPow.mp
    intro a
    by_cases ha : 0 < a
    · rw [map_natCast,map_integralNumber]
      exact h a ha hc hi hs l D r hr hm he hp ew ht hf
    have : a = 0 := by omega
    subst a
    haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  rw [Pullbacks.formula _ hn,← map_integralNumber,← result,map_natCast]

end BUFM.PositiveBG.Hypersurface.Geometric

end
end


-- ResidueFibres
section



/-! # Finite trace tests at zero and in the two moving families -/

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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
open Geometric PadicInt
attribute [local instance] Middle.movingResidue Middle.fullResidue
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 720000

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {X : Compass.Integral D.m O.W}
    {T : Levels β X p}

def Operators.countAtZero (O : Operators e hz) {k : ℕ} (A : Matrix O.W O.W (ZMod k))
    {v : Place N} (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact CountTest D.m (Primes.norm v)
    (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e))) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ z))

def Operators.countMoving (O : Operators e hz) {β t : K} {v : Place K} {k : ℕ}
    (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (A : Matrix O.W O.W (ZMod k)) :
    Prop := by
  haveI := res_max v
  exact CountTest D.m (Primes.norm v) r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hb r.good)
        (anchor_primitive hz) ∘ z.val))

def oddAtZero (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∃ B, ∀ a ha, (T a ha).integralAtInfinity B ∧
    (T a ha).cupFunction O.J.val ∧
    (T a ha).restrictedOperators (labelledRoot Q.subfield.toRingHom) O.a ∧
    ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
      O.countAtZero ((T a ha).columns (Q.emb z.φ⁻¹)) hv

theorem oddAtZero.central (c : T.Tower) (h : oddAtZero O Q T) :
    oddCentral O Q T := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,fun a ha ↦ ⟨(h a ha).1,c.addition a ha,(h a ha).2.1,(h a ha).2.2.1,?_⟩⟩
  intro z hp hv
  obtain ⟨Y,hY⟩ := Levels.Transitions.origin c.transitions (Q.emb z.φ⁻¹)
  refine ⟨Y,fun i j ↦ congrArg (fun A ↦ A i j) (hY a ha),?_⟩
  have hl := Hypersurface.slot_dimension D
  have ho := D.odd
  have hn : Odd (D.m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  haveI := res_max z.v
  refine EtaleTrace.of_counts hn ?_
  intro b hb
  rw [hY b hb]
  exact (h b hb).2.2.2 z hp hv

def oddAtPoints (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∀ a ha, O.countMoving ht' r (Recovered.columns ((T a ha).action η (Q'.emb z.φ⁻¹)))

omit [NumberField N] in
theorem oddAtPoints.precision (c : T.Tower) (h : oddAtPoints O Q T) :
    OddPrecision O Q T := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  let η := Between.chosenPath w z hx
  refine ⟨η,?_⟩
  dsimp only
  intro v hp r a ha
  obtain ⟨Y,hY⟩ := Levels.Transitions.along c.transitions η (Q'.emb v.φ⁻¹)
  refine ⟨Y,fun i j ↦ congrArg (fun A ↦ A i j) (hY a ha),?_⟩
  have hl := Hypersurface.slot_dimension D
  have ho := D.odd
  have hn : Odd (D.m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  haveI := res_max v.v
  refine EtaleTrace.of_counts hn ?_
  intro b hb
  rw [hY b hb]
  exact h w Q' hH hK hs z hx v hp r b hb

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

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PadicInt
open ComplexPoints
open Levels.Transport
variable [NumberField K] {β : AlgebraicClosure K →+* ℂ} {X : Compass.Integral m C.W} {T : Levels β X p}


def evenAtPoints {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      let η := Between.chosenPath Y x hx
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∀ a ha, Hypersurface.Geometric.CountTest m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (Recovered.columns ((T a ha).action η z.φ⁻¹))
            (fun g ↦ C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))

theorem evenAtPoints.precision (hm : 2 < m) (ho : Odd m) {hω : IsPrimitiveRoot ω m}
    (c : T.Tower) (h : evenAtPoints (C:=C) T hω) :
    EvenPrecision (C:=C) T hω := by
  intro L _ _ _ Y hr x hx
  let η := Between.chosenPath Y x hx
  refine ⟨η,?_⟩
  intro z hp r a ha
  obtain ⟨D,hD⟩ := Levels.Transitions.along c.transitions η z.φ⁻¹
  refine ⟨D,fun i j ↦ congrArg (fun A ↦ A i j) (hD a ha),?_⟩
  have hn : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  refine Hypersurface.Geometric.EtaleTrace.of_counts hn ?_
  intro b hb
  rw [hD b hb]
  exact h Y hr x hx z hp r b hb

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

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

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

open Hypersurface Completions
open GoodPencil
open Geometric
open scoped BigOperators

variable {r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ} {φ : K →+* AlgebraicClosure L}
    {J : Matrix W W ℤ} {T : Levels β V p}

namespace Levels
def fermatAtZero (T : Levels β V p) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) (J : Matrix W W ℤ) : Prop :=
  ∃ B, ∀ a ha, (T a ha).integralAtInfinity B ∧
    (T a ha).cupFunction J ∧
    (T a ha).restrictedOperators (labelledRoot φ) r₁ ∧
    ∀ z : Frobenius L, z.v ∉ Reduction.atPrime L p → z.v ∉ Reduction.atPrime L m →
      fixesRoots m z.φ⁻¹ →
        CountTest m (Primes.norm z.v) 0 (residueAction z φ)
          ((T a ha).columns z.φ⁻¹) (fun t ↦ r₁ t)

theorem fermatAtZero.comparisons (hl : 2 < m) (ho : Odd m)
    (c : T.Tower) (h : T.fermatAtZero φ r₁ J) : T.fermatComparisons φ r₁ J := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,fun a ha ↦ ⟨(h a ha).1,c.addition a ha,(h a ha).2.1,(h a ha).2.2.1,?_⟩⟩
  intro z hp hv hf
  obtain ⟨Y,hY⟩ := Levels.Transitions.origin c.transitions z.φ⁻¹
  refine ⟨Y,fun i j ↦ congrArg (fun A ↦ A i j) (hY a ha),?_⟩
  have hn : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  refine EtaleTrace.of_counts hn ?_
  intro b hb
  rw [hY b hb]
  exact (h b hb).2.2.2 z hp hv hf

end Levels
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- TwistedFermat
section


/-! # A single twisted trace before the construction of reduction maps -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F}

open Pullbacks PadicInt Twist.FixedChart

/-- Work in the finite coefficient ring, without a compatible lift to any other precision. -/
theorem CountTest.one [IsAlgClosed F] {k : ℕ} {X : Matrix V V (ZMod k)}
    {A : G → Matrix V V ℤ} (h : CountTest m q x w X A)
    (hm : Fintype.card I = m) (hn : Nonsingular I m x)
    (e : normalized true w) (t : G) (hp : (w t).Projective true m x (q ^ 1)) :
    (X * (Int.castRingHom (ZMod k)).mapMatrix (A t)).trace =
      (((∑ j ∈ Finset.range (m-2+1), (q:ℤ)^j) -
        (Nat.card ((w t).geometric m x q) : ℤ) : ℤ) : ZMod k) := by
  have h₁ := h inferInstance hm hn (twists true 1 t) (w t) (q^1)
    hp.positive hp.homogeneous hp.everywhere hp.preserves (evaluation e t q 1)
    (fun _ ↦ Twist.FixedChart.etale hp.transverse) (Twist.FixedChart.finite hp.transverse)
  rw [Nat.card_congr (Twist.FixedChart.compare (T:=w t) (x:=x) (r:=q^1) hm)] at h₁
  change (Nat.card ((w t).geometric m x (q^1)) : ZMod k) =
    number X (fun g ↦ (Int.castRingHom (ZMod k)).mapMatrix (A g)) (m-2) q
      [some t,none] at h₁
  simp only [number,lengthOfFrobenius,word,one_mul,zero_add,pow_one] at h₁
  rw [Int.cast_sub,Int.cast_sum]
  simp only [Int.cast_natCast,Int.cast_pow]
  rw [h₁, sub_sub_cancel]

end BUFM.PositiveBG.Hypersurface.Geometric
end

/-! # Integral twists from separate Fermat covers at each exponent -/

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

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

open Hypersurface Completions
open GoodPencil
open Geometric
open scoped BigOperators

variable {r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ} {φ : K →+* AlgebraicClosure L}
    {J : Matrix W W ℤ} {T : Levels β V p}

namespace Levels

theorem fermatAtZero.separate (hm : Fintype.card α = m)
    (add : ∀ a ha, (T a ha).hasAddition) (h : T.fermatAtZero φ r₁ J) :
    T.atFermat φ r₁ J := by
  obtain ⟨B,H⟩ := h
  refine ⟨⟨B,fun a ha ↦ (H a ha).1⟩,fun a ha ↦
    ⟨add a ha,(H a ha).2.1,(H a ha).2.2.1⟩,?_⟩
  intro z hp hz hg t
  refine ⟨fermatNumber m (Primes.norm z.v) (residueAction z φ t),fun a ha ↦ ?_⟩
  haveI := res_max z.v
  letI := res_finite z.v
  letI := Ideal.Quotient.field z.v.val

  have hP := Twist.diagonal_projective (m:=m) (Mirror.down z) (0 : residueAt z.v)
    (show 0 < 1 by decide) (atResidue z φ ∘ t) (.inl (map_zero _))
  rw [map_zero] at hP
  have hx : (0:Mirror.geometric z)^m ≠ 1 := by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one
  have hn := jacobian hm (degree_nonzero (Mirror.down z) hz) hx

  have he := ((H a ha).2.2.2 z hp hz hg).one hm hn (fun _ _ ↦ rfl) t hP
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun ((add a ha).linear _ z.φ⁻¹ (fun j ↦ (r₁ t j i : ZMod (p^a)))) i

end Levels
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

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
open Geometric PadicInt
attribute [local instance] Middle.movingResidue Middle.fullResidue
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 720000

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {X : Compass.Integral D.m O.W}
    {T : Levels β X p}


theorem countAtZero_value (O : Operators e hz) {v : Place N}
    (hv : v ∉ atPrime N D.m) (t : Slots (labels D e) → rootsOfUnity D.m N) :
    ∃ b : ℤ, ∀ {k : ℕ} (X : Matrix O.W O.W (ZMod k)), O.countAtZero X hv →
      (X * (Int.castRingHom (ZMod k)).mapMatrix (O.a t)).trace = (b : ZMod k) := by
  haveI := res_max v
  letI := res_finite v
  letI := Ideal.Quotient.field v.val
  let f := algebraMap (residueAt v) (AlgebraicClosure (residueAt v))
  let a := matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz)
  let g := a.symm ∘ t
  let A : Twist (Slots (labels D e)) (AlgebraicClosure (residueAt v)) :=
    Hypersurface.diagonal g
  refine ⟨fermatNumber D.m (Primes.norm v) A,fun {k} X h ↦ ?_⟩
  have hm := slot_count (admissible D e).injective
  have hP := Twist.diagonal_projective (m:=D.m) f (0 : residueAt v)
    (show 0 < 1 by decide) g (.inl (map_zero _))
  rw [map_zero] at hP
  have hx : (0:AlgebraicClosure (residueAt v))^D.m ≠ 1 := by
    rw [zero_pow (NeZero.ne D.m)]; exact zero_ne_one
  have hn := jacobian hm (degree_nonzero f hv) hx

  have ht : a ∘ g = t := funext fun i ↦ a.apply_symm_apply (t i)
  unfold Operators.countAtZero at h
  have H := h.one hm hn (fun _ _ ↦ rfl) g hP
  change (X * (Int.castRingHom (ZMod k)).mapMatrix (O.a (a ∘ g))).trace =
    (fermatNumber D.m (Primes.norm v) A : ZMod k) at H
  rw [ht] at H
  exact H

theorem oddAtZero.separate (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (add : ∀ a ha, (T a ha).hasAddition) (h : oddAtZero O Q T) :
    T.atFermat Q.subfield.toRingHom O.a O.J.val := by
  obtain ⟨B,h⟩ := h
  refine ⟨⟨B,fun a ha ↦ (h a ha).1⟩,fun a ha ↦
    ⟨add a ha,(h a ha).2.1,(h a ha).2.2.1⟩,?_⟩
  intro z hp hv hf t
  obtain ⟨f,he,_,hg⟩ := fixedAbove Q hr hn d hz z hf
  have hw := awayAbove he hv
  obtain ⟨b,hb⟩ := countAtZero_value O hw t
  refine ⟨b,fun a ha ↦ ?_⟩
  have H := hb _ ((h a ha).2.2.2 f (awayAbove he hp) hw)
  rw [hg] at H
  refine Eq.trans ?_ H
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun ((add a ha).linear _ z.φ⁻¹ (fun j ↦ (O.a t j i : ZMod (p^a)))) i

end CharacterPair
end BUFM.PositiveBG
end

end


-- TangentWord
section



/-! # The first-order fixed point test for a word in Frobenius and symmetries -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 310000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q r : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F} {l : List (Option G)}
    {T : Twist I F}

open Pullbacks PadicInt Twist.FixedChart

namespace FixedWord
open BUFM.Jet

/-- Fixed points with the chosen homogeneous coordinate normalized to one. -/
def chart (w : G → Twist I F) (q m : ℕ) (x : F) (l : List (Option G))
    (i : I) (y : I → Numbers F) : Prop :=
  y i = 1 ∧ Twist.form m (algebraMap F (Numbers F) x) y = 0 ∧
    ∃ c : (Numbers F)ˣ, applyWord w q (algebraMap F (Numbers F)) y l = c • y

def stationary (w : G → Twist I F) (q m : ℕ) (x : F) (l : List (Option G)) : Prop :=
  ∀ (i : I) (y z : I → Numbers F), chart w q m x l i y → chart w q m x l i z →
    (∀ a, red F (y a) = red F (z a)) → y = z

theorem nil_kernel (F : Type t) [Field F] : IsNilpotent (RingHom.ker (red F)) := by
  refine ⟨2,(pow_two (RingHom.ker (red F))).trans ?_⟩
  apply eq_bot_iff.mpr
  apply Ideal.mul_le.mpr
  intro a ha b hb
  obtain ⟨c,rfl⟩ := ((BUFM.Jet.square F).exactness a).mp ha
  obtain ⟨d,rfl⟩ := ((BUFM.Jet.square F).exactness b).mp hb
  exact (BUFM.Jet.square F).square c d

omit [DecidableEq I] in
theorem stationary_of_etale
    (ew : ∀ {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B),
        applyWord w q φ y l = T.extend r φ y)
    (ht : ∀ i : I, Module.Finite F (RingAt T m x r i) ∧ Algebra.Etale F (RingAt T m x r i)) :
    stationary w q m x l := by
  intro i y z hy hz he
  obtain ⟨hy,hfy,c,hc⟩ := hy
  obtain ⟨hz,hfz,d,hd⟩ := hz
  rw [ew] at hc hd
  obtain ⟨f,hf,_⟩ := realize hy hfy hc
  obtain ⟨g,hg,_⟩ := realize hz hfz hd
  let ρ := TrivSqZeroExt.fstHom F F F
  haveI := (ht i).2
  have e : ρ.comp f = ρ.comp g := by
    apply ext_coordinates
    funext j
    change red F (coordinates (sectionOf f) j) = red F (coordinates (sectionOf g) j)
    rw [hf,hg,he j]
  have eq := Algebra.FormallyUnramified.lift_unique' ρ (nil_kernel F) f g e
  rw [← hf,← hg,eq]

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- ProjectiveWord
section


/-! # Geometric fixed points without an auxiliary equation -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 310000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q r : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F} {l : List (Option G)}
    {T : Twist I F}

open Pullbacks PadicInt Twist.FixedChart

namespace FixedWord
open BUFM.Jet

/-- Projective fixed points on the geometric fibre. -/
def locus (w : G → Twist I F) (q m : ℕ) (x : F) (l : List (Option G)) :=
  {z : Projectivization F (I → F) // ∃ (y : I → F) (hy : y ≠ 0)
    (ht : applyWord w q (algebraMap F F) y l ≠ 0), (∑ i, y i ^ m) = (m:F)*x*∏ i, y i ∧
      Projectivization.mk F y hy = z ∧
      Projectivization.mk F (applyWord w q (algebraMap F F) y l) ht = z}

omit [DecidableEq I] in
theorem locus_eq (ew : ∀ {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B),
        applyWord w q φ y l = T.extend r φ y) :
    locus w q m x l = T.geometric m x r := by
  unfold locus
  simp only [ew]
  rfl

def comparePoints (hm : Fintype.card I = m)
    (ew : ∀ {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B),
        applyWord w q φ y l = T.extend r φ y) :
    Twist.FixedChart.Points T m x r ≃ locus w q m x l :=
  (Twist.FixedChart.compare hm).trans (Equiv.cast (locus_eq ew).symm)

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- GeometricCount
section


/-! # A fixed point formula on the projective fibre itself -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 310000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q r : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F} {l : List (Option G)}
    {T : Twist I F}

open Pullbacks PadicInt Twist.FixedChart

namespace FixedWord
open BUFM.Jet

/-- The count uses only the word itself, the projective fibre and the matrices
acting on cohomology. Rigidity is tested at the geometric points. -/
def counts {k : ℕ} (m q : ℕ) (x : F) (w : G → Twist I F)
    (X : Matrix V V (ZMod k)) (b : G → Matrix V V ℤ) : Prop :=
  IsAlgClosed F → Fintype.card I = m → Nonsingular I m x →
    ∀ l : List (Option G), Finite (locus w q m x l) → stationary w q m x l →
      (Nat.card (locus w q m x l) : ZMod k) =
        number X (fun g ↦ (Int.castRingHom (ZMod k)).mapMatrix (b g)) (m-2) q l

variable {k : ℕ} {X : Matrix V V (ZMod k)} {b : G → Matrix V V ℤ}

theorem counts.test (h : counts m q x w X b) : CountTest m q x w X b := by
  intro ha hm hs l T r _ _ _ _ ew ht hf
  let e := comparePoints (m:=m) (x:=x) (l:=l) (T:=T) (w:=w) (q:=q) (r:=r) hm ew
  rw [Nat.card_congr e]
  exact h ha hm hs l (Finite.of_equiv _ e) (stationary_of_etale ew ht)

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- NoTangent
section


/-! # Detection of finite étale algebras by their first-order points -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric.FirstOrder
open BUFM.Jet
open scoped Classical
universe t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 360000

variable {F A : Type t} [Field F] [CommRing A] [Algebra F A]

def unique (F A : Type t) [Field F] [CommRing A] [Algebra F A] : Prop :=
  ∀ f g : A →ₐ[F] Numbers F, (∀ x, red F (f x) = red F (g x)) → f = g

theorem no_derivation (h : unique F A) {B : Type t} [Field B]
    [Algebra F B] [Algebra A B] [IsScalarTower F A B]
    (φ : B →ₐ[F] F) (d : Derivation F A B) : d = 0 := by
  let ψ := φ.comp (IsScalarTower.toAlgHom F A B)
  let δ : BUFM.Conormal.Differential (algebraMap F A) ψ.toRingHom :=
    { d := (φ.toRingHom.toAddMonoidHom).comp d.toLinearMap.toAddMonoidHom
      base := by
        intro z
        change φ (d (algebraMap F A z)) = 0
        rw [d.map_algebraMap,map_zero]
      leibniz := by
        intro x y
        change φ (d (x*y)) =
          φ (algebraMap A B x) * φ (d y) + φ (algebraMap A B y) * φ (d x)
        rw [d.leibniz,Algebra.smul_def,Algebra.smul_def,map_add,map_mul,map_mul] }
  let f : A →ₐ[F] Numbers F :=
    { Jet.combine δ with
      commutes' := by
        intro a
        change Jet.combine δ (algebraMap F A a) = _
        apply TrivSqZeroExt.ext
        · exact ψ.commutes a
        · exact δ.base a }
  let g := (TrivSqZeroExt.inlAlgHom F F F).comp ψ
  have e := h f g (fun x ↦ rfl)
  ext x
  apply φ.injective
  have he := congrArg (coef F) (DFunLike.congr_fun e x)
  change φ (d x) = φ 0
  rw [map_zero]
  exact he


end BUFM.PositiveBG.Hypersurface.Geometric.FirstOrder
end

end


-- WordFrobenius
section


/-! # Rigidity for every word containing Frobenius -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 310000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q r : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F} {l : List (Option G)}
    {T : Twist I F}

open Pullbacks PadicInt Twist.FixedChart

namespace FixedWord
open BUFM.Jet

omit [Fintype I] [DecidableEq I] in
theorem residual (w : G → Twist I F) (q : ℕ) (y : I → Numbers F)
    (l : List (Option G)) (i : I) :
    red F (applyWord w q (algebraMap F (Numbers F)) y l i) =
      applyWord w q (algebraMap F F) (fun a ↦ red F (y a)) l i := by
  induction l generalizing i with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | none => rw [applyWord,applyWord,map_pow,ih]
    | some g =>
      simp only [applyWord,Twist.extend,map_mul,map_pow,ih]
      rfl

theorem dual_power {q : ℕ} (hq : (q : F) = 0)
    {x y : Numbers F} (h : red F x = red F y) : x ^ q = y ^ q := by
  have hd : red F (x - y) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨c,e⟩ := ((BUFM.Jet.square F).exactness _).mp hd
  have h₂ : (x-y)^2 = 0 := by rw [pow_two,← e]; exact (BUFM.Jet.square F).square _ _
  have hq' : (q : Numbers F) = 0 := by rw [← map_natCast (inc F), hq,map_zero]
  simpa only [add_sub_cancel] using power_on_square_zero y (x-y) h₂ hq'

omit [Fintype I] [DecidableEq I] in
theorem collapse (w : G → Twist I F) (hq : (q : F) = 0)
    {y z : I → Numbers F} (he : ∀ a, red F (y a) = red F (z a))
    (hl : 0 < lengthOfFrobenius l) :
    applyWord w q (algebraMap F (Numbers F)) y l =
      applyWord w q (algebraMap F (Numbers F)) z l := by
  induction l with
  | nil => exact False.elim (lt_irrefl _ hl)
  | cons s l ih =>
    cases s with
    | none =>
      funext i
      rw [applyWord,applyWord]
      exact dual_power hq (by rw [residual,residual,funext he])
    | some g => rw [applyWord,applyWord,ih hl]

omit [DecidableEq I] in
theorem positive (hq : (q : F) = 0) (hl : 0 < lengthOfFrobenius l) :
    stationary w q m x l := by
  intro i y z hy hz he
  obtain ⟨hy,_,c,hc⟩ := hy
  obtain ⟨hz,_,d,hd⟩ := hz
  have e := hc.symm.trans ((collapse w hq he hl).trans hd)
  have e' : c = d := by
    apply Units.ext
    simpa only [Units.smul_def,Pi.smul_apply,smul_eq_mul,hy,hz,mul_one] using congrFun e i
  rw [e'] at e
  exact (MulAction.injective d) e

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- SimpleDifferentials
section


/-! # Differentials detected at closed points -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric.FirstOrder
open BUFM.Jet
open scoped Classical
universe t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 360000

variable {F A : Type t} [Field F] [CommRing A] [Algebra F A]

theorem simple_factor {M : Type t} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Nontrivial M] :
    ∃ I : Ideal A, I.IsMaximal ∧ ∃ p : M →ₗ[A] A ⧸ I, Function.Surjective p := by
  obtain ⟨N,hn,_⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Submodule A M)).resolve_left bot_ne_top
  obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hn)
  exact ⟨I,hI,e.toLinearMap.comp N.mkQ,e.surjective.comp (Submodule.mkQ_surjective N)⟩

theorem unramified [IsAlgClosed F] [Algebra.FiniteType F A] (h : unique F A) :
    Algebra.FormallyUnramified F A := by
  constructor
  rw [← not_nontrivial_iff_subsingleton]
  intro ht
  letI := ht
  obtain ⟨I,hI,p,hp⟩ := simple_factor (A:=A) (M:=KaehlerDifferential F A)
  letI := Ideal.Quotient.field I
  letI := finite_of_finite_type_of_isJacobsonRing F (A ⧸ I)
  let φ : (A ⧸ I) →ₐ[F] F := IsAlgClosed.lift
  have hz : p = 0 := by
    apply (KaehlerDifferential.linearMapEquivDerivation F A).injective
    rw [map_zero]
    exact no_derivation h φ _
  obtain ⟨y,hy⟩ := hp 1
  rw [hz,LinearMap.zero_apply] at hy
  exact zero_ne_one hy

theorem finite_etale [IsAlgClosed F] [Algebra.FiniteType F A] (h : unique F A) :
    Module.Finite F A ∧ Algebra.Etale F A := by
  letI := unramified h
  exact Twist.FixedChart.etale_of_unramified _

end BUFM.PositiveBG.Hypersurface.Geometric.FirstOrder
end

end


-- ChartCriterion
section



/-! # The finite étale criterion on the fixed point charts -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 310000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q r : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F} {l : List (Option G)}
    {T : Twist I F}

open Pullbacks PadicInt Twist.FixedChart

namespace FixedWord
open BUFM.Jet

omit [DecidableEq I] in
theorem unique_lift (ew : ∀ {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B),
        applyWord w q φ y l = T.extend r φ y)
    (h : stationary w q m x l) (i : I) : FirstOrder.unique F (RingAt T m x r i) := by
  intro f g e
  obtain ⟨a,b,c,d,_⟩ := as_point f
  obtain ⟨a',b',c',d',_⟩ := as_point g
  apply ext_coordinates
  refine h i _ _ ⟨a,b,c,?_⟩ ⟨a',b',c',?_⟩ (fun j ↦ e _)
  · rw [ew,d]
  · rw [ew,d']

omit [DecidableEq I] in
theorem stationary_iff [IsAlgClosed F]
    (ew : ∀ {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B),
        applyWord w q φ y l = T.extend r φ y) :
    stationary w q m x l ↔
      ∀ i : I, Module.Finite F (RingAt T m x r i) ∧ Algebra.Etale F (RingAt T m x r i) :=
  ⟨fun h i ↦ FirstOrder.finite_etale (unique_lift ew h i),stationary_of_etale ew⟩

omit [DecidableEq I] in
theorem finite_locus [IsAlgClosed F] (hm : Fintype.card I = m)
    (ew : ∀ {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B),
        applyWord w q φ y l = T.extend r φ y)
    (h : stationary w q m x l) : Finite (locus w q m x l) := by
  haveI : ∀ i, Finite (Point T m x r i) := fun i ↦ by
    haveI := ((stationary_iff ew).mp h i).1
    exact Finite.algHom _ _ _
  letI : Finite (Twist.FixedChart.Points T m x r) := by unfold Twist.FixedChart.Points; infer_instance
  exact Finite.of_equiv _ (comparePoints hm ew)

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- MonomialWord
section


/-! # The canonical homogeneous map and finiteness of its stationary points -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 310000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q r : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F} {l : List (Option G)}
    {T : Twist I F}

open Pullbacks PadicInt Twist.FixedChart

namespace FixedWord
open BUFM.Jet

/-- Compose at the level of homogeneous coordinates, recording the scalar
outside the power. -/
def monomial (w : G → Twist I F) (q : ℕ) : List (Option G) → Twist I F
  | [] => ⟨fun _ ↦ 1,fun _ ↦ 1,id⟩
  | none :: l =>
      let T := monomial w q l
      ⟨fun i ↦ (T.post i)^q,T.pre,T.index⟩
  | some g :: l =>
      let T := monomial w q l
      let D := w g
      ⟨fun i ↦ D.post i * (D.pre i * T.post (D.index i)),
       T.pre ∘ D.index,T.index ∘ D.index⟩

omit [Fintype I] [DecidableEq I] in
theorem evaluated {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B) :
    applyWord w q φ y l =
      (monomial w q l).extend (q ^ lengthOfFrobenius l) φ y := by
  induction l with
  | nil => funext i; simp [applyWord,monomial,Twist.extend,lengthOfFrobenius]
  | cons s l ih =>
    cases s with
    | none =>
      funext i
      simp only [applyWord,ih,monomial,Twist.extend,lengthOfFrobenius,pow_succ,pow_mul,
        mul_pow,map_pow]
    | some g =>
      funext i
      simp only [applyWord,ih,monomial,Twist.extend,lengthOfFrobenius,pow_one,
        map_mul,mul_assoc,Function.comp_apply]

omit [DecidableEq I] in
theorem geometric_finite [IsAlgClosed F] (hm : Fintype.card I = m)
    (h : stationary w q m x l) : Finite (locus w q m x l) :=
  finite_locus hm evaluated h

omit [DecidableEq I] in
theorem positive_finite [IsAlgClosed F] (hm : Fintype.card I = m) (hq : (q : F) = 0)
    (hl : 0 < lengthOfFrobenius l) : Finite (locus w q m x l) :=
  geometric_finite hm (positive hq hl)

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- RationalTraceFormula
section


/-! # From the rational cohomological trace formula to finite-level counts -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 310000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q r : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F} {l : List (Option G)}
    {T : Twist I F}

open Pullbacks PadicInt Twist.FixedChart

namespace FixedWord
open BUFM.Jet

variable {p a : ℕ} [Fact p.Prime] {X : Matrix V V (ZMod (p^a))}
    {b : G → Matrix V V ℤ}

abbrev rational (p : ℕ) [Fact p.Prime] (M : Matrix V V ℤ_[p]) :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M

/-- The chart condition on the particular endomorphism, written with its
canonical power and coordinate formula. -/
def etale (w : G → Twist I F) (q m : ℕ) (x : F) (l : List (Option G)) : Prop :=
  ∀ i : I, Algebra.Etale F (RingAt (monomial w q l) m x (q ^ lengthOfFrobenius l) i)

omit [DecidableEq I] in
theorem etale_of_stationary [IsAlgClosed F] (h : stationary w q m x l) :
    etale w q m x l :=
  fun i ↦ ((stationary_iff evaluated).mp h i).2

omit [DecidableEq I] in
theorem etale_of_frobenius [IsAlgClosed F] (hq : (q : F) = 0)
    (hl : 0 < lengthOfFrobenius l) : etale w q m x l :=
  etale_of_stationary (positive hq hl)

def formula (p a m q : ℕ) [Fact p.Prime] (x : F) (w : G → Twist I F)
    (X : Matrix V V (ZMod (p^a))) (b : G → Matrix V V ℤ) : Prop :=
  IsAlgClosed F → Fintype.card I = m → Nonsingular I m x →
    ∃ (Y : Matrix V V ℤ_[p]) (d : G → Matrix V V ℤ_[p]),
      (toZModPow a).mapMatrix Y = X ∧
      (∀ g, (toZModPow a).mapMatrix (d g) = (Int.castRingHom (ZMod (p^a))).mapMatrix (b g)) ∧
      ∃ C : Pullbacks (m-2) q (rational p Y) (fun g ↦ rational p (d g)),
        ∀ l : List (Option G), etale w q m x l →
          (Nat.card (locus w q m x l) : ℚ_[p]) = C.alternating l

omit [Fintype I] [DecidableEq I] in
theorem reduction {Y : Matrix V V ℤ_[p]} {d : G → Matrix V V ℤ_[p]} {k n : ℕ}
    (hX : (toZModPow a).mapMatrix Y = X)
    (hb : ∀ g, (toZModPow a).mapMatrix (d g) = (Int.castRingHom (ZMod (p^a))).mapMatrix (b g))
    (h : (k : ℚ_[p]) = number (rational p Y) (fun g ↦ rational p (d g)) n q l) :
    (k : ZMod (p^a)) = number X (fun g ↦ (Int.castRingHom (ZMod (p^a))).mapMatrix (b g)) n q l := by
  have e : (k : ℤ_[p]) = number Y d n q l := by
    apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
    rw [map_natCast,number_map]
    exact h
  have hm := congrArg (toZModPow a) e
  rw [map_natCast,number_map,hX,funext hb] at hm
  exact hm

theorem formula.counts (hn : Odd (m-2)) (h : formula p a m q x w X b) :
    FixedWord.counts m q x w X b := by
  intro ha hm hs l _ ht
  obtain ⟨Y,d,hX,hb,C,ht'⟩ := h ha hm hs
  apply reduction hX hb
  rw [← C.formula hn]
  exact ht' l (etale_of_stationary ht)

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- OddFixedWord
section



/-! # Projective fixed point counts for the odd-rank pencil -/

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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
open Geometric PadicInt
attribute [local instance] Middle.movingResidue Middle.fullResidue
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 720000

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {X : Compass.Integral D.m O.W}
    {T : Levels β X p}

def Operators.projectiveZero (O : Operators e hz) {k : ℕ} (A : Matrix O.W O.W (ZMod k))
    {v : Place N} (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact FixedWord.counts D.m (Primes.norm v)
    (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e))) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ z))

def Operators.projectiveMoving (O : Operators e hz) {β t : K} {v : Place K} {k : ℕ}
    (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (A : Matrix O.W O.W (ZMod k)) :
    Prop := by
  haveI := res_max v
  exact FixedWord.counts D.m (Primes.norm v) r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hb r.good)
        (anchor_primitive hz) ∘ z.val))

def oddCountZero (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∃ B, ∀ a ha, (T a ha).integralAtInfinity B ∧
    (T a ha).cupFunction O.J.val ∧
    (T a ha).restrictedOperators (labelledRoot Q.subfield.toRingHom) O.a ∧
    ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
      O.projectiveZero ((T a ha).columns (Q.emb z.φ⁻¹)) hv


def oddCountPoints (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∀ a ha, O.projectiveMoving ht' r (Recovered.columns ((T a ha).action η (Q'.emb z.φ⁻¹)))


theorem oddCountZero.test (h : oddCountZero O Q T) : oddAtZero O Q T := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,fun a ha ↦ ⟨(h a ha).1,(h a ha).2.1,(h a ha).2.2.1,?_⟩⟩
  intro z hp hv
  haveI := res_max z.v
  exact FixedWord.counts.test ((h a ha).2.2.2 z hp hv)

omit [NumberField N] in
theorem oddCountPoints.test (h : oddCountPoints O Q T) : oddAtPoints O Q T := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx η ht' f hp r a ha
  haveI := res_max f.v
  exact FixedWord.counts.test (h w Q' hH hK hs z hx f hp r a ha)
end CharacterPair
end BUFM.PositiveBG
end


end


-- OddRationalTrace
section



/-! # The rational trace on the odd pencil -/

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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
open Geometric PadicInt
attribute [local instance] Middle.movingResidue Middle.fullResidue
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 720000

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {X : Compass.Integral D.m O.W}
    {T : Levels β X p}

def Operators.rationalZero (O : Operators e hz) {p : ℕ} [Fact p.Prime] {a : ℕ} (A : Matrix O.W O.W (ZMod (p^a)))
    {v : Place N} (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact FixedWord.formula p a D.m (Primes.norm v)
    (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e))) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ z))

def Operators.rationalMoving (O : Operators e hz) {β t : K} {v : Place K} {p : ℕ} [Fact p.Prime] {a : ℕ}
    (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (A : Matrix O.W O.W (ZMod (p^a))) :
    Prop := by
  haveI := res_max v
  exact FixedWord.formula p a D.m (Primes.norm v) r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hb r.good)
        (anchor_primitive hz) ∘ z.val))

def oddRationalZero (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∃ B, ∀ a ha, (T a ha).integralAtInfinity B ∧
    (T a ha).cupFunction O.J.val ∧
    (T a ha).restrictedOperators (labelledRoot Q.subfield.toRingHom) O.a ∧
    ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
      O.rationalZero ((T a ha).columns (Q.emb z.φ⁻¹)) hv


def oddRationalPoints (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∀ a ha, O.rationalMoving ht' r (Recovered.columns ((T a ha).action η (Q'.emb z.φ⁻¹)))


theorem oddRationalZero.counts (h : oddRationalZero O Q T) : oddCountZero O Q T := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,fun a ha ↦ ⟨(h a ha).1,(h a ha).2.1,(h a ha).2.2.1,?_⟩⟩
  intro z hp hv
  haveI := res_max z.v
  have hl := Hypersurface.slot_dimension D
  have ho := D.odd
  have hn : Odd (D.m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  exact FixedWord.formula.counts hn ((h a ha).2.2.2 z hp hv)

omit [NumberField N] in
theorem oddRationalPoints.counts (h : oddRationalPoints O Q T) : oddCountPoints O Q T := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx η ht' f hp r a ha
  haveI := res_max f.v
  have hl := Hypersurface.slot_dimension D
  have ho := D.odd
  have hn : Odd (D.m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  exact FixedWord.formula.counts hn (h w Q' hH hK hs z hx f hp r a ha)
end CharacterPair
end BUFM.PositiveBG
end


end


-- EvenFixedWord
section



/-! # Projective counts for the even-rank pencil and the Fermat fibre -/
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

open Meridians

open IntegralLine.SeparateLevels

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PadicInt
open ComplexPoints
open Levels.Transport
variable [NumberField K] {β : AlgebraicClosure K →+* ℂ} {X : Compass.Integral m C.W} {T : Levels β X p}


def evenCountPoints {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      let η := Between.chosenPath Y x hx
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∀ a ha, Hypersurface.Geometric.FixedWord.counts m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (Recovered.columns ((T a ha).action η z.φ⁻¹))
            (fun g ↦ C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))


theorem evenCountPoints.test {hω : IsPrimitiveRoot ω m}
    (h : evenCountPoints (C:=C) T hω) : evenAtPoints (C:=C) T hω := by
  intro L _ _ _ Y hr t ht η f hp r a ha
  exact Hypersurface.Geometric.FixedWord.counts.test (h Y hr t ht f hp r a ha)

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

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

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

open Hypersurface Completions
open GoodPencil
open Geometric
open scoped BigOperators

variable {r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ} {φ : K →+* AlgebraicClosure L}
    {J : Matrix W W ℤ} {T : Levels β V p}

namespace Levels
def fermatCountZero (T : Levels β V p) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) (J : Matrix W W ℤ) : Prop :=
  ∃ B, ∀ a ha, (T a ha).integralAtInfinity B ∧
    (T a ha).cupFunction J ∧
    (T a ha).restrictedOperators (labelledRoot φ) r₁ ∧
    ∀ z : Frobenius L, z.v ∉ Reduction.atPrime L p → z.v ∉ Reduction.atPrime L m →
      fixesRoots m z.φ⁻¹ →
        FixedWord.counts m (Primes.norm z.v) 0 (residueAction z φ)
          ((T a ha).columns z.φ⁻¹) (fun t ↦ r₁ t)


theorem fermatCountZero.test (h : T.fermatCountZero φ r₁ J) : T.fermatAtZero φ r₁ J := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,fun a ha ↦ ⟨(h a ha).1,(h a ha).2.1,(h a ha).2.2.1,?_⟩⟩
  intro z hp hv hf
  exact FixedWord.counts.test ((h a ha).2.2.2 z hp hv hf)

end Levels
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint


end
end
