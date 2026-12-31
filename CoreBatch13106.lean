import Lean
import Verify
import CoreBatch13104
import CoreBatch00635
import CoreBatch00667
import CoreBatch00711
import CoreBatch10822


-- RecoveredActions
section





/-! # Recovering a continuous integral representation on each fibre from the finite covers -/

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

variable {E F : Type u} [Field E] [NumberField E] [Algebra L E] [Field F] [NumberField F]
    {u₀ : FieldView L E} {t : E} {ht : t^m ≠ 1}

namespace Levels
variable {T : Levels β V p}
open BUFM.PositiveBG

/-- Only the positive levels are supplied by the integral covers. -/
theorem realize (P : PointedLine L m) (s : Compass.AnalyticAt β m) (h : 2 < m)
    (hv : V.Acts M) (E₀ : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) RealCohomology.Descent.survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n) (e : T.fits D r) :
    ∃ A : FiniteMonodromy P.Γ W p, ∀ a ha g v,
      P.identify g • ((T a ha).over P s h).generic v =
        ((T a ha).over P s h).generic (truncation p a (A.action g) *ᵥ v) := by
  let c := (Compass.standard P s h).realize.circles P
  have hc : generates c := (Compass.standard P s h).realize.dense P
  let Q (a : ℕ) (x : GK L → Matrix W W ℤ_[p]) (Y : Sample P c M x a) :=
    ∀ ha : 0 < a, permutations P Y.j = permutations P ((T a ha).over P s h).generic
  have H : SingleSamples D r P c M p Q := by
    intro a ha
    let Y := ((T a ha).over P s h).asLabelled hv
    have hy : Y.observed D r := (T a ha).transfer P s h (e a ha)
    exact ⟨Y.lifts,Y.asSample (Y.extend E₀ hy.1),Labelled.fits hy,fun _ ↦ rfl⟩
  obtain ⟨R₁,_,atAll,matchAll⟩ :=
    (H.pair E₀ hρ hz hp (fun _ _ hx ↦ hx)).assemble E₀ hρ hz
  have allPos (a : ℕ) (ha : 0 < a) :
      ∃ A : Based.Level P.sections.zero c M atAll.fermat a, ∀ g v,
        P.identify g • ((T a ha).over P s h).generic v =
          ((T a ha).over P s h).generic (A.r g *ᵥ v) := by
    obtain ⟨x,hx,Y,hY⟩ := matchAll a ha
    let Z := Y.moveSection hx
    obtain ⟨A,hA⟩ := Z.level atAll hc
    refine ⟨A,fun g v ↦ ?_⟩
    rw [← permutations_apply]
    have eq : permutations P Z.j = permutations P ((T a ha).over P s h).generic := hY ha
    rw [← eq]
    exact congrArg _ (Z.j.injective ((permutations_apply Z.j g v).trans (hA g v)))
  let Y : Based.Levels P.sections.zero c M atAll.fermat :=
    ⟨fun a ↦ if ha : 0 < a then (allPos a ha).choose
      else ((allPos 1 Nat.one_pos).choose.reduce (by omega : a ≤ 1))⟩
  refine ⟨Y.assemble P.sections.proj hc,fun a ha g v ↦ ?_⟩
  rw [truncation,FiniteMonodromy.reduce]
  change _ = ((T a ha).over P s h).generic ((Y.fibre a).r g *ᵥ v)
  simp only [Y,dif_pos ha]
  exact (allPos a ha).choose_spec g v

/-- An intrinsic description of a matrix by the permutations at all finite
precisions. All comparison statements may be made about this matrix. -/
def recovers (T : Levels β V p) : Prop :=
  (∀ g, ∃ A, T.atOrigin g A) ∧
  ∀ {E : Type u} [Field E] [NumberField E] [Algebra L E]
    {u₀ : FieldView L E} {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht),
    ∃ ρ : GK E →* Matrix W W ℤ_[p], (∀ i j, Continuous fun g ↦ ρ g i j) ∧
      ∀ g, T.inFibre η g (ρ g)

def basedPath (P : PointedLine L m) (η : Between u₀ t ht) : Path (chosen L m) ht where
  atPoint B := (P.paths.zero.atPoint B).trans (η.send B)
  natural f x := by
    rw [Equiv.trans_apply,Equiv.trans_apply,P.paths.zero.natural,η.natural]

theorem fits.recovers (s : Compass.AnalyticAt β m) (h : 2 < m)
    (hv : V.Acts M) (E₀ : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) RealCohomology.Descent.survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n) (e : T.fits D r) : T.recovers := by
  let P := (generic_gives_all GenericSets.affine_sites).line L m
  obtain ⟨A, hA⟩ := realize P s h hv E₀ hρ hz hp e
  constructor
  · intro g
    refine ⟨A.action (P.sections.zero g),fun a ha v ↦ ?_⟩
    rw [← (T a ha).at_zero P s h]
    apply ((T a ha).over P s h).generic.injective
    exact (permutations_apply _ _ _).trans (hA a ha _ _)
  intro E _ _ _ u₀ t ht η
  let q := basedPath P η
  let y := Paths.via P.identify q
  have hy : Continuous y := P.identify.symm.continuous.comp q.continuous
  refine ⟨A.action.comp y,fun i j ↦ (A.continuous i j).comp hy,?_⟩
  intro g a ha v
  let Z := T a ha
  let Y := Z.over P s h
  let B := GroundLine.changeBase p (chosen L m) Z.V
  have he (w : W → ZMod (p^a)) : q.atPoint B (Y.generic w) = Z.label η w := by
    change η.send B (P.paths.zero.atPoint B ((P.paths.zero.atPoint B).symm (Z.zero w))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have eq := congrArg (q.atPoint B) (hA a ha (Paths.via P.identify q g) v)
  rw [Paths.along_path] at eq
  have eq' := (q.acting g (Y.generic v)).symm.trans eq
  have hh : move g (Z.label η v) =
      Z.label η (truncation p a (A.action (y g)) *ᵥ v) :=
    ((congrArg (move g) (he v).symm).trans eq').trans (he _)
  exact (Z.label η).symm_apply_eq.mpr hh

theorem detect {A B : Matrix W W ℤ_[p]}
    (h : ∀ a : ℕ, 0 < a → ∀ v, truncation p a A *ᵥ v = truncation p a B *ᵥ v) : A = B := by
  apply FiniteMonodromy.ext_integral
  intro a
  by_cases ha : 0 < a
  · exact Matrix.ext_of_mulVec_single (fun i ↦ h _ ha _)
  obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

theorem origin_unique {g : GK L} {A B : Matrix W W ℤ_[p]} (a : T.atOrigin g A)
    (b : T.atOrigin g B) : A = B :=
  detect fun k hk v ↦ (a k hk v).symm.trans (b k hk v)

omit [NumberField E] in
theorem fibre_unique {η : Between u₀ t ht} {g : GK E} {A B : Matrix W W ℤ_[p]}
    (a : T.inFibre η g A) (b : T.inFibre η g B) : A = B :=
  detect fun k hk v ↦ (a k hk v).symm.trans (b k hk v)

omit [NumberField F] in
theorem recovers.restrict (e : T.recovers) (η : Between u₀ t ht)
    (y : GK F →* GK E) (hy : Continuous y) :
    ∃ ρ : GK F →* Matrix W W ℤ_[p], (∀ i j, Continuous fun g ↦ ρ g i j) ∧
      ∀ g, T.inFibre η (y g) (ρ g) := by
  obtain ⟨ρ,hρ,r⟩ := e.2 η
  exact ⟨ρ.comp y,fun i j ↦ (hρ i j).comp hy,fun g ↦ r (y g)⟩

/-- The entries read off on the marked basis at zero. -/
def zeroEntries (T : Levels β V p) (g : GK L) (A : Matrix W W ℤ_[p]) : Prop :=
  ∀ a ha i j, toZModPow a (A i j) = (T a ha).origin g (Pi.single j 1) i

/-- The entries read off after transport to a smooth geometric fibre. -/
def entries (T : Levels β V p) (η : Between u₀ t ht) (g : GK E)
    (A : Matrix W W ℤ_[p]) : Prop :=
  ∀ a ha i j, toZModPow a (A i j) = (T a ha).action η g (Pi.single j 1) i

theorem atOrigin.entries {g : GK L} {A : Matrix W W ℤ_[p]} (h : T.atOrigin g A) :
    T.zeroEntries g A := by
  intro a ha i j
  rw [h a ha,Matrix.mulVec_single_one]
  rfl

omit [NumberField E] in
theorem inFibre.entries {η : Between u₀ t ht} {g : GK E} {A : Matrix W W ℤ_[p]}
    (h : T.inFibre η g A) : T.entries η g A := by
  intro a ha i j
  rw [h a ha,Matrix.mulVec_single_one]
  rfl

omit [NumberField E] [Fintype W] in
theorem entries.unique {η : Between u₀ t ht} {g : GK E} {A B : Matrix W W ℤ_[p]}
    (e : T.entries η g A) (f : T.entries η g B) : A = B := by
  ext i j
  apply ext_of_toZModPow.mp
  intro a
  by_cases ha : 0 < a
  · exact (e a ha i j).trans (f a ha i j).symm
  obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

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

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

def OddArithmeticZero (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m, ∀ A,
    T.zeroEntries (Q.emb z.φ⁻¹) A →
    O.zeroAt (p:=p) A hv

def OddArithmeticMoving (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1) (η : Between w t ht),
      letI := matrixOrder ι
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∀ A : Matrix O.W O.W ℤ_[p], T.entries η (Q'.emb z.φ⁻¹) A →
            O.movingAt ht' r A

def OddArithmeticPeriods (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Y : Ground.Projective.Relative (labels D e) N) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1) (η : Between w t ht),
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      ∀ ρ : GK K →* Matrix O.W O.W ℤ_[p], (∀ g, T.entries η (Q'.emb g) (ρ g)) →
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.pointSmooth O ρ R₀.cris (algebraMap H K t) ∧
        ∀ {V₁ : Curves.Valuation.{u} p} [CharZero V₁.D] (κ : ℤ_[p] ≃+* V₁.D)
          {ξ : V₁.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        IntegralStalk.pointLabel O ρ R₀ H₀ h₀ P₀ κ hx Y.coordinates ht'

variable {T : Levels β X p}

theorem OddArithmeticZero.stalk (r : T.recovers) (h : OddArithmeticZero O Q T) :
    OddStalkZero O Q T := by
  intro z hp hv
  obtain ⟨A,ha⟩ := r.1 (Q.emb z.φ⁻¹)
  exact ⟨A,ha,h z hp hv A ha.entries⟩

omit [NumberField N] in
theorem OddArithmeticMoving.stalk (r : T.recovers) (h : OddArithmeticMoving O Q T) :
    OddStalkMoving O Q T := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx η
  dsimp only
  intro φ hp d
  obtain ⟨A,_,ha⟩ := r.2 η
  exact ⟨_,ha (Q'.emb φ.φ⁻¹),h w Q' hH hK hs z hx η φ hp d _ (ha _).entries⟩

variable {R₀ H₀ h₀ P₀}

omit [NumberField N] in
theorem OddArithmeticPeriods.stalk (r : T.recovers) {Y : Ground.Projective.Relative (labels D e) N}
    (h : OddArithmeticPeriods O Q T R₀ H₀ h₀ P₀ Y) :
    OddStalkPeriods O Q T R₀ H₀ h₀ P₀ Y := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx η
  obtain ⟨A,hA,ha⟩ := r.restrict η Q'.emb Q'.continuous
  obtain ⟨b,c,d⟩ := h w Q' hH hK hs z hx η A (fun g ↦ (ha g).entries)
  exact ⟨fun i ↦ ⟨A,hA,ha,b i⟩,⟨A,hA,ha,c⟩,fun κ _ hi ↦ ⟨A,hA,ha,d κ hi⟩⟩

omit [NumberField N] in
theorem OddStalkFibre.recovers (s : Compass.AnalyticAt β D.m)
    (v : X.Acts O.circleMatrix) (E : Chebotarev L) (hp : ¬p ∣ D.m)
    (h : OddStalkFibre O Q T V) : T.recovers :=
  Levels.fits.recovers s (slot_dimension D) v E O.ranks (anchor_primitive hz) hp h.1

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

open Meridians.ComplexPoints
variable {β : AlgebraicClosure K →+* ℂ} {s₁ : Compass.AnalyticAt β m}
    {X : Compass.Integral m C.W} {ht : 2 < m} {b₀ : ZMod m → GL C.W ℤ}

def EvenArithmeticMoving {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1) (η : Between Y x hx),
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∀ D : Matrix C.W C.W ℤ_[p], T.entries η z.φ⁻¹ D →
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix D)
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

def EvenArithmeticPeriods {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (D : ReciprocitySystem.{u}) (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) :
    Prop :=
  m ∣ p-1 →
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A := (C.stalk (world V)).projector hω (Betti.chosenAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1) (η : Between Y x hx),
    ∀ ρ : GK L →* Matrix C.W C.W ℤ_[p], (∀ g, T.entries η g (ρ g)) →
    pointPole ρ m x κ.toRingHom A n ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      pointCompletion ρ M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      pointFlag ρ m D κ.toRingHom A n v)

variable {T : Levels β X p}

theorem EvenArithmeticMoving.stalk (r : T.recovers) {hω : IsPrimitiveRoot ω m}
    (h : EvenArithmeticMoving (C:=C) T hω) :
    EvenStalkMoving (C:=C) T hω := by
  intro L _ _ _ Y hr x hx η z hx' a
  obtain ⟨A,_,ha⟩ := r.2 η
  exact ⟨_,ha z.φ⁻¹,h Y hr x hx η z hx' a _ (ha z.φ⁻¹).entries⟩

theorem EvenArithmeticPeriods.stalk (r : T.recovers)
    {D : ReciprocitySystem.{u}} {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ}
    (b : EvenArithmeticPeriods (C:=C) T D M hω n) :
    EvenStalkPeriods (C:=C) T D M hω n := by
  haveI := (fixedLattice.{u} p).char
  intro he
  dsimp only
  intro L _ _ _ Y hr x hx η
  obtain ⟨A,hA,ha⟩ := r.2 η
  obtain ⟨e,f,g⟩ := b he Y hr x hx η A (fun t ↦ (ha t).entries)
  exact ⟨⟨A,hA,ha,e⟩,
    fun v hv a hx hu ↦ ⟨A,hA,ha,f v hv a hx hu⟩,
    fun v hv a hx hu ↦ ⟨A,hA,ha,g v hv a hx hu⟩⟩

theorem EvenStalkFibre.recovers (s : Compass.AnalyticAt β m) (ht : 2 < m)
    (v : X.Acts (fun i ↦ (b₀ i).val)) (E : Chebotarev K)
    (hω : IsPrimitiveRoot ω m) (hp : ¬p ∣ m)
    (h : EvenStalkFibre T B₀ Z₀) : T.recovers :=
  Levels.fits.recovers s ht v E B₀.ranks (Betti.chosen_primitive hω) hp h.1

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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

inductive OddArithmetic (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ (Z : OddValues L (Y.ops hz)) (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2),
        OddStalkFibre (Y.ops hz) Q T Z ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddArithmeticMoving (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (Z : OddValues L (Y.ops hz)) (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        OddStalkFibre (Y.ops hz) Q T Z ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddArithmeticMoving (Y.ops hz) Q T ∧
        OddArithmeticPeriods (Y.ops hz) Q T R₀ H₀ h₀ P₀ D₀)

theorem OddArithmetic.stalks (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    Chebotarev L → OddArithmetic R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddStalks R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro E ⟨s,Y,X,hd,hc,hb,hp,⟨Z,T,a,b,c⟩,⟨G,hG,f,k⟩⟩
  have hv : X.Acts (Y.ops hz).circleMatrix := hd.all (Y.ops hz).period hc
  have h₂ : ¬2 ∣ D.m := fun he ↦ Nat.not_even_iff_odd.mpr D.odd (even_iff_two_dvd.mpr he)
  have r := a.recovers s hv E h₂
  refine .sheaves s Y X hd hc hb hp ⟨Z,T,a,b.stalk r,c.stalk r⟩ ⟨G,hG,f,?_⟩
  dsimp only
  intro ℓ hl g i j
  obtain ⟨Z',T',a',b',c',d'⟩ := k ℓ g i j
  have hu : ¬ℓ ∣ D.m := by
    intro he
    have hℓ : ℓ ∣ ℓ-1 := he.trans j
    have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) hℓ
    omega
  have r' := a'.recovers s hv E hu
  exact ⟨Z',T',a',b'.stalk r',c'.stalk r',d'.stalk r'⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromArithmetic (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddArithmetic F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromArithmetic.stalks {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromArithmetic T H)
    (E : ∀ (L : Type u) [Field L] [NumberField L], Chebotarev L) : OddFromStalks T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddArithmetic.stalks _ _ _ _ _ _ _ _ _ _ (E L) (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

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

inductive EvenArithmetic (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.NodalAtOne (Y.ranked hω) (b 0))
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) (Circles.onBetti Y.betti b))
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (Z : EvenValues Y.betti) (T : Levels Y.L.j X p),
        EvenStalkFibre (C:=Y.betti) T (Y.entire hω) Z ∧
        EvenArithmeticMoving (C:=Y.betti) T hω ∧
        EvenArithmeticPeriods (C:=Y.betti) T P M hω (Fintype.card ι))

theorem EvenArithmetic.stalks (P : ReciprocitySystem.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    Chebotarev K → EvenArithmetic P M m K ι ht dim ho he → EvenStalks P M m K ι ht dim ho he := by
  rintro E ⟨Y,X,s₁,b,hω,hv,hr,hn,s,t⟩
  refine .sheaves Y X s₁ b hω hv hr hn s ?_
  intro p hp hl hd
  obtain ⟨Z,T,hZ,hM,hP⟩ := t p hl hd
  have h := hZ.recovers s₁ (lt_of_le_of_lt (Nat.le_add_left _ _) dim) hv E hω hd
  exact ⟨Z,T,hZ,hM.stalk h,hP.stalk h⟩

def EvenFromArithmetic (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenArithmetic Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromArithmetic.stalks {M : Rational.Models}
    (e : EvenFromArithmetic.{u} M)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : EvenFromStalks.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenArithmetic.stalks _ _ _ _ _ _ _ _ _ (E K) hQ.2⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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
      CharacterPair.OddFromArithmetic (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromArithmetic.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_recovered_actions : Boston.Inertial.{u,u} :=
  torsion_from_special_stalks d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromArithmetic.stalks g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromArithmetic.stalks e
      (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem away_from_recovered_actions : Boston.FiniteImage.{u,u} :=
  away_from_special_stalks d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromArithmetic.stalks g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromArithmetic.stalks e
      (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem statements_from_recovered_actions : Boston.FullResults.{u} :=
  statements_from_special_stalks d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromArithmetic.stalks g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromArithmetic.stalks e
      (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem witt_from_recovered_actions : Deformation.FullWittCorollary.{u} :=
  witt_from_special_stalks d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromArithmetic.stalks g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromArithmetic.stalks e
      (fun K _ _ ↦ (E₁.split K).quotients)) M
end BUFM.PositiveBG

end



end


-- WittReduction
section





/-! # The integral residue map and approximation to all orders -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

theorem small_p (p : ℕ) [Fact p.Prime] : ‖(p : (standardCp p).C)‖ < 1 := by
  have e := base_norm (p:ℚ_[p])
  rw [map_natCast,map_natCast] at e
  exact e.trans_lt padicNormE.norm_p_lt_one

theorem algebraic_dense (p : ℕ) [Fact p.Prime] : DenseRange (emb (standardCp p)) := by
  letI := (valuationChoice p).absolute.toNormedField
  exact Completion.denseRange_coe (α:=A p)

theorem strong_triangle (x y : (standardCp p).C) :
    ‖x+y‖ ≤ max ‖x‖ ‖y‖ := by
  refine (algebraic_dense p).induction_on₂ (p:=fun a b ↦ ‖a+b‖ ≤ max ‖a‖ ‖b‖) ?_ ?_ x y
  · exact isClosed_le (continuous_fst.add continuous_snd).norm
      (continuous_fst.norm.max continuous_snd.norm)
  · intro a b
    rw [← map_add,norm_algebraic,norm_algebraic,norm_algebraic]
    exact (valuationChoice p).triangle _ _

theorem p_nonzero (p : ℕ) [Fact p.Prime] : (p : (standardCp p).C) ≠ 0 := by
  rw [← map_natCast (emb (standardCp p))]
  exact (map_ne_zero_iff _ (emb (standardCp p)).injective).mpr
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

variable (θ : Witt p →+* (standardCp p).C)
    (hs : ∀ z, θ (rep p z) = emb (standardCp p) (z.val 0))
    (hb : ∀ w, ‖θ w‖ ≤ 1)

include hs in
theorem one_digit (x : {c : (standardCp p).C // ‖c‖ ≤ 1}) :
    ∃ w : Witt p, ∃ y : {c : (standardCp p).C // ‖c‖ ≤ 1},
      x.val = θ w + p * y.val := by
  have hp := norm_pos_iff.mpr (p_nonzero p)
  obtain ⟨a,ha⟩ := (algebraic_dense p).exists_dist_lt x.val hp
  rw [dist_eq_norm] at ha
  have hl : ‖emb (standardCp p) a‖ ≤ 1 := by
    have h := strong_triangle x.val (-(x.val-emb (standardCp p) a))
    rw [← sub_eq_add_neg,sub_sub_cancel,norm_neg] at h
    exact h.trans (max_le x.property (ha.trans (small_p p)).le)
  choose f hf using fun b : A p => IsAlgClosed.exists_pow_nat_eq b (Fact.out : p.Prime).pos
  let z : towers p := ⟨fun n => f^[n] a,integral_of_norm hl,by
    intro n
    change (f^[n+1] a)^p = f^[n] a
    rw [Function.iterate_succ_apply',hf]⟩
  refine ⟨rep p z,⟨(x.val-emb (standardCp p) a)/p,?_⟩,?_⟩
  · rw [norm_div]
    exact (div_le_one hp).mpr ha.le
  · rw [hs]
    change x.val = emb (standardCp p) a + p*((x.val-emb (standardCp p) a)/p)
    rw [mul_div_cancel₀ _ (p_nonzero p),add_sub_cancel]

include hs hb in
theorem integral_surjective (x : (standardCp p).C) (hx : ‖x‖ ≤ 1) :
    ∃ a, θ a = x := by
  choose w f hf using one_digit θ hs
  let z := fun n : ℕ ↦ f^[n] ⟨x,hx⟩
  let S := fun n : ℕ ↦ ∑ i ∈ Finset.range n, (p:Witt p)^i * w (z i)
  have he (n : ℕ) : x = θ (S n) + p^n * (z n).val := by
    induction n with
    | zero => simp [S,z]
    | succ n ih =>
      have hstep : (z n).val = θ (w (z n)) + p * (z (n+1)).val := by
        rw [show z (n+1) = f (z n) from Function.iterate_succ_apply' _ _ _]
        exact hf _
      have heq : S (n+1) = S n + p^n * w (z n) := Finset.sum_range_succ _ _
      rw [ih,hstep,heq,map_add,map_mul,map_pow,map_natCast,pow_succ]
      ring
  obtain ⟨a,ha⟩ := series_sums (π:=(p:Witt p)) fun i ↦ w (z i)
  refine ⟨a,?_⟩
  by_contra hn
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))) (small_p p)
  obtain ⟨b,heq⟩ := ha n
  have h : θ (S n) - θ a = p^n * θ b := by
    rw [← map_sub,show S n - a = p^n * b from heq,map_mul,map_pow,map_natCast]
  have hx' : x - θ a = p^n * (θ b + (z n).val) := by
    rw [he n,mul_add,← h]; ring
  apply not_le.mpr hn'
  rw [hx',norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity)
    ((strong_triangle _ _).trans (max_le (hb b) (z n).property))

include hs hb in
theorem after_inverting_p (x : (standardCp p).C) :
    ∃ (m : ℕ) (a : Witt p), θ a = (p:(standardCp p).C)^m * x := by
  by_cases hx : x = 0
  · exact ⟨0,0,by rw [hx,map_zero,mul_zero]⟩
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hx)) (small_p p)
  refine ⟨m,integral_surjective θ hs hb _ ?_⟩
  rw [norm_mul,norm_pow]
  rw [← one_div] at hm
  exact ((lt_div_iff₀ (norm_pos_iff.mpr hx)).mp hm).le

end Division

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

/-- Lifting one digit gives approximation to every order in the
period ideal after clearing powers of p. -/
theorem approximates {R : Type v} [CommRing R] (q : R →+* (standardCp p).C)
    (j : Witt p →+* R)
    (hs : ∀ z, (q.comp j) (rep p z) = emb (standardCp p) (z.val 0))
    (hb : ∀ w, ‖(q.comp j) w‖ ≤ 1)
    (hξ : RingHom.ker q ≤ Ideal.span {j (ξ p)}) (x : R) (k : ℕ) :
    ∃ (m : ℕ) (a : Witt p), (p:R)^m * x - j a ∈ (RingHom.ker q)^k := by
  induction k generalizing x with
  | zero => exact ⟨0,0,by rw [pow_zero (RingHom.ker q),Ideal.one_eq_top]; trivial⟩
  | succ k ih =>
    obtain ⟨m,a,ha⟩ := after_inverting_p (q.comp j) hs hb (q x)
    have hm : (p:R)^m * x - j a ∈ RingHom.ker q := by
      rw [RingHom.mem_ker,map_sub,map_mul,map_pow,map_natCast,← ha,RingHom.comp_apply,sub_self]
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hξ hm)
    obtain ⟨n,b,hb'⟩ := ih y
    refine ⟨n+m,(p:Witt p)^n * a + ξ p * b,?_⟩
    have hq : j (ξ p) ∈ RingHom.ker q := period_zero (q.comp j) hs
    have he : (p:R)^(n+m) * x - j ((p:Witt p)^n*a + ξ p*b) =
        j (ξ p) * ((p:R)^n*y - j b) := by
      rw [map_add,map_mul,map_pow,map_natCast,map_mul,pow_add]
      linear_combination (p:R)^n * hy
    rw [he,pow_succ']
    exact Ideal.mul_mem_mul hq hb'

/-- The Tate period has order one in the de Rham valuation ring. -/
def tateParameter (C : Package.{u}) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ t : (C.atPrime p).O, t.val = (C.atPrime p).τ ∧ Irreducible t

theorem tateParameter.divides {C : Package.{u}} {h : integralAt C p}
    (ht : tateParameter C p) (l : Envelope.Logarithms C h) :
    RingHom.ker (C.atPrime p).θ.toRingHom ≤ Ideal.span {integralMapAt C h (ξ p)} := by
  obtain ⟨t,ht,e⟩ := ht
  obtain ⟨y,hy,hτ⟩ := l.t 1
  have he : (C.atPrime p).τ = (β C h).val * y := by
    simpa [jet] using hτ
  apply le_trans (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp e,
    Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
  let v := (algebraMap ℚ_[p] (C.atPrime p).O) ((p:ℚ_[p])⁻¹)
  refine ⟨v * ⟨y,hy⟩,?_⟩
  rw [← mul_assoc,mul_comm _ v]
  apply Subtype.ext
  exact ht.trans he

structure IntegralReduction (C : Package.{u}) (h : integralAt C p) : Prop where
  eval : ∀ z, restricted C h (rep p z) = emb (standardCp p) (z.val 0)
  bounded : ∀ w, ‖restricted C h w‖ ≤ 1

theorem IntegralReduction.every_order {C : Package.{u}} {h : integralAt C p}
    (r : IntegralReduction C h) (ht : tateParameter C p) (l : Envelope.Logarithms C h)
    (x : (C.atPrime p).O) (k : ℕ) :
    ∃ (m : ℕ) (a : Witt p),
      (p:(C.atPrime p).O)^m * x - (show (C.atPrime p).O from integralMapAt C h a)
        ∈ (RingHom.ker (C.atPrime p).θ.toRingHom)^k :=
  approximates (C.atPrime p).θ.toRingHom (integralMapAt C h) r.eval r.bounded
    (ht.divides l) x k

theorem IntegralReduction.first_order {C : Package.{u}} {h : integralAt C p}
    (r : IntegralReduction C h) (ht : tateParameter C p) (l : Envelope.Logarithms C h) :
    FirstOrder C h :=
  ⟨r.eval,r.bounded,fun x ↦ r.every_order ht l x 2⟩

def fromTate (C : Package.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ h : integralAt C p,
    IntegralReduction C h ∧ tateParameter C p ∧ Envelope.Logarithms C h ∧
    ∃ A, Envelope.Data C p A

theorem fromTate.envelope {C : Package.{u}} (H : fromTate C) : Envelope.AtAll C := by
  intro p hp
  obtain ⟨h,r,ht,l,A,e⟩ := H p
  exact ⟨h,r.first_order ht l,l,A,e⟩

end Division

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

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
    (hx : Tilt.Division.fromTate P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromArithmetic (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.envelope.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromArithmetic.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_witt_reduction : Boston.Inertial.{u,u} :=
  torsion_from_recovered_actions d Λ Z E₁ L T U iC m₁ B P hs hf hx.envelope hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_witt_reduction : Boston.FiniteImage.{u,u} :=
  away_from_recovered_actions d Λ Z E₁ L T U iC m₁ B P hs hf hx.envelope hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_witt_reduction : Boston.FullResults.{u} :=
  statements_from_recovered_actions d Λ Z E₁ L T U iC m₁ B P hs hf hx.envelope hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_witt_reduction : Deformation.FullWittCorollary.{u} :=
  witt_from_recovered_actions d Λ Z E₁ L T U iC m₁ B P hs hf hx.envelope hΦ hP hL hr
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end


-- CanonicalTheta
section



/-! # The canonical homomorphism from the Witt vectors into Cₚ

The algebraic integral towers are embedded into the inverse limit in
TiltConstants. No ring of periods, family of comparison maps or choice of
a local Galois representation occurs in the construction below.
-/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine

theorem norm_of_integer (x : Inertial.O p) :
    ‖emb (standardCp p) x.val‖ ≤ 1 := by
  letI : Nontrivial (Thick p) := (specialize p).domain_nontrivial
  exact integral_bound (i:=(Inertial.O p).val.toRingHom) Subtype.val_injective
    (reduce p) (emb (standardCp p)) (norm_pos_iff.mpr (p_nonzero p)) (small_p p)
    (fun y hy ↦ ⟨⟨y,integral_of_norm hy⟩,rfl⟩) (fun _ h ↦ divisible_of_small h) x

def coordinates (p : ℕ) [Fact p.Prime] :
    BUFM.Periods.GhostLifts.System p (Ring p) (Inertial.O p) (Thick p) where
  q := reduce p
  onto := Ideal.Quotient.mk_surjective
  ker _ := zero_test.mp
  proj n := (Pi.evalRingHom (fun _ : ℕ ↦ Thick p) n).comp (Ring p).subtype
  step n x := x.property n

def target (p : ℕ) [Fact p.Prime] :
    BUFM.Periods.GhostLifts.Target p (Inertial.O p) (standardCp p).C where
  b := (emb (standardCp p)).comp (Inertial.O p).val.toRingHom
  bound := norm_of_integer
  small := small_p p

def theta (p : ℕ) [Fact p.Prime] : Witt p →+* (standardCp p).C :=
  (coordinates p).theta (target p)

theorem bound (w : Witt p) : ‖theta p w‖ ≤ 1 := (coordinates p).bound (target p) w

theorem eval (z : towers p) : theta p (rep p z) = emb (standardCp p) (z.val 0) := by
  refine (coordinates p).on_tower (target p) (toTilt p z) (component z) (fun _ ↦ rfl) ?_
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_mul,coherent,ih]

theorem kernel (p : ℕ) [Fact p.Prime] :
    RingHom.ker (theta p) = Ideal.span {ξ p} :=
  principal _ eval bound

theorem image (x : (standardCp p).C) :
    x ∈ (theta p).range ↔ ‖x‖ ≤ 1 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact bound _
  · exact integral_surjective _ eval bound x

theorem unique (q : Witt p →+* (standardCp p).C) (b : ∀ w, ‖q w‖ ≤ 1)
    (e : ∀ z, q (rep p z) = emb (standardCp p) (z.val 0)) : q = theta p := by
  refine unique_of_digits (rep p) (ξ p) p ?_ (small_p p) strong_triangle q (theta p)
    b bound (fun z ↦ (e z).trans (eval z).symm) (period_zero q e) (period_zero _ eval)
  intro w
  obtain ⟨z,hz⟩ := lift_rep_zero (modP p w)
  exact ⟨z,division_mod (w:=w-rep p z) (by rw [map_sub,hz,sub_self])⟩

theorem equivariant (g : G p) (w : Witt p) :
    theta p (Tilt.action g w) = auto (standardCp p) g (theta p w) := by
  let f := (theta p).comp (Tilt.action g)
  let h := (auto (standardCp p) g).toRingHom.comp (theta p)
  have eq (z : towers p) : f (rep p z) = h (rep p z) := by
    rw [show f (rep p z) = theta p (Tilt.action g (rep p z)) from rfl,act_rep,eval]
    change emb (standardCp p) (g (z.val 0)) = auto (standardCp p) g (theta p (rep p z))
    rw [eval]
    exact (on_base (standardCp p) g _).symm
  have hb (a : Witt p) : ‖h a‖ ≤ 1 := by
    change ‖operation (standardCp p) g (theta p a)‖ ≤ 1
    rw [RationalSen.preserves_norm]
    exact bound _
  have hz : h (ξ p) = 0 := by
    rw [show h (ξ p) = auto (standardCp p) g (theta p (ξ p)) from rfl,
      period_zero _ eval,map_zero]
  have hf : f (ξ p) = 0 := by
    rw [ξ,map_sub,map_natCast,eq,← map_natCast h,← map_sub]
    exact hz
  refine DFunLike.congr_fun (unique_of_digits (rep p) (ξ p) p ?_ (small_p p) strong_triangle
    f h (fun a ↦ bound (Tilt.action g a)) hb eq hf hz) w
  intro u
  obtain ⟨z,hz⟩ := lift_rep_zero (modP p u)
  exact ⟨z,division_mod (w:=u-rep p z) (by rw [map_sub,hz,sub_self])⟩

theorem canonical {C : Package.{u}} {h : integralAt C p} :
    IntegralReduction C h ↔ restricted C h = theta p := by
  constructor
  · intro H
    exact unique _ H.bounded H.eval
  · intro H
    exact ⟨fun z ↦ by rw [H,eval],fun w ↦ by rw [H]; exact bound _⟩

end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end
end


-- CanonicalCompletion
section




/-! # The actual positive de Rham ring over the completed algebraic closure -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine


open BUFM.Periods

theorem cancel_root (x : Ring p) (h : root p * x = 0) : x = 0 := by
  apply Subtype.ext
  funext i
  have hi : reduce p (radical p (i+1)) * x.val (i+1) = 0 :=
    congrArg (fun y : Ring p ↦ y.val (i+1)) h
  have h₂ := divide_error i hi
  change x.val i = 0
  rw [← x.property i]
  apply zero_dvd_iff.mp
  rw [← h₂]
  exact pow_dvd_pow _ (Fact.out : p.Prime).two_le

theorem regular_parameter (p : ℕ) [Fact p.Prime] : IsLeftRegular (ξ p) := by
  apply WittRegular.lift
  intro x hx
  rw [constant_ξ,neg_mul,neg_eq_zero] at hx
  exact cancel_root x hx

def datum (p : ℕ) [Fact p.Prime] : IntegralDatum p (Witt p) (standardCp p).C where
  q := theta p
  s := ξ p
  reg := regular_parameter p
  ker := kernel p
  small := by rw [map_natCast]; exact p_nonzero _
  fractions z := by rw [map_natCast]; exact after_inverting_p _ eval bound z

abbrev Plus (p : ℕ) [Fact p.Prime] := (datum p).Plus
abbrev FieldOfPeriods (p : ℕ) [Fact p.Prime] := (datum p).Frac

def operations (p : ℕ) [Fact p.Prime] : (datum p).Operations (G p) where
  onR := Tilt.action
  onK g := (auto (standardCp p) g).toRingHom
  one w := by
    apply WittVector.ext
    intro i
    rw [Tilt.action,WittVector.map_coeff,σ_one]
  mul g k w := by
    apply WittVector.ext
    intro i
    simp only [Tilt.action,WittVector.map_coeff,σ_mul]
  equiv := equivariant

theorem integral_scalar (x : ℤ_[p]) :
    theta p (scalars p x) = algebraMap ℚ_[p] (standardCp p).C (algebraMap ℤ_[p] ℚ_[p] x) := by
  have equality : (theta p).comp (scalars p) =
      (algebraMap ℚ_[p] (standardCp p).C).comp (algebraMap ℤ_[p] ℚ_[p]) := by
    refine IntegralDatum.unique_bounded (small_p p) strong_triangle _ _
      (fun a ↦ bound _) ?_
    intro a
    change ‖(standardCp p).i (TateFixed.inc p a)‖ ≤ 1
    rw [(standardCp p).norm]
    exact PadicInt.norm_le_one _
  exact DFunLike.congr_fun equality x

theorem reduction_scalar (x : ℚ_[p]) :
    (datum p).reduction ((datum p).base (scalars p) x) = algebraMap ℚ_[p] (standardCp p).C x :=
  (datum p).base_reduction _ _ integral_scalar x

theorem fixed_integer (g : G p) (x : ℤ_[p]) :
    (operations p).onR g (scalars p x) = scalars p x := by
  change Tilt.action g (scalars p x) = _
  apply WittVector.ext
  intro i
  unfold Tilt.action scalars
  rw [RingHom.comp_apply,WittVector.map_coeff,WittVector.map_coeff]
  generalize (WittVector.fromPadicInt p x).coeff i = z
  rw [← ZMod.natCast_zmod_val z,map_natCast,map_natCast]

theorem fixed_rational (g : G p) (x : ℚ_[p]) :
    (operations p).fractionAction g ((datum p).rationalBase (scalars p) x) =
      (datum p).rationalBase (scalars p) x :=
  (operations p).onFraction_base (scalars p) g (fixed_integer g) x

end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end
end


-- WittCp
section




/-! # The completed unramified field as a closed subfield -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open BUFM.PositiveBG BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial
open BUFM.PositiveBG.Crystalline.Rational OverUnramified
open Logarithm.Change.Ground Radicals Tilt Division Fontaine
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open scoped nonZeroDivisors
attribute [local instance] cpBase perfect_residue

abbrev k₀ (p : ℕ) [Fact p.Prime] := FractionRing (W₀ p)

def w (p : ℕ) [Fact p.Prime] : W₀ p →+* (standardCp p).C :=
  (theta p).comp (Tilt.inclusion p)

theorem w_bound (a : W₀ p) : ‖w p a‖ ≤ 1 :=
  Fontaine.bound _

theorem p_norm (p : ℕ) [Fact p.Prime] : 0 < ‖w p p‖ := by
  rw [map_natCast]
  exact norm_pos_iff.mpr (p_nonzero p)

theorem winj (p : ℕ) [Fact p.Prime] : Function.Injective (w p) := by
  intro a b he
  by_contra hne
  exact not_zero (w p) (p_norm p) WittVector.exists_eq_pow_p_mul'
    (sub_ne_zero.mpr hne) (by rw [map_sub,he,sub_self])

def nr (p : ℕ) [Fact p.Prime] : k₀ p →+* (standardCp p).C :=
  IsFractionRing.lift (winj p)

theorem nr_witt (a : W₀ p) : nr p (algebraMap (W₀ p) (k₀ p) a) = w p a :=
  IsFractionRing.lift_algebraMap (winj p) _

theorem nr_closed (p : ℕ) [Fact p.Prime] : IsClosed (Set.range (nr p)) := by
  letI : IsUltrametricDist (standardCp p).C := ultra (standardCp p)
  exact closed_fractions (w p) (p_norm p) (by rw [map_natCast]; exact small_p p)
    WittVector.exists_eq_pow_p_mul' w_bound (nr p) nr_witt

end BUFM.FixedField
end

end
