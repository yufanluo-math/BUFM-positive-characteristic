import CoreBatch19287
import CoreBatch19278
import CoreBatch19280
import CoreBatch19301


-- PencilFormsEven
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Finset Module BUFM.PositiveBG BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Descent.ProjectiveBetti
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace MirrorArithmetic
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000
variable {K E L : Type u} [Field K] [CharZero K] [Field E] [Field L] [CharZero L]
    {m n : ℕ} [NeZero m] (Y : IntegralPencil.Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) (he : Even n) (hd : n+2 < m)

open Ordinary RealCohomology.Untwisted
open Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed
attribute [local instance] Ground.LogField.base
variable {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
    (X : Ground.DeRham.{u} D t) (μ : Γ →* G p)
    (A : Matrix Y.L.W Y.L.W ℚ_[p]) (R : Γ →* Matrix Y.L.W Y.L.W ℚ_[p])
    [Algebra K L]


def filteredFormsAt {F : Type v} [Field F] (κ : AlgebraicClosure K →+* E)
    (j : E →+* F) (x : E) (O : Subring F) (t : F) (M : Matrix Y.L.W Y.L.W F) : Prop :=
  ∃ T : Sand.forms (ULift.{u} (Fin m)) m x ≃ₗ[E] (Y.L.W → E),
    (∀ (g : diagonals m (AlgebraicClosure K)) q, q ≤ m-2 →
      ∀ P Q : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) E (q*m),
        Q.val = Singular.Central.Fourier.Residue.substitute (Sand.scaleAt κ (liftedAction g)) P.val →
        (Y.betti.stalk E).ρ g *ᵥ T (Sand.represent m q x P) =
          T (Sand.represent m q x Q)) ∧
    ∀ q ≤ m-2, ∀ P l, (M *ᵥ (j ∘ T (Sand.represent m q x P))) l ∈ depth O t (m-2-q)

def formsCrystal (x : L) : Prop :=
  ∃ Φ : Matrix Y.L.W Y.L.W ℚ_[p],
    (∃ M : GL Y.L.W B.R,
      M.val.map D.φ.toRingHom = M.val * Φ.map (algebraMap ℚ_[p] B.R) ∧
      (∀ g, (R g).map (algebraMap ℚ_[p] B.R) *
        M.val.map (B.σ (μ g)).toRingEquiv.toRingHom = M.val) ∧
      Commute (A.map (algebraMap ℚ_[p] B.R)) M.val ∧
      ∃ (E : Type u) (_ : Field E) (b : ℚ_[p] →+* E) (j : E →+* X.V.Y),
        (∀ z, j (b z) = X.V.ι (algebraMap ℚ_[p] _ z)) ∧ (∀ z, j z ∈ X.O) ∧
        ∃ (κ : AlgebraicClosure K →+* E) (i : L →+* E),
          κ.comp (algebraMap K (AlgebraicClosure K)) = i.comp (algebraMap K L) ∧
          filteredFormsAt Y κ j (i x) X.O.toSubring (X.V.ι t.val) (M.val.map X.V.ι)) ∧
    (∀ g, Commute Φ (Fourier.act ℚ_[p] (pull Y.L.action) g)) ∧
    ∃ ρ : rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m (Residue.{u} p),
      ∀ g, (Φ * Fourier.act ℚ_[p] (pull Y.L.action) g).trace =
        (Fermat.middle p (Fermat.change _ ρ g) : ℚ_[p])


theorem forms_residue {x : L} (hx : x^m ≠ 1) (h₂ : 2 ≤ m)
    (h : formsCrystal Y X μ A R x) : residueCrystal Y X μ A R x := by
  obtain ⟨Φ,⟨M,hφ,hg,hc,E',_,b,j,hj,hO,κ,i,hi,T,hT,hl⟩,heq,htr⟩ := h
  haveI := charZero_of_injective_ringHom b.injective
  have hc' : Fintype.card (ULift.{u} (Fin m)) = m := by
    rw [Fintype.card_ulift,Fintype.card_fin]
  have hx' : (i x)^m ≠ 1 := fun he ↦ hx (i.injective (by rw [_root_.map_pow,he,_root_.map_one]))
  refine ⟨Φ,⟨M,hφ,hg,hc,E',_,b,j,hj,hO,κ,i,hi,Sand.direct (i x) hc' T,
    Sand.direct_descends _ hc' hx' T,Sand.direct_spans _ hc' h₂ hx' T,?_,?_⟩,heq,htr⟩
  · exact fun g ↦ Sand.direct_natural _ hc' T _ _ (lifted_product g) _ (hT g)
  exact fun q hq P l ↦ hl q hq (Sand.polynomial (i x) hc' _ P) l



end MirrorArithmetic
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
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

open Levels.Transport


open SinglePlace.BaseChange.Satake.Cuspidal
open Descent.ProjectiveBetti Meridians Dwork.Fermat
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 740000
open BUFM.PoleProof.Ordinary
open Rational.Logarithm.Change

open BUFM.PoleProof.MirrorArithmetic

def formsPeriods (B₁ : Reversal m K) {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m B₁.betti.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Ground.Rings.{u})
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (c : T.Tower) :
    Prop :=
  ∀ hd : m ∣ p-1,
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A₀ := rational_cut B₁.betti (closureScalar (V:=V) κ.toRingHom) hd hω (Betti.primitiveAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    let η := Between.chosenPath Y x hx
    let ρ := c.stalk η
    ∀ (z : Place L) (hz : Primes.below z = p), (atField z x)^m ≠ 1 →
      ∀ a : O z, atField z x = into (O z) a → IsUnit (a^m-1) →
      ∃ (w : RootIdeal L) (hw : Above w z),
        let v : PointAt L p := ⟨z,w,hz,hw⟩
        ∃ y : Rational.Position v,
          if a ∈ IsLocalRing.maximalIdeal (O z) then
            formsCrystal B₁ (M.atPrime p) y.lift A₀ (localMatrix ρ v) x
          else crystalFrame (M.base.rings.cris p) y.lift (localMatrix ρ v)


theorem forms_restore (Y : Reversal m K) {M : Ground.Rings.{u}}
    {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m Y.betti.W} {T : Levels β X p}
    (hω : IsPrimitiveRoot ω m) {n : ℕ} (hd : n+2 < m)
    (c : T.Tower) (h : formsPeriods Y T M hω n c) :
    residuePeriods Y T M hω n c := by
  intro hp
  dsimp only
  intro L _ _ _ w hr x hx z hz h₀ a ha hu
  obtain ⟨w',hw',y,hy⟩ := h hp w hr x hx z hz h₀ a ha hu
  refine ⟨w',hw',y,?_⟩
  split
  · rename_i h'
    rw [if_pos h'] at hy
    exact forms_residue Y (M.atPrime p) y.lift _ _ hx (by omega) hy
  · rename_i h'
    rw [if_neg h'] at hy
    exact hy



end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

set_option autoImplicit false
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

set_option maxHeartbeats 14000000

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

open Rational.Logarithm.Change
open BUFM.PoleProof.Ordinary
inductive FormsEvenData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u})
    (m : ℕ) [Fact m.Prime] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : PencilCheck.Levels (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        BUFM.PoleProof.Fermat.evenExplicit (evenOrigin hD m hm ho)
          (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree hm ho) ht ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        ∀ c : T.Tower, evenMapsTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        formsPeriods (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal T M ht.choose_spec.1 (Fintype.card ι) c)

def FormsEven (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u}) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      FormsEvenData hF hD M m K ι ht dim ho he hm


set_option synthInstance.maxHeartbeats 920000

theorem FormsEven.residue {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}} {M : Ground.Rings.{u}}
    (X : FormsEven hF hD M) : ResidueEven hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨t⟩ := X (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves ?_
  intro p hpr h₂ hpm h
  obtain ⟨Y₀,hx,hu⟩ := t p h₂ hpm h
  let Y := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  refine ⟨Y₀,hx,fun c ↦ ⟨(hu c).1,?_⟩⟩
  exact forms_restore Y.reversal ht.choose_spec.1 dim c (hu c).2

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Ground.Radicals
theorem FormsEven.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    (hM : (Tilt.full C hs hf h).base.rings.BaseLaws)
    (X : FormsEven hF hD (Tilt.full C hs hf h)) :
    PencilCheckEvenReduced hF hD (Tilt.full C hs hf h).base.rings.cris :=
  ResidueEven.tilt (hF:=hF) (hD:=hD) hM X.residue


end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end


end


-- PencilTaylorAction
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset Function Filter MvPolynomial Module
open BUFM.Singular.Central.Fourier BUFM.Dwork.Fermat BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Topology
namespace Taylor
open Sand
variable {m n k r : ℕ} [NeZero m] {J : Type u} [Fintype J]
    {K : Type v} [Field K] [CharZero K]
    (hc : Fintype.card J = m) (h₂ : 2 ≤ m)
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 530000

open Residue

theorem central_last (a : J →₀ ℕ) (i : J) (hi : a i = 0) :
    central K hc h₂ (monomial (a + Finsupp.single i (m-1)) 1) = 0 := by
  have h := central_delta hc h₂ i (monomial a (1:K))
  rw [delta_apply,dwork_partial,Sand.binomial,zero_smul,sub_zero,mul_assoc,
    mul_comm _ (monomial a _),monomial_mul,mul_one,C_mul',pderiv_monomial,
    hi,Nat.cast_zero,mul_zero,map_zero,sub_zero,map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))

include hc h₂ in
theorem central_stable {a : J →₀ ℕ} (hs : stable m a) (z : Characters J m) :
    central K hc h₂ (monomial a 1) z = if expVec (numerator z) = a then 1 else 0 := by
  let X := expansionEquiv (0:K) hc h₂ (by rw [zero_pow (NeZero.ne m)];exact zero_ne_one)
  have he : X (monomial a 1) = monomial a (1:K) := by
    change expansionMap 0 h₂ (monomial a (1:K)) = _
    rw [expansion_monomial,one_smul,shifted_stable 0 h₂ hs]
  change coeff (expVec (numerator z)) (X.symm (monomial a 1)) = _
  rw [← he,X.symm_apply_apply,coeff_monomial]
  by_cases e : a = expVec (numerator z)
  · rw [if_pos e,if_pos e.symm]
  rw [if_neg e,if_neg (Ne.symm e)]

variable (b : J → K) (hb : ∀ i, b i ^ m = 1)
include hb in
theorem central_weight (a : J →₀ ℕ) (z : Characters J m)
    (hn : central K hc h₂ (monomial a 1) z ≠ 0) :
    ∀ i, b i ^ a i = b i ^ numerator z i := by
  induction a using WellFounded.induction (measure (fun a : J →₀ ℕ ↦ a.degree)).wf with
  | h a ih =>
    by_cases hs : stable m a
    · rw [central_stable hc h₂ hs] at hn
      split at hn
      next he => rw [←he];exact fun _ ↦ rfl
      exact (hn rfl).elim
    rw [leaf_stable,not_not] at hs
    obtain ⟨i,hi⟩ := hs
    have ha : m-1 ≤ a i := Finsupp.single_le_iff.mp hi
    by_cases e : m ≤ a i
    · let c := a - Finsupp.single i m
      have he : c + Finsupp.single i m = a := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr e)
      have hc' : c.degree < a.degree := by
        have h := congrArg Finsupp.degree he
        rw [Finsupp.degree_add,Finsupp.degree_single] at h
        omega
      have hn' : central K hc h₂ (monomial c 1) z ≠ 0 := by
        intro h
        rw [←he,central_add,Pi.smul_apply,smul_eq_mul,h,mul_zero] at hn
        exact hn rfl
      intro j
      rw [← ih c hc' hn' j,← he,Finsupp.add_apply,pow_add]
      by_cases he' : i = j
      · subst j
        rw [Finsupp.single_eq_same,hb,mul_one]
      rw [Finsupp.single_eq_of_ne he',pow_zero,mul_one]
    let c := a - Finsupp.single i (m-1)
    have he : c + Finsupp.single i (m-1) = a := tsub_add_cancel_of_le hi
    have h₀ : c i = 0 := by
      rw [show c = a - Finsupp.single i (m-1) from rfl,Finsupp.tsub_apply,Finsupp.single_eq_same]
      omega
    rw [← he,central_last hc h₂ _ _ h₀,Pi.zero_apply] at hn
    exact (hn rfl).elim

include hb in
theorem central_scale (z : Characters J m) (P : MvPolynomial J K) :
    central K hc h₂ (substitute b P) z = (∏ i, b i ^ numerator z i) * central K hc h₂ P z := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hp,hq,mul_add]
  | monomial a c =>
    have he : substitute b (monomial a (1:K)) = (∏ i, b i ^ a i) • monomial a 1 :=
      by
        have he := scale_pure b a
        rw [purePower,show expVec (fun i ↦ a i) = a by ext; rfl] at he
        exact he
    rw [show monomial a c = c • monomial a 1 by rw [←map_smul,smul_eq_mul,mul_one],
      map_smul,he,map_smul,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,smul_eq_mul]
    by_cases h : central K hc h₂ (monomial a 1) z = 0
    · simp only [h,mul_zero]
    have hf := central_weight hc h₂ b hb a z h
    simp only [hf,mul_left_comm c]

theorem central_fixed (hq : ∏ j, b j = 1) : substitute b (product J K) = product J K := by
  rw [product,prod_X,scale_pure]
  simp only [pow_one,hq,one_smul]

variable {p : ℕ} [Fact p.Prime] {F : Type u} [NontriviallyNormedField F] [CharZero F]
    [CompleteSpace F] [hn : NormedAlgebra ℚ_[p] F] {u : F} (hu : ‖u‖ < 1)
    (hp : ¬ p ∣ m)

theorem transfer_scale (b : J → F) (hb : ∀ i, b i^m = 1) (hq : ∏ j, b j = 1)
    (P : MvPolynomial J F) (z : Characters J m) :
    transfer hp hu hc h₂ (substitute b P) z =
      (∏ i, b i ^ numerator z i) * transfer hp hu hc h₂ P z := by
  change (∑' n, terms hc h₂ u (substitute b P) z n) = _ * ∑' n, terms hc h₂ u P z n
  rw [←tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have he : product J F ^ n * substitute b P = substitute b (product J F ^ n * P) := by
    rw [_root_.map_mul,map_pow,central_fixed b hq]
  rw [terms,he,central_scale hc h₂ b hb,terms,mul_left_comm]

open BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal

theorem isom_scale {N : Type u} [Field N] (j : N →+* F)
    (a : J → rootsOfUnity m N) (ha : ∏ i, a i = 1)
    {q : ℕ} (P Q : homogeneousSubmodule J F (q*m))
    (he : Q.val = substitute (scaleAt j a) P.val) (z : Characters J m) :
    isom hp hu hc h₂ (represent m q u Q) z =
      Diamond.value (label j z.val) a * isom hp hu hc h₂ (represent m q u P) z := by
  have hb (i) : (scaleAt j a i)^m = 1 := by
    rw [scaleAt,← map_pow,show (a i).val.val ^ m = 1 from
      congrArg Units.val ((a i).prop : (a i).val ^ m = 1),map_one]
  rw [isom_apply,isom_apply,he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    transfer_scale _ _ hu hp _ hb (scale_product j a ha),scale_character j a ha,mul_left_comm]

open Matrix BUFM.PositiveBG.AtCoefficient.PrimitiveDescent Section
theorem isom_rep {F N : Type u} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    [NormedAlgebra ℚ_[p] F] [Field N] {u : F} (hu : ‖u‖ < 1)
    (b : PrimeField.{u} p →+* F) (j : N →+* F) (hs : m ∣ p-1)
    (a : J → rootsOfUnity m N) (ha : ∏ i, a i = 1)
    {q : ℕ} (P Q : homogeneousSubmodule J F (q*m)) (he : Q.val = substitute (scaleAt j a) P.val) :
    b.mapMatrix (rep (character b j hs) a) *ᵥ isom hp hu hc h₂ (represent m q u P) =
      isom hp hu hc h₂ (represent m q u Q) := by
  funext z
  rw [isom_scale _ _ hu hp j a ha _ _ he]
  let χ := character b j hs (J:=J)
  change (((diagonal fun i ↦ (χ i a).val).map b) *ᵥ _) z = _
  rw [Matrix.diagonal_map (map_zero b),mulVec_diagonal,character_eq b j hs z a]


end Taylor
end BUFM.PoleProof
end


end


-- KMNest
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

def put (h : n ≤ m) (i : Ix.{u} n) : Ix.{u} m := ⟨i.down.castLE h⟩
lemma put_idx (h : n ≤ m) (i : Ix.{u} n) : idx (put h i) = idx i := rfl
lemma put_lt (h : n ≤ m) (i : Ix.{u} n) : idx (put h i) < n := i.down.isLt
lemma put_inj (h : n ≤ m) : Function.Injective (put.{u} h) :=
  fun _ _ e ↦ ULift.ext _ _ (Fin.ext (congrArg (fun j : Ix.{u} m ↦ idx j) e))

def take (a : Ix.{u} m) (ha : idx a < n) : Ix.{u} n := ⟨⟨idx a,ha⟩⟩

lemma put_take (h : n ≤ m) (a : Ix.{u} m) (ha : idx a < n) : put h (take a ha) = a := rfl
lemma take_put (h : n ≤ m) (a : Ix.{u} n) : take (put h a) (put_lt h a) = a := rfl

lemma outside (h : n ≤ m) {i : Ix.{u} m} (hi : i ∉ Set.range (put h)) : n ≤ idx i :=
  le_of_not_gt fun e ↦ hi ⟨take i e,rfl⟩

lemma cases (h : n ≤ m) (i : Ix.{u} m) : (∃ a, i = put h a) ∨ n ≤ idx i :=
  (lt_or_ge (idx i) n).imp_left fun e ↦ ⟨take i e,rfl⟩

lemma full_cases (h : n ≤ m) (i j : Ix.{u} m) :
    (∃ a b, i = put h a ∧ j = put h b) ∨ n ≤ idx i ∨ n ≤ idx j := by
  rcases cases h i with ⟨a,rfl⟩|e
  · rcases cases h j with ⟨b,rfl⟩|e
    · exact Or.inl ⟨a,b,rfl,rfl⟩
    exact Or.inr (Or.inr e)
  exact Or.inr (Or.inl e)

lemma one_put (h : n ≤ m) (a b : Ix.{u} n) :
    (1 : Matrix (Ix.{u} m) _ R) (put h a) (put h b) = (1 : Matrix (Ix.{u} n) _ R) a b := by
  simp [Matrix.one_apply,(put_inj h).eq_iff]

def padM (_h : n ≤ m) (x : Matrix (Ix.{u} n) (Ix.{u} n) R) :
    Matrix (Ix.{u} m) (Ix.{u} m) R :=
  Matrix.of fun i j ↦ if e : idx i < n ∧ idx j < n then x (take i e.1) (take j e.2)
    else (1 : Matrix (Ix.{u} m) (Ix.{u} m) R) i j

lemma pad_in (h : n ≤ m) (x : Matrix (Ix.{u} n) (Ix.{u} n) R) (i j : Ix.{u} n) :
    padM h x (put h i) (put h j) = x i j := dif_pos ⟨put_lt h i,put_lt h j⟩

lemma pad_out (h : n ≤ m) (x : Matrix (Ix.{u} n) (Ix.{u} n) R) (i j : Ix.{u} m)
    (e : n ≤ idx i ∨ n ≤ idx j) : padM h x i j = (1 : Matrix (Ix.{u} m) (Ix.{u} m) R) i j :=
  dif_neg (by omega)

def padHom (h : n ≤ m) :
    Matrix (Ix.{u} n) (Ix.{u} n) R →* Matrix (Ix.{u} m) (Ix.{u} m) R where
  toFun := padM h
  map_one' := by
    apply Matrix.ext;intro i j
    rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|e
    · rw [pad_in,one_put]
    exact pad_out _ _ _ _ e
  map_mul' x y := by
    apply Matrix.ext;intro i j
    rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|e
    · rw [pad_in,Matrix.mul_apply,Matrix.mul_apply]
      refine Fintype.sum_of_injective (put h) (put_inj _) _ _ ?_ (fun i ↦ by rw [pad_in,pad_in])
      intro i hi
      have he := outside _ hi
      rw [pad_out _ _ _ _ (.inr he),Matrix.one_apply_ne (show put h a ≠ i from
        fun e ↦ hi ⟨a,e⟩),zero_mul]
    rw [pad_out _ _ _ _ e,Matrix.mul_apply]
    rcases e with e|e
    · have hh (k) := pad_out h x i k (.inl e)
      simp only [hh,←Matrix.mul_apply,Matrix.one_mul,pad_out _ _ _ _ (Or.inl e)]
    have hh (k) := pad_out h y k j (.inr e)
    simp only [hh,←Matrix.mul_apply,Matrix.mul_one,pad_out _ _ _ _ (Or.inr e)]

def grow (h : n ≤ m) : AL R n →* AL R m := Units.map (padHom h)

lemma inside (h : n ≤ m) (q : AL R n) (a b : Ix.{u} n) :
    (grow h q).val (put h a) (put h b) = q.val a b := pad_in _ _ _ _

lemma active (h : n ≤ m) (q : AL R n) : Active n (grow h q) := pad_out h q.val

lemma grow_inj (h : n ≤ m) : Function.Injective (grow h (R:=R)) := by
  intro x y e
  apply Units.ext
  exact Matrix.ext fun a b ↦ by rw [←inside h x,e,inside]

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

lemma realize (h : n ≤ m) (hg : Active n g) :
    ∃ q : AL R n, g = grow h q := by
  let crop (x : AL R m) := x.val.submatrix (put h) (put h)
  have e (x : AL R m) (hx : Active n x) : padHom h (crop x) = x.val := by
    apply Matrix.ext;intro i j
    change padM h _ i j = _
    rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|he
    · rw [pad_in];rfl
    rw [pad_out _ _ _ _ he,hx _ _ he]
  have hi : Function.Injective (padHom h (R:=R)) := by
    intro x y he
    apply Matrix.ext;intro a b
    have E := congrArg (fun z : Matrix (Ix.{u} m) _ R ↦ z (put h a) (put h b)) he
    exact (pad_in h x a b).symm.trans (E.trans (pad_in h y a b))
  have hg' : Active n g⁻¹ := linear_iff.mp (Subgroup.inv_mem _ (linear_iff.mpr hg))
  refine ⟨⟨crop g,crop g⁻¹,hi ?_,hi ?_⟩,Units.ext (e g hg).symm⟩
  · rw [map_mul,map_one,e _ hg,e _ hg',Units.mul_inv]
  rw [map_mul,map_one,e _ hg',e _ hg,Units.inv_mul]

lemma grow_map (h : n ≤ m) (r : R →+* T) (q : AL R n) :
    GeneralLinearGroup.map r (grow h q) = grow h (GeneralLinearGroup.map r q) := by
  apply Units.ext
  apply Matrix.ext;intro a b
  rw [GeneralLinearGroup.map_apply]
  rcases full_cases h a b with ⟨i,j,rfl,rfl⟩|he
  · rw [inside,inside,GeneralLinearGroup.map_apply]
  rw [active _ _ _ _ he,active _ _ _ _ he]
  simp [Matrix.one_apply]

lemma continuous_grow (h : n ≤ m) [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (grow h (R:=R)) := by
  have hc : Continuous (fun q : AL R n ↦ (grow h q).val) := by
    apply continuous_matrix;intro i j
    rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|he
    · simp only [inside];exact Units.continuous_val.matrix_elem _ _
    simp only [active _ _ _ _ he];exact continuous_const
  exact Units.continuous_iff.mpr ⟨hc,by
    simp only [←map_inv];exact hc.comp continuous_inv⟩

lemma active_iff (h : n ≤ m) (q : AL R n) (s : ℕ) :
    Active s (grow h q) ↔ Active s q := by
  constructor
  · intro hg i j he
    rw [←inside h q,←one_put h];exact hg _ _ he
  intro hg i j he
  rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|hb
  · rw [inside,one_put];exact hg _ _ he
  exact active _ _ _ _ hb

lemma upper_iff (h : n ≤ m) (q : AL R n) :
    UnitUpper (grow h q) ↔ UnitUpper q := by
  constructor
  · intro hg
    exact ⟨fun i j he ↦ (inside h q _ _).symm.trans (hg.below _ _ he),
      fun i ↦ (inside h q _ _).symm.trans (hg.diagonal _)⟩
  intro hg
  constructor
  · intro i j he
    rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|hb
    · rw [inside];exact hg.below _ _ he
    rw [active _ _ _ _ hb,Matrix.one_apply_ne he.ne']
  intro i
  rcases cases h i with ⟨a,rfl⟩|hi
  · rw [inside,hg.diagonal]
  rw [active _ _ _ _ (.inl hi),Matrix.one_apply_eq]

lemma grow_sum (h : n ≤ m) (q : AL R n) :
    simpleSum (grow h q) = simpleSum q := by
  have hz (i j : Ix.{u} m) (he : n ≤ idx i ∨ n ≤ idx j) :
      (if j.down.val = i.down.val + 1 then (grow h q).val i j else 0) = 0 := by
    split
    next hj =>
      rw [active _ _ _ _ he,Matrix.one_apply_ne (show i ≠ j from by intro e;subst j;omega)]
    rfl
  rw [simpleSum,simpleSum]
  symm
  refine Fintype.sum_of_injective (put h) (put_inj h) _ _ ?_ ?_
  · exact fun i hi ↦ Finset.sum_eq_zero (fun j _ ↦ hz i j (.inl (outside h hi)))
  intro i
  refine Fintype.sum_of_injective (put h) (put_inj h) _ _
    (fun j hj ↦ hz _ j (.inr (outside h hj))) (fun j ↦ by rw [inside];rfl)

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

lemma grow_phase (h : n ≤ m) (q : Ambient K n) :
    (datum K).phase (grow h q) = (datum K).phase q := by
  rw [Data.phase,Data.phase,grow_sum]

lemma grow_agree (h : n ≤ m) {q r : AL R n} (he : Agree i q r) :
    Agree i (grow h q) (grow h r) := by
  intro a b hb
  rcases full_cases h a b with ⟨s,t,rfl,rfl⟩|ha
  · rw [inside,inside];exact he s t hb
  rw [active _ _ _ _ ha,active _ _ _ _ ha]

lemma grow_mira (h : n ≤ m) {q : AL K n} (hq : Data.Mirabolic i q) :
    Data.Mirabolic i (grow h q) := by
  refine ⟨(active_iff _ _ _).mpr hq.corner,?_⟩
  intro a b ha
  rcases full_cases h a b with ⟨s,t,rfl,rfl⟩|he
  · rw [inside,one_put];exact hq.line _ _ ha
  exact active _ _ _ _ he

lemma grow_col (h : n ≤ m) (p : Ix.{u} n) (x : Ix.{u} m → R) :
    C (put h p) x = grow h (C p (x ∘ put h)) := by
  apply Units.ext
  apply Matrix.ext;intro a b
  rcases full_cases h a b with ⟨s,t,rfl,rfl⟩|he
  · rw [inside,C,C,col_entry,col_entry,one_put];simp only [(put_inj h).eq_iff,put_idx,Function.comp_apply]
  rw [active _ _ _ _ he,C,col_entry,if_neg,add_zero]
  rintro ⟨hs,_,rfl⟩
  have ht := put_lt h p
  omega

def both (h : n ≤ m) (p : SplitPhase.Cells.{u} n) : SplitPhase.Cells.{u} m :=
  (put h p.1,put h p.2)

lemma both_inj (h : n ≤ m) : Function.Injective (both.{u} h) := fun _ _ e ↦
  Prod.ext (put_inj h (congrArg Prod.fst e)) (put_inj h (congrArg Prod.snd e))

lemma grow_rect (h : n ≤ m) (hi : i ≤ n) (s : ℕ) (x : SplitPhase.Cells.{u} m → R) :
    rect s i x = grow h (rect s i (x ∘ both h)) := by
  apply Units.ext
  apply Matrix.ext;intro a b
  rcases full_cases h a b with ⟨s,t,rfl,rfl⟩|he
  · rw [inside,rect_entry,rect_entry,one_put];rfl
  rw [active _ _ _ _ he,rect_entry,if_neg,add_zero]
  omega

variable {f : Ambient K m → ℂ}

lemma restrict_stable (h : n ≤ m) (hf : (datum K).Stable i f) :
    (datum K).Stable i (f ∘ grow h) := by
  intro r hr g
  simp only [Function.comp_apply,map_mul]
  have he : grow h ((datum K).rational r) = (datum K).rational (grow h r) :=
    (grow_map h _ _).symm
  rw [he,hf _ (grow_mira _ hr)]

lemma restrict_flow (h : n ≤ m) {I J : Type u} (e : I → J) (he : Function.Injective e)
    (P : (datum K).Flow I (Ambient K n)) (Q : (datum K).Flow J (Ambient K m))
    (hu : ∀ x, Q.u x = grow h (P.u (x ∘ e))) (ht : ∀ x, Q.θ x = P.θ (x ∘ e))
    (hf : P.Allowed (f ∘ grow h)) :
    P.apply (f ∘ grow h) = (Q.apply f) ∘ grow h := by
  funext g
  have hc : Continuous (fun x ↦ (f ∘ grow h) (P.u x*g) * P.θ x) :=
    (hf.1.comp (P.cont.mul continuous_const)).mul P.cθ
  have eq := (hf.period g).change hc (fun x ↦ x ∘ e)
    (continuous_pi (fun i ↦ continuous_apply (e i))) he.surjective_comp_right
    (fun _ _ ↦ rfl) (fun z ↦ ⟨z ∘ e,rfl⟩)
  rw [Data.Flow.apply,←eq,Function.comp_apply,Data.Flow.apply]
  exact Data.avg_congr _ fun x ↦ by rw [hu,ht,Function.comp_apply,map_mul]

theorem restrict_stage (h : n ≤ m) (hi : i ≤ n) (hf : Stage i f) :
    Stage i (f ∘ grow h) := by
  have hc := hf.cont.comp (continuous_grow h)
  have hs := restrict_stable h hf.stable
  refine ⟨hc,hs,?_,?_⟩
  · intro s he ht
    rw [restrict_flow h (both h) (both_inj h) _ ((datum K).slab m s i)
      (grow_rect h hi s) (fun _ ↦ rfl) (hs.cut hc ht.le),hf.cusp s he ht]
    rfl
  intro y r t hr ht he
  have e := hf.coarse (grow h y) ((upper_iff h _).mpr hr) ((upper_iff h _).mpr ht)
    (grow_agree h he)
  simp only [Data.weight,grow_phase] at e
  simp only [Data.weight,Function.comp_apply,map_mul,e]

theorem restrict_down (h : n ≤ m) (p : Ix.{u} n) (hf : Stage (idx p+1) f) :
    down p (f ∘ grow h) = (down (put h p) f) ∘ grow h := by
  have hs := restrict_stage h p.down.isLt hf
  exact restrict_flow h (put h) (put_inj h) _ _ (grow_col _ _)
    (fun x ↦ by
      change ((datum K).phase (C (put h p) x))⁻¹ = ((datum K).phase (C p (x ∘ put h)))⁻¹
      rw [grow_col,grow_phase]) (hs.stable.col hs.cont _)

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

theorem restrict_terminal (h : n ≤ m) (hi : 0 < i) (hn : i ≤ n)
    {f : Ambient K m → ℂ} (hf : Stage i f) :
    terminal i (f ∘ grow h) = terminal i f ∘ grow h := by
  induction i using Nat.strong_induction_on generalizing f with
  | h i ih =>
    by_cases e : i=1
    · subst i;rw [terminal_one,terminal_one]
    let j := Cell.last.{u} hi hn
    have ht : idx j+1 = i := Cell.last_spec.{u} hi hn
    have hj : 0 < idx j := by omega
    rw [←ht] at hf ⊢
    rw [terminal_step hj,restrict_down h j hf,←put_idx h j,terminal_step (show 0 < idx (put h j) from hj)]
    exact ih _ (by omega) hj j.down.isLt.le (hf.lower (j:=put h j) (show 0 < idx (put h j) from hj))

open Rankin.Pivot

lemma diagonal_level (t : Ix.{u} n → (Adeles K)ˣ) :
    level (diagonalGL t) = ∑ i, logShift (scaleUnit (t i)) := by
  apply coords
  intro y i
  change (y ᵥ* Matrix.diagonal (fun i ↦ (t i).val)) i = _
  rw [vecMul_diagonal];rfl

lemma grow_scalar (h : n ≤ m) (t : Rˣ) :
    grow h (diagonalGL fun _ ↦ t) = diagonalGL (fun i ↦ if idx i < n then t else 1) := by
  apply Units.ext
  apply Matrix.ext;intro i j
  rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|he
  · rw [inside]
    simp [diagonalGL,Matrix.diagonal_apply,(put_inj h).eq_iff,put_lt]
  rw [active _ _ _ _ he]
  by_cases hij : i = j
  · subst j
    simp [diagonalGL,if_neg (show ¬idx i < n by omega)]
  simp [diagonalGL,Matrix.one_apply,hij]

lemma grow_level (h : n ≤ m) (g : Ambient K n) : level (grow h g) = level g := by
  have hc : Rankin.Pivot.Character (fun q : Ambient K n ↦ level (grow h q) - level q) := by
    constructor;intro x y;rw [map_mul,level_add,level_add];ring
  refine sub_eq_zero.mp (hc.zero_of_scalar (stable_adelic K) ?_ g)
  intro t
  simp only [grow_scalar,diagonal_level]
  apply sub_eq_zero.mpr
  symm
  refine Fintype.sum_of_injective _ (put_inj h) _ _ ?_ ?_
  · intro i hi
    have e : scaleUnit (1 : (Adeles K)ˣ) = ContinuousAddEquiv.refl (Adeles K) := by
      apply ContinuousAddEquiv.ext;intro x;change x * 1 = x;exact mul_one x
    rw [if_neg (not_lt.mpr (outside h hi)),e,logShift_refl]
  intro i
  rw [if_pos (put_lt h i)]

lemma grow_split (h : n ≤ m) (g : Ambient K n) :
    split K m (grow h g) = (grow h (split K n g).1, grow h (split K n g).2) :=
  by
    have h1 := grow_map h (RingHom.fst (realRing K) (FiniteRing K)) g
    have h2 := grow_map h (RingHom.snd (realRing K) (FiniteRing K)) g
    exact Prod.ext (Units.ext (congrArg Units.val h1)) (Units.ext (congrArg Units.val h2))

lemma grow_archPart (h : n ≤ m) (a : Factor K n) :
    grow h (archPart K n a) = archPart K m (grow h a) := by
  apply (split K m).injective
  simp only [grow_split,Angular.split_arch,map_one]

lemma grow_finitePart (h : n ≤ m) (a : FiniteGL K n) :
    grow h (finitePart K n a) = finitePart K m (grow h a) := by
  apply (split K m).injective
  simp only [grow_split,CyclicForms.Journal.PrimeEval.Terminal.split_finite,map_one]

lemma grow_embedding (h : n ≤ m) (a : AL K n) :
    grow h (diagonalEmbedding K n a) = diagonalEmbedding K m (grow h a) := (grow_map _ _ _).symm

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMNestFace
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

def broaden (_h : n ≤ m) (b : Ix.{u} n → R) (a : Ix.{u} m) : R :=
  if e : idx a < n then b (take a e) else 0

lemma broaden_put (h : n ≤ m) (b : Ix.{u} n → R) (a : Ix.{u} n) :
    broaden h b (put h a) = b a := dif_pos (put_lt h a)

lemma broaden_inj (h : n ≤ m) : Function.Injective (broaden (R:=R) h) := by
  intro x y e
  funext i; rw [←broaden_put h x i,e,broaden_put]

lemma broaden_cover (h : n ≤ m) (b : Ix.{u} m → K)
    (hb : b ≠ 0 ∧ ∀ a, n ≤ idx a → b a = 0) :
    ∃ c : Face K n n, broaden h c.val = b := by
  let q := b ∘ put h
  have eq : broaden h q = b := by
    funext a
    rcases cases h a with ⟨i,rfl⟩|e
    · exact broaden_put _ _ _
    rw [broaden,dif_neg (not_lt.mpr e),hb.2 _ e]
  refine ⟨⟨q,fun e ↦ hb.1 ?_,fun i hi ↦ (not_le.mpr i.down.isLt hi).elim⟩,eq⟩
  rw [←eq,e];funext i;simp [broaden]

variable {p : Ix.{u} n} {j : Ix.{u} m} {f : Ambient K m → ℂ}

lemma put_prev (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n) : put h p = previous j := by
  have ht : 0 < idx j := by omega
  have he := prev_step ht
  exact ULift.ext _ _ (Fin.ext (show idx p = idx (previous j) by omega))

lemma lift_row (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n) (b : Face K n n) :
    ∀ i, (grow h (lift hp b)).val (previous j) i = broaden h b.val i := by
  intro i
  rw [←put_prev h hj hp]
  rcases cases h i with ⟨i,rfl⟩|ei
  · rw [inside,(lift_spec hp b).2,broaden_put]
  have hn : put h p ≠ i := fun e ↦ (not_lt.mpr ei) (e ▸ put_lt h p)
  rw [active _ _ _ _ (Or.inr ei),Matrix.one_apply_ne hn,broaden,dif_neg (not_lt.mpr ei)]

theorem harmonic_row (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n) (hf : Stage (idx j+1) f)
    (g : Ambient K n) (b : Face K n n) :
    Stage.harmonic j f (grow h g) (broaden h b.val) = down j f (grow h (repr hp b * g)) := by
  let r := grow h (lift hp b)
  have hr : Active (idx j) r := hj.symm ▸ active h (lift hp b)
  rw [map_mul,repr,grow_embedding]
  change _ = (datum K).projectColumn j f ((datum K).rational r * grow h g)
  rw [hf.stable.translate hf.cont hr, Stage.harmonic_eq]
  apply Data.avg_congr
  intro x
  rw [Data.segment_last _ (show 0 < idx j by omega),←Data.neg]
  change _ * (datum K).wave (-broaden h b.val) x =
    _ * (datum K).χ (-∑ a, (datum K).ι (r.val (previous j) a) * x a)
  simp only [r,lift_row h hj hp b,Data.wave,Pi.neg_apply,map_neg,neg_mul,Finset.sum_neg_distrib]
  rfl

def asFrequency (h : n ≤ m) : Face K n n ↪ (Ix.{u} m → K) :=
  ⟨fun b ↦ broaden h b.val,(broaden_inj h).comp Subtype.val_injective⟩

lemma spectrum_subset (h : n ≤ m) (hj : idx j = n) (hn : 0 < n) (hf : Stage (idx j+1) f)
    (g : Ambient K n) : Function.support (Stage.harmonic j f (grow h g)) ⊆ Set.range (asFrequency h) :=
  fun b hb ↦ broaden_cover h b (by
    have he := hf.harmonic_support (j:=j) (by omega) _ b (Function.mem_support.mp hb)
    rwa [hj] at he)

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

open BUFM.Fourier.Parseval

lemma finite_inversion {A I : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [Fintype I] (D : Data K A) (ht : ∃ a, D.χ a ≠ 1) {f : (I → A) → ℂ}
    (hf : D.Periodic f) (hc : Continuous f) (hs : (Function.support (D.harmonic f)).Finite) :
    f 0 = ∑' b, D.harmonic f b := by
  let s := hs.toFinset
  have hsb (b : I → K) (hb : b ∉ s) : D.harmonic f b = 0 :=
    by_contra fun h ↦ hb (hs.mem_toFinset.mpr (Function.mem_support.mpr h))
  let g := fun x ↦ f x - ∑ b ∈ s, D.harmonic f b * D.wave b x
  have hg : D.Periodic g := by
    intro t x
    simp only [g,hf t,fun b ↦ D.wave_periodic b t x]
  have hgc : Continuous g := hc.sub (continuous_finset_sum s fun b _ ↦
    continuous_const.mul (D.wave_cont b))
  let F : C(D.Torus I,ℂ) := ⟨fun t ↦ f (D.rep t),hf.descend hc⟩
  have hpair (b : I → K) : pairing (D.mass I) (remainder (D.mass I) D.signal s F) (D.signal b) = 0 := by
    rw [remainder,pair_sub,pair_sum]
    have hb (a : I → K) : pairing (D.mass I) F (D.signal a) = D.harmonic f a := rfl
    simp only [D.signals_ortho ht _ _,hb,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',sub_eq_zero]
    split
    · rfl
    exact hsb _ ‹_›
  have hz (b : I → K) : (D.avg fun x ↦ g x * D.wave b x) = 0 := by
    rw [←hpair (-b)]
    unfold Data.avg pairing
    apply integral_congr_ae
    filter_upwards with t
    have he : conj (D.signal (-b) t) = D.wave b (D.rep t) := by
      change conj (D.wave (-b) _) = _
      rw [D.wave_conj,neg_neg]
    rw [he,remainder,ContinuousMap.sub_apply,partialSum,ContinuousMap.sum_apply]
    rfl
  have he := sub_eq_zero.mp (hg.unique hgc hz 0)
  rw [tsum_eq_sum hsb,he]
  simp [Data.wave,D.zero]

variable {p : Ix.{u} n} {j : Ix.{u} m} {f : Ambient K m → ℂ}

theorem parseval (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n)
    (hf : Stage (idx j+1) f) (F : Cell K m) (g : Ambient K n) :
    HasSum (fun b : Face K n n ↦ pair (down j f ∘ grow h) (down j f ∘ grow h) (repr hp b * g))
      (∫ x, pair f f (C j x * grow h g) ∂F.ν) := by
  have he := spectrum_subset h hj (by omega) hf g
  let c := fun b ↦ Stage.harmonic j f (grow h g) b * conj (Stage.harmonic j f (grow h g) b)
  have hsum : HasSum c (∫ x, pair f f (C j x * grow h g) ∂F.ν) := by
    rw [hf.along_pair (j:=j) hf]
    exact (datum K).parseval (nontrivial K) (hf.stable.along_period hf.cont _)
      (hf.stable.along_period hf.cont _) (Data.along_cont _ hf.cont _) (Data.along_cont _ hf.cont _)
  have h' : HasSum (c ∘ asFrequency h) _ := ((asFrequency h).injective.hasSum_iff (by
    intro b hb
    by_contra e
    exact hb (he (Function.mem_support.mpr (left_ne_zero_of_mul (show c b ≠ 0 from e)))))).mpr hsum
  refine h'.congr_fun (fun b ↦ ?_)
  change _ = Stage.harmonic j f (grow h g) (broaden h b.val) * conj (Stage.harmonic j f (grow h g) (broaden h b.val))
  rw [harmonic_row h hj hp hf]
  rfl

theorem inversion (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n)
    (hf : Stage (idx j+1) f) (g : Ambient K n)
    (hs : (Function.support (fun b : Face K n n ↦ down j f (grow h (repr hp b * g)))).Finite) :
    f (grow h g) = ∑' b : Face K n n, down j f (grow h (repr hp b * g)) := by
  have he := spectrum_subset h hj (by omega) hf g
  let c := Stage.harmonic j f (grow h g)
  have h1 : (fun b : Face K n n ↦ down j f (grow h (repr hp b * g))) = c ∘ asFrequency h :=
    funext fun b ↦ (harmonic_row h hj hp hf g b).symm
  rw [h1] at hs ⊢
  have hs' : (Function.support c).Finite := by
    refine (hs.image (asFrequency h)).subset (fun b hb ↦ ?_)
    obtain ⟨a,rfl⟩ := he hb
    exact ⟨a,hb,rfl⟩
  have eq := finite_inversion (datum K) (nontrivial K) (hf.stable.along_period hf.cont _)
    (Data.along_cont _ hf.cont _) hs'
  rw [show c ∘ asFrequency h = fun b ↦ c (asFrequency h b) from rfl,
    (asFrequency h).injective.tsum_eq he,Stage.harmonic,←eq,Data.along]
  have hz : C j (0 : Row K m) = 1 := by
    apply Units.ext;apply Matrix.ext;intro i k;simp [C,col_entry]
  rw [show column j (idx j) (0 : Row K m) = 1 from hz,one_mul]

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end
