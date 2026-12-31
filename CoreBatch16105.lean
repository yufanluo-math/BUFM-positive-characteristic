import Lean
import Verify
import CoreBatch13106


-- IntegralSeries
section





/-! # The integral crystalline ring in the de Rham field -/

noncomputable section
namespace BUFM.Periods.DividedPowers

open scoped Classical
open BUFM.Periods.Truncated
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 340000
variable {E : Type u} [Field E] [CharZero E]
    {R : Type v} [CommRing R] {W : Type w} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}

open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division

/-- Extract p^d from a tail and retain coefficients converging to zero.
This does not require cancellation by p in the coefficient ring. -/
theorem Null.extract {f : ℕ → W} (hf : Null p f) (d : ℕ) :
    ∃ (n : ℕ) (g : ℕ → W), Null p g ∧ (∀ i < n, g i = 0) ∧
      ∀ i ≥ n, f i = (p:W)^d * g i := by
  obtain ⟨N,hN⟩ := hf d
  let P (i e : ℕ) := (p:W)^(d+e) ∣ f i
  let b (i : ℕ) := Nat.findGreatest (P i) i
  have hs (i : ℕ) (hi : N ≤ i) : P i (b i) :=
    Nat.findGreatest_spec (P:=P i) (Nat.zero_le _) (hN i hi)
  choose a ha using (fun i hi ↦ show ∃ z, f i = (p:W)^(d+b i) * z from hs i hi)
  let g (i : ℕ) := if hi : N ≤ i then (p:W)^b i * a i hi else 0
  refine ⟨N,g,?_,fun i hi ↦ dif_neg (not_le.mpr hi),?_⟩
  · intro r
    obtain ⟨m,hm⟩ := hf (d+r)
    refine ⟨max m r,fun i hi ↦ ?_⟩
    have ht : r ≤ b i :=
      Nat.le_findGreatest (P:=P i) (le_of_max_le_right hi) (hm i (le_of_max_le_left hi))
    unfold g
    split
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ ht) _
    exact dvd_zero _
  · intro i hi
    rw [show g i = _ from dif_pos hi,← mul_assoc,← pow_add]
    exact ha i hi

omit [CharZero E] in
theorem split_sum (k : W →+* E) (q : W) {f g : ℕ → W} {d n : ℕ}
    (h₀ : ∀ i < n, g i = 0) (h₁ : ∀ i ≥ n, f i = (p:W)^d * g i)
    {m : ℕ} (hm : n ≤ m) :
    partialSum k q f m = partialSum k q f n + (p:E)^d * partialSum k q g m := by
  induction m,hm using Nat.le_induction with
  | base =>
    have he : partialSum k q g n = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [h₀ i (Finset.mem_range.mp hi),map_zero,zero_mul]
    rw [he,mul_zero,add_zero]
  | succ m hm ih =>
    unfold partialSum at *
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ _ m,h₁ m hm,
      map_mul,map_pow,map_natCast]
    ring

omit [CharZero E] in
/-- Ordinary convergence in the de Rham filtration. -/
theorem completed_sum (k : W →+* E) (q : W) (hk : ∀ a, k a ∈ D)
    (hd : denominators D)
    (hc : IsAdicComplete (Ideal.span {(⟨k q,hk q⟩ : D)}) D) (f : ℕ → W) :
    ∃ x : E, Expansion D k q f x := by
  let r : D := ⟨k q,hk q⟩
  let a (i : ℕ) : D := ⟨k (f i) * (i.factorial:E)⁻¹, mul_mem (hk _) (hd _)⟩
  letI : IsAdicComplete (Ideal.span {r}) D := hc
  obtain ⟨x,hx⟩ := series_sums (π:=r) a
  refine ⟨x,fun n ↦ ?_⟩
  obtain ⟨b,hb⟩ := hx n
  have he := congrArg D.subtype hb
  rw [map_sub,map_sum,map_mul,map_pow] at he
  have eq : (∑ i ∈ Finset.range n, D.subtype (r^i*a i)) = partialSum k q f n := by
    unfold partialSum
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_pow,div_eq_mul_inv]
    change k q ^ i * (k (f i) * (i.factorial:E)⁻¹) = _
    ring
  rw [eq] at he
  refine ⟨-b.val,neg_mem b.property,?_⟩
  change partialSum k q f n - x.val = k q ^ n * b.val at he
  linear_combination -he

omit [CharZero E] in
theorem Expansion.compare {f g : ℕ → W} {d n : ℕ} {x y : E}
    (sep : ∀ x : E, (∀ m : ℕ, ∃ b ∈ D, x = k q ^ m * b) → x = 0)
    (hk : k q ∈ D)
    (h₀ : ∀ i < n, g i = 0) (h₁ : ∀ i ≥ n, f i = (p:W)^d * g i)
    (hx : Expansion D k q f x) (hy : Expansion D k q g y) :
    x = partialSum k q f n + (p:E)^d * y := by
  apply sub_eq_zero.mp
  apply sep
  intro m
  obtain ⟨a,ha,h⟩ := hx (m+n)
  obtain ⟨b,hb,e⟩ := hy (m+n)
  refine ⟨k q^n * (a-(p:E)^d * b),mul_mem (pow_mem hk _)
    (sub_mem ha (mul_mem (pow_mem (natCast_mem D _) _) hb)),?_⟩
  rw [h,e,split_sum k q h₀ h₁ (Nat.le_add_left n m),pow_add]
  ring

omit [CharZero E] in
theorem separated_powers {r : E} (hr : r ∈ D)
    (hc : IsAdicComplete (Ideal.span {(⟨r,hr⟩ : D)}) D) (x : E)
    (h : ∀ m : ℕ, ∃ b ∈ D, x = r ^ m * b) : x = 0 := by
  obtain ⟨b,hb,e⟩ := h 0
  have hx : x ∈ D := by simpa [e] using hb
  let y : D := ⟨x,hx⟩
  let t : D := ⟨r,hr⟩
  haveI : IsAdicComplete (Ideal.span {t}) D := hc
  suffices y = 0 from congrArg D.subtype this
  apply IsHausdorff.haus (I:=Ideal.span {t}) inferInstance
  intro n
  rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  obtain ⟨a,ha,hna⟩ := h n
  exact ⟨⟨a,ha⟩,Subtype.ext hna⟩

/-- Description of the image of the integral crystalline ring by
divided power series with coefficients tending p-adically to zero. -/
def SeriesImage (p : ℕ) (j : W →+* R) (ι : R →+* E) (q : W)
    (D : Subring E) (A : Subring R) : Prop :=
  ∀ x : E, (∃ a ∈ A, ι a = x) ↔
    ∃ f : ℕ → W, Null p f ∧ Expansion D (ι.comp j) q f x

namespace SeriesImage
variable {j : W →+* R} {ι : R →+* E} {A : Subring R}

omit [CharZero E] in
theorem presentation (s : SeriesImage p j ι q D A)
    (hk : ∀ a, (ι.comp j) a ∈ D)
    (hd : denominators D)
    (hc : IsAdicComplete (Ideal.span {(⟨(ι.comp j) q,hk q⟩ : D)}) D) :
    Presentation p j ι q D A := by
  have he (f : ℕ → W) (hf : Null p f) :
      ∃ x ∈ A, Expansion D (ι.comp j) q f (ι x) := by
    obtain ⟨a,ha⟩ := completed_sum (ι.comp j) q hk hd hc f
    obtain ⟨x,hx,rfl⟩ := (s a).mpr ⟨f,hf,ha⟩
    exact ⟨x,hx,ha⟩
  refine ⟨?_,he⟩
  intro x hx
  obtain ⟨f,hf,h⟩ := (s (ι x)).mp ⟨x,hx,rfl⟩
  refine ⟨f,h,fun d ↦ ?_⟩
  obtain ⟨n,g,hg,hu,hv⟩ := hf.extract d
  obtain ⟨y,hy,e⟩ := he g hg
  exact ⟨n,y,hy,h.compare (separated_powers (hk q) hc) (hk q) hu hv e⟩

end SeriesImage

def twistSeries (σ : W →+* W) (u : W) (f : ℕ → W) (i : ℕ) :=
  σ (f i) * u ^ i

theorem Null.twistSeries {f : ℕ → W} (hf : Null p f) (σ : W →+* W) (u : W) :
    Null p (twistSeries σ u f) := by
  intro d
  obtain ⟨n,hn⟩ := hf d
  refine ⟨n,fun i hi ↦ ?_⟩
  obtain ⟨b,hb⟩ := hn i hi
  unfold DividedPowers.twistSeries
  rw [hb,map_mul,map_pow,map_natCast,mul_assoc]
  exact dvd_mul_right _ _

omit [CharZero E] in
theorem Expansion.transport {f : ℕ → W} {x : E} (h : Expansion D k q f x)
    (σ : W →+* W) (τ : E →+* E) (u : W) (hu : k u ∈ D)
    (he : σ q = q * u) (ht : ∀ w, τ (k w) = k (σ w))
    (hs : ∀ x ∈ D, τ x ∈ D) :
    Expansion D k q (twistSeries σ u f) (τ x) := by
  intro n
  obtain ⟨a,ha,ea⟩ := h n
  have hp : τ (partialSum k q f n) = partialSum k q (twistSeries σ u f) n := by
    rw [partialSum,partialSum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_div₀,map_pow,map_natCast,ht,ht,he,map_mul,mul_pow,twistSeries,
      map_mul,map_pow]
    ring
  refine ⟨k u ^ n * τ a,mul_mem (pow_mem hu _) (hs a ha),?_⟩
  rw [ea,map_add,hp,map_mul,map_pow,ht,he,map_mul,mul_pow,mul_assoc]

end BUFM.Periods.DividedPowers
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

variable (C : Package.{u})

open BUFM.Periods.DividedPowers
namespace Envelope

open Division
variable {C} {h : integralAt C p}

theorem conjugate_parameter (r : ReductionLaws C h) (g : G p) :
    ξ p ∣ action g (ξ p) := by
  apply divides C h r
  have he : restricted C h (ξ p) = 0 := period_zero _ r.eval
  obtain ⟨b,hb,he'⟩ := (C.atPrime p).onPlus g (integralMapAt C h (ξ p))
  have eq : b = integralMapAt C h (action g (ξ p)) := by
    apply Subtype.ext
    exact hb.trans (into_action C g _)
  rw [eq] at he'
  change auto (standardCp p) g (restricted C h (ξ p)) =
    restricted C h (action g (ξ p)) at he'
  rw [← he',he,map_zero]

/-- The image condition for divided power series inside the de Rham field. -/
def bySeries (C : Package.{u}) (p : ℕ) [Fact p.Prime]
    (A : Subring (C.F.crystal p).R) : Prop :=
  SeriesImage p (C.F.crystal p).j (C.atPrime p).V.ι (ξ p) (C.atPrime p).O.toSubring A

variable {A₀ : Subring (C.F.crystal p).R}

theorem bySeries.stable (H : bySeries C p A₀) (r : ReductionLaws C h)
    (g : G p) (x : (C.F.crystal p).R) (hx : x ∈ A₀) :
    (C.F.crystal p).σ g x ∈ A₀ := by
  obtain ⟨u,hu⟩ := conjugate_parameter r g
  obtain ⟨f,hf,e⟩ := (H _).mp ⟨x,hx,rfl⟩
  let τ := ((C.atPrime p).ρ g).toRingEquiv.toRingHom
  have ht : ∀ a ∈ (C.atPrime p).O.toSubring, τ a ∈ (C.atPrime p).O.toSubring := by
    intro a ha
    obtain ⟨b,hb,_⟩ := (C.atPrime p).onPlus g ⟨a,ha⟩
    exact (show b.val = τ a from hb) ▸ b.property
  have h' := e.transport (action g) τ u (h u) hu (into_action C g) ht
  obtain ⟨y,hy,he⟩ := (H _).mpr ⟨_,hf.twistSeries (action g) u,h'⟩
  have hy' := (C.atPrime p).V.injective (he.trans ((C.atPrime p).onC g x))
  exact hy' ▸ hy

theorem bySeries.presentation (H : bySeries C p A₀) (r : ReductionLaws C h) :
    Presentation p (C.F.crystal p).j (C.atPrime p).V.ι (ξ p)
      (C.atPrime p).O.toSubring A₀ := by
  letI : CharZero (C.atPrime p).V.Y := Algebra.charZero_of_charZero ℚ_[p] _
  have hd := ((C.atPrime p).at_maximal (root_conditions C h r)).2.1
  refine SeriesImage.presentation H h (all_inverses hd) ?_
  change IsAdicComplete (Ideal.span {integralMapAt C h (ξ p)}) (C.atPrime p).O.toSubring
  rw [← r.completion]
  let P := C.atPrime p
  have hm : RingHom.ker P.θ = IsLocalRing.maximalIdeal P.O :=
    AlgebraicSection.kernel P.O P.θ P.onto
  change IsAdicComplete (RingHom.ker P.θ) P.O
  rw [hm]
  infer_instance

theorem bySeries.unique {A₁ A₂ : Subring (C.F.crystal p).R}
    (H : bySeries C p A₁) (H' : bySeries C p A₂) : A₁ = A₂ := by
  have he {A₁ A₂ : Subring (C.F.crystal p).R}
      (t : bySeries C p A₁) (u : bySeries C p A₂) : A₁ ≤ A₂ := by
    intro a ha
    obtain ⟨b,hb,e⟩ := (u _).mpr ((t _).mp ⟨a,ha,rfl⟩)
    exact (C.atPrime p).V.injective e ▸ hb
  exact le_antisymm (he H H') (he H' H)

/-- Use the series description, Frobenius and localization at t. -/
def integralSeries (C : Package.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ h : integralAt C p,
    IntegralReduction C h ∧ tateParameter C p ∧ Logarithms C h ∧
    ∃ A : Subring (C.F.crystal p).R, bySeries C p A ∧
      (∀ x ∈ A, (C.F.crystal p).φ x ∈ A) ∧
      ∀ x, ∃ n : ℕ, (C.F.crystal p).t.val^n * x ∈ A

theorem integralSeries.tate (H : integralSeries C) : fromTate C := by
  intro p hp
  obtain ⟨h,r,ht,l,A,s,hφ,hinv⟩ := H p
  let a := reduction_laws (r.first_order ht l)
  exact ⟨h,r,ht,l,A,s.presentation a,s.stable a,hφ,hinv⟩

end Envelope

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
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromArithmetic (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromArithmetic.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_integral_series : Boston.Inertial.{u,u} :=
  torsion_from_witt_reduction d Λ Z E₁ L T U iC m₁ B P hs hf hx.tate hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_integral_series : Boston.FiniteImage.{u,u} :=
  away_from_witt_reduction d Λ Z E₁ L T U iC m₁ B P hs hf hx.tate hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_integral_series : Boston.FullResults.{u} :=
  statements_from_witt_reduction d Λ Z E₁ L T U iC m₁ B P hs hf hx.tate hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_integral_series : Deformation.FullWittCorollary.{u} :=
  witt_from_witt_reduction d Λ Z E₁ L T U iC m₁ B P hs hf hx.tate hΦ hP hL hr
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end


-- PathTransport
section





/-! # Independence of the arithmetic traces of a choice of geometric paths -/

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

open IntermediateField
variable {η η' : Between u₀ t ht}
namespace Transport

omit [NumberField E] in
theorem over (P : PointedLine L m) (η : Between u₀ t ht) :
    (basedPath P η).Over u₀ := by
  intro S _ _ _ i x
  exact η.constants S i _ (P.paths.compatible (selfView L) 0 (initial L m) S i) x

def shift (q r : Path U ht) : Aut (fibre U) :=
  NatIso.ofComponents (fun C ↦ FintypeCat.equivEquivIso
    ((q.atPoint C).trans (r.atPoint C).symm)) (by
    intro B C f
    apply FintypeCat.hom_ext
    intro x
    apply (r.atPoint C).injective
    change r.atPoint C ((r.atPoint C).symm (q.atPoint C ((fibre U).map f x))) =
      r.atPoint C ((fibre U).map f ((r.atPoint B).symm (q.atPoint B x)))
    rw [Equiv.apply_symm_apply,r.natural,q.natural,Equiv.apply_symm_apply])

omit [NumberField E] [NumberField L] [NeZero m] in
theorem transition (q r : Path U ht) {B : CoverOn U} (x : (fibre U).obj B) :
    r.atPoint B (shift q r • x) = q.atPoint B x :=
  (r.atPoint B).apply_symm_apply _
attribute [local instance] generatorFinite

omit [NumberField E] [NeZero m] in
theorem geometric {q r : Path U ht} (hq : q.Over u₀) (hr : r.Over u₀) :
    projection U (shift q r) = 1 := by
  apply AlgEquiv.ext (f:=actOn (projection U (shift q r))) (g:=actOn (1 : GK L))
  intro x
  let S := L⟮x⟯
  let z : S := ⟨x,mem_adjoin_simple_self L x⟩
  apply u₀.e.injective
  change u₀.e (actOn (projection U (shift q r)) (S.val z)) = u₀.e (S.val z)
  rw [projection_on,← hr S _ z,chart_action,transition,hq S]

omit [NumberField E] [NumberField L] [NeZero m] in
theorem conjugates (q r : Path U ht) (g : GK E) :
    shift q r * q.sectionMap g = r.sectionMap g * shift q r := by
  ext C x
  change (shift q r * q.automorphism g) • x = (r.automorphism g * shift q r) • x
  apply (r.atPoint C).injective
  rw [MulAction.mul_smul,MulAction.mul_smul,transition,q.acting,r.acting,transition]

def loop (P : PointedLine L m) (η η' : Between u₀ t ht) : P.pr.ker :=
  ⟨P.identify.symm (shift (basedPath P η) (basedPath P η')),by
    change projection (chosen L m) (P.identify (P.identify.symm _)) = 1
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact geometric (over P η) (over P η')⟩

omit [NumberField E] in
theorem intertwines (P : PointedLine L m) (η η' : Between u₀ t ht) (g : GK E) :
    (loop P η η').val * Paths.via P.identify (basedPath P η) g =
      Paths.via P.identify (basedPath P η') g * (loop P η η').val := by
  apply P.identify.injective
  rw [map_mul,map_mul,Paths.along_path,Paths.along_path]
  change P.identify (P.identify.symm _) * _ = _ * P.identify (P.identify.symm _)
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact conjugates _ _ _
variable {A : FiniteMonodromy P.Γ W p}

def marks (T : Levels β V p) (s : Compass.AnalyticAt β m) (h : 2 < m)
    (P : PointedLine L m) (A : FiniteMonodromy P.Γ W p) : Prop :=
  ∀ a ha g v, P.identify g • ((T a ha).over P s h).generic v =
    ((T a ha).over P s h).generic (truncation p a (A.action g) *ᵥ v)

variable {s : Compass.AnalyticAt β m}

omit [NumberField E] in
theorem marks.specialize (e : marks T s h P A) (η : Between u₀ t ht) (g : GK E) :
    T.entries η g (A.action (Paths.via P.identify (basedPath P η) g)) := by
  apply inFibre.entries
  let q := basedPath P η
  let y := Paths.via P.identify q
  intro a ha v
  let Z := T a ha
  let Y := Z.over P s h
  let B := GroundLine.changeBase p (chosen L m) Z.V
  have he (w : W → ZMod (p^a)) : q.atPoint B (Y.generic w) = Z.label η w := by
    change η.send B (P.paths.zero.atPoint B ((P.paths.zero.atPoint B).symm (Z.zero w))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have eq := congrArg (q.atPoint B) (e a ha (Paths.via P.identify q g) v)
  rw [Paths.along_path] at eq
  have eq' := (q.acting g (Y.generic v)).symm.trans eq
  have hh : move g (Z.label η v) =
      Z.label η (truncation p a (A.action (y g)) *ᵥ v) :=
    ((congrArg (move g) (he v).symm).trans eq').trans (he _)
  exact (Z.label η).symm_apply_eq.mpr hh

theorem marks.circle (e : marks T s h P A) (hv : V.Acts M) {a : ℕ} (ha : 0 < a) (i : ZMod m) :
    A.r a (((Compass.standard P s h).realize.circles P i).val) =
      (Int.castRingHom _).mapMatrix (M i) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let Y := (T a ha).over P s h
  apply Y.generic.injective
  have H := e a ha (((Compass.standard P s h).realize.circles P i).val) (Pi.single j 1)
  rw [truncation,FiniteMonodromy.reduce] at H
  exact H.symm.trans (Y.reduction.circles hv i _)
theorem marks.centralizes (e : marks T s h P A) (hv : V.Acts M) (x : P.pr.ker)
    {U₀ : Matrix W W ℤ} (hc : ∀ i, M i * U₀ = U₀ * M i) :
    A.action x.val * (Int.castRingHom _).mapMatrix U₀ =
      (Int.castRingHom _).mapMatrix U₀ * A.action x.val := by
  apply FiniteMonodromy.ext_integral
  intro a
  by_cases ha : 0 < a
  · let f := (Int.castRingHom (ZMod (p^a))).mapMatrix (m := W)
    have he : (toZModPow a).mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix U₀) = f U₀ := by
      ext i j
      change toZModPow a ((U₀ i j : ℤ_[p])) = (U₀ i j : ZMod (p^a))
      exact map_intCast _ _
    have hl : IsLocallyConstant (A.r a) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      filter_upwards [Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr
        fun j ↦ (A.lc a i j).eventually_eq g] with y hy
      exact Matrix.ext hy
    rw [map_mul,map_mul,A.reduce,he]
    apply on_centralizer ((Compass.standard P s h).realize.dense P) hl _ x
    intro i
    rw [e.circle hv ha]
    exact (map_mul f _ _).symm.trans ((congrArg f (hc i)).trans (map_mul f _ _))
  obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _
/-- A single integral change of basis for the whole fibre, including any
symmetry commuting with the given set of geometric generators. -/
def changes (T : Levels β V p) (M : ZMod m → Matrix W W ℤ) : Prop :=
  ∀ {E : Type u} [Field E] [NumberField E] [Algebra L E]
    {u₀ : FieldView L E} {t : E} {ht : t^m ≠ 1} (η η' : Between u₀ t ht),
    ∃ U₀ : GL W ℤ_[p],
      (∀ X : Matrix W W ℤ, (∀ i, M i * X = X * M i) →
        U₀.val * (Int.castRingHom _).mapMatrix X =
          (Int.castRingHom _).mapMatrix X * U₀.val) ∧
      ∀ g R R', T.entries η g R → T.entries η' g R' → U₀.val * R = R' * U₀.val

theorem changes_of_fits (s : Compass.AnalyticAt β m) (h : 2 < m)
    (hv : V.Acts M) (E₀ : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) RealCohomology.Descent.survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n) (e : T.fits D r) : changes T M := by
  let P := (generic_gives_all GenericSets.affine_sites).line L m
  obtain ⟨A, hA⟩ := realize P s h hv E₀ hρ hz hp e
  change marks T s h P A at hA
  intro E _ _ _ u₀ t ht η η'
  let x := loop P η η'
  let B : GL W ℤ_[p] := ⟨A.action x.val, A.action x.val⁻¹,
    by rw [← map_mul,mul_inv_cancel,map_one],by rw [← map_mul,inv_mul_cancel,map_one]⟩
  refine ⟨B,fun _ hX ↦ hA.centralizes hv x hX,?_⟩
  intro g R R' hR hR'
  rw [hR.unique (hA.specialize η g),hR'.unique (hA.specialize η' g)]
  change A.action (loop P η η').val * _ = _ * A.action (loop P η η').val
  rw [← map_mul,← map_mul,intertwines]
end Transport

end Levels

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix
universe u v w t b
set_option maxHeartbeats 2200000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {R R' : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}

/-- A change of the coordinates of middle cohomology. -/
def EtaleTrace.transport (B : EtaleTrace m q x w R a)
    (U : GL V E) (hR : U.val * R' = R * U.val)
    (ha : ∀ g, U.val * a g = a g * U.val) : EtaleTrace m q x w R' a where
  spaces := { B.spaces with
    beta := (GeneralLinearGroup.toLin U).toLinearEquiv.trans B.spaces.beta
    frobenius := by
      intro y
      change B.spaces.pull (m-2) [none] (B.spaces.beta (U.val *ᵥ y)) = B.spaces.beta (U.val *ᵥ (R' *ᵥ y))
      rw [B.spaces.frobenius,mulVec_mulVec,mulVec_mulVec,hR]
    symmetry := by
      intro g y
      change B.spaces.pull (m-2) [some g] (B.spaces.beta (U.val *ᵥ y)) = B.spaces.beta (U.val *ᵥ (a g *ᵥ y))
      rw [B.spaces.symmetry,mulVec_mulVec,mulVec_mulVec,ha] }
  fixed := B.fixed
theorem EtaleTrace.integral_transport {S : Type*} [CommRing S]
    {B B' : Matrix V V S} {c : G → Matrix V V ℤ} (f : S →+* E)
    (U : GL V S) (hB : U.val * B' = B * U.val)
    (hc : ∀ g, U.val * (Int.castRingHom S).mapMatrix (c g) =
      (Int.castRingHom S).mapMatrix (c g) * U.val)
    (h : Nonempty (EtaleTrace m q x w (f.mapMatrix B)
      (fun g ↦ (Int.castRingHom E).mapMatrix (c g)))) :
    Nonempty (EtaleTrace m q x w (f.mapMatrix B')
      (fun g ↦ (Int.castRingHom E).mapMatrix (c g))) := by
  obtain ⟨Y⟩ := h
  let Z := Units.map f.mapMatrix.toMonoidHom U
  refine ⟨Y.transport Z ?_ ?_⟩
  · exact (map_mul f.mapMatrix _ _).symm.trans
      ((congrArg f.mapMatrix hB).trans (map_mul f.mapMatrix _ _))
  intro g
  have eq : f.mapMatrix ((Int.castRingHom S).mapMatrix (c g)) =
      (Int.castRingHom E).mapMatrix (c g) := by
    ext i j
    exact map_intCast f _
  rw [← eq]
  exact (map_mul f.mapMatrix _ _).symm.trans
    ((congrArg f.mapMatrix (hc g)).trans (map_mul f.mapMatrix _ _))
end BUFM.PositiveBG.Hypersurface.Geometric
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

open Levels.Transport

def OddTraceFibre (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1), ∃ η : Between w t ht,
      letI := matrixOrder ι
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∀ A : Matrix O.W O.W ℤ_[p], T.entries η (Q'.emb z.φ⁻¹) A →
            O.movingAt ht' r A

variable {T : Levels β X p}

omit [NumberField N] in
theorem OddTraceFibre.all (d : changes T O.circleMatrix) (r : T.recovers)
    (u : O.OneTurn) (h : OddTraceFibre O Q T) : OddArithmeticMoving O Q T := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx η
  dsimp only
  intro φ hp b R hR
  obtain ⟨η',hη'⟩ := h w Q' hH hK hs z hx
  obtain ⟨U,hU,hu⟩ := d η η'
  obtain ⟨ρ,_,hρ⟩ := r.2 η'
  let g := Q'.emb φ.φ⁻¹
  have hB := (hρ g).entries
  have Y := hη' φ hp b _ hB
  let hζ := hz.map_of_injective (algebraMap N K).injective
  haveI := res_max φ.v
  exact Geometric.EtaleTrace.integral_transport (algebraMap ℤ_[p] ℚ_[p])
    U (hu g _ _ hR hB) (fun a ↦ hU _ (fun i ↦ u.central i
      (matchGroup (labels D e) (PositiveBG.Orientation.tag_primitive hζ b.good)
        (anchor_primitive hz) a))) Y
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

open Levels.Transport

def EvenTraceFibre {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1), ∃ η : Between Y x hx,
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∀ D : Matrix C.W C.W ℤ_[p], T.entries η z.φ⁻¹ D →
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix D)
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

variable {T : Levels β X p}

theorem EvenTraceFibre.all (d : changes T (fun i ↦ (b₀ i).val)) (r : T.recovers)
    (u : (Circles.onBetti C b₀).Geometric)
    {hω : IsPrimitiveRoot ω m} (h : EvenTraceFibre (C:=C) T hω) :
    EvenArithmeticMoving (C:=C) T hω := by
  intro L _ _ _ Y hr x hx η z hz b R hR
  obtain ⟨η',hη'⟩ := h Y hr x hx
  obtain ⟨U,hU,hu⟩ := d η η'
  obtain ⟨ρ,_,hρ⟩ := r.2 η'
  have hB := (hρ z.φ⁻¹).entries
  have hX (a : Bool × diagonals m (AlgebraicClosure K)) (i : ZMod m) :
      (b₀ i).val * C.symmetryMatrix a = C.symmetryMatrix a * (b₀ i).val := by
    have e : Commute (b₀ i).val C.J := u.reversal i
    have f : Commute (b₀ i).val (C.a a.2) := u.natural i a.2
    unfold Betti.symmetryMatrix
    split
    · exact f.eq
    exact (e.mul_right f).eq
  exact Hypersurface.Geometric.EtaleTrace.integral_transport (algebraMap ℤ_[p] ℚ_[p])
    U (hu _ _ _ hR hB) (fun g ↦ hU _ (hX (Mirror.reindex
      (primitive z b (hω.map_of_injective Y.e.injective)) hω g))) (hη' z hz b _ hB)
theorem Circles.BettiTurns.geometric
    {Y : RealLabels.RankedFermat C} (hω : IsPrimitiveRoot ω m) (ho : Odd m)
    (h : Circles.BettiTurns Y (Circles.onBetti C b₀)) :
    (Circles.onBetti C b₀).Geometric := by
  have hd : generates (Circles.onBetti C b₀).etale := by
    apply Function.Surjective.denseRange
    intro x
    refine ⟨1,?_⟩
    apply Subtype.ext
    exact (show x.val = 1 from x.property).symm
  have hn : Circles.NodalPresentation Y (Circles.onBetti C b₀) :=
    ⟨hd,h.symmetry,h.conjugation,h.variation⟩
  exact (hn.deck hω ho).geometric ho

theorem EvenStalkFibre.changes (s : Compass.AnalyticAt β m) (ht : 2 < m)
    (v : X.Acts (fun i ↦ (b₀ i).val)) (E : Chebotarev K)
    (hω : IsPrimitiveRoot ω m) (hp : ¬p ∣ m)
    {T : Levels β X p} (h : EvenStalkFibre T B₀ Z₀) :
    changes T (fun i ↦ (b₀ i).val) :=
  changes_of_fits s ht v E B₀.ranks (Betti.chosen_primitive hω) hp h.1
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

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

omit [NumberField N] in
theorem OddStalkFibre.changes (s : Compass.AnalyticAt β D.m)
    (v : X.Acts O.circleMatrix) (E : Chebotarev L) (hp : ¬p ∣ D.m)
    {T : Levels β X p} (h : OddStalkFibre O Q T V) : changes T O.circleMatrix :=
  changes_of_fits s (slot_dimension D) v E O.ranks (anchor_primitive hz) hp h.1
end CharacterPair
end BUFM.PositiveBG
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

inductive OddTraces (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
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
        OddTraceFibre (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (Z : OddValues L (Y.ops hz)) (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        OddStalkFibre (Y.ops hz) Q T Z ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddTraceFibre (Y.ops hz) Q T ∧
        OddArithmeticPeriods (Y.ops hz) Q T R₀ H₀ h₀ P₀ D₀)

theorem OddTraces.arithmetic (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    Chebotarev L → OddTraces R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddArithmetic R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro E ⟨s,Y,X,hd,hc,hb,hp,⟨Z,T,a,b,c⟩,⟨G,hG,f,k⟩⟩
  have hv : X.Acts (Y.ops hz).circleMatrix := hd.all (Y.ops hz).period hc
  have h₂ : ¬2 ∣ D.m := fun he ↦ Nat.not_even_iff_odd.mpr D.odd (even_iff_two_dvd.mpr he)
  have r := a.recovers s hv E h₂
  refine .sheaves s Y X hd hc hb hp ⟨Z,T,a,b,c.all (a.changes s hv E h₂) r hp.turn⟩ ⟨G,hG,f,?_⟩
  dsimp only
  intro ℓ hl g i j
  obtain ⟨Z',T',a',b',c',d'⟩ := k ℓ g i j
  have hu : ¬ℓ ∣ D.m := by
    intro he
    have hℓ : ℓ ∣ ℓ-1 := he.trans j
    have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) hℓ
    omega
  have r' := a'.recovers s hv E hu
  exact ⟨Z',T',a',b',c'.all (a'.changes s hv E hu) r' hp.turn,d'⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromTraces (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddTraces F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromTraces.arithmetic {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromTraces T H)
    (E : ∀ (L : Type u) [Field L] [NumberField L], Chebotarev L) : OddFromArithmetic T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddTraces.arithmetic _ _ _ _ _ _ _ _ _ _ (E L) (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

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

inductive EvenTraces (P : ReciprocitySystem.{u}) (M : Rational.Models)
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
        EvenTraceFibre (C:=Y.betti) T hω ∧
        EvenArithmeticPeriods (C:=Y.betti) T P M hω (Fintype.card ι))

theorem EvenTraces.arithmetic (P : ReciprocitySystem.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    Chebotarev K → EvenTraces P M m K ι ht dim ho he → EvenArithmetic P M m K ι ht dim ho he := by
  rintro E ⟨Y,X,s₁,b,hω,hv,hr,hn,s,t⟩
  refine .sheaves Y X s₁ b hω hv hr hn s ?_
  intro p hp hl hd
  obtain ⟨Z,T,hZ,hM,hP⟩ := t p hl hd
  have h := hZ.recovers s₁ (lt_of_le_of_lt (Nat.le_add_left _ _) dim) hv E hω hd
  have u := Circles.from_rotation Y hω X (Circles.onBetti Y.betti b) hv hr hn
  have F : Levels.Transport.changes T (fun i ↦ (b i).val) := hZ.changes s₁ (lt_of_le_of_lt (Nat.le_add_left _ _) dim) hv E hω hd
  exact ⟨Z,T,hZ,hM.all F h (u.geometric hω ho),hP⟩

def EvenFromTraces (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenTraces Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromTraces.arithmetic {M : Rational.Models}
    (e : EvenFromTraces.{u} M)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : EvenFromArithmetic.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenTraces.arithmetic _ _ _ _ _ _ _ _ _ (E K) hQ.2⟩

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
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromTraces (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromTraces.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_path_transport : Boston.Inertial.{u,u} :=
  torsion_from_integral_series d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromTraces.arithmetic g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromTraces.arithmetic e
      (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem away_from_path_transport : Boston.FiniteImage.{u,u} :=
  away_from_integral_series d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromTraces.arithmetic g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromTraces.arithmetic e
      (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem statements_from_path_transport : Boston.FullResults.{u} :=
  statements_from_integral_series d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromTraces.arithmetic g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromTraces.arithmetic e
      (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem witt_from_path_transport : Deformation.FullWittCorollary.{u} :=
  witt_from_integral_series d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromTraces.arithmetic g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromTraces.arithmetic e
      (fun K _ _ ↦ (E₁.split K).quotients)) M
end BUFM.PositiveBG

end



end


-- EvenPeriods
section





/-! # Changes of coordinates on the real summand and its ordinary flag -/

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.Summand
open Matrix Module Polynomial BUFM.Dwork.DualPair.Integral BUFM.SingleBlock
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 380000
variable {F W : Type u} [Field F] [Fintype W] [DecidableEq W]
    {P A A' : Matrix W W F} {U : GL W F} {n : ℕ}
    {G : Type u} [Group G] {R R' : G → Matrix W W F}

def onImage (U : GL W F) (h : U.val * P = P * U.val) : image P ≃ₗ[F] image P :=
  (GeneralLinearGroup.toLin U).toLinearEquiv.ofSubmodules _ _ (by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨U.val *ᵥ x,?_⟩
      change P *ᵥ (U.val *ᵥ x) = U.val *ᵥ (P *ᵥ x)
      rw [mulVec_mulVec,mulVec_mulVec,h]
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (GeneralLinearGroup.toLin U).toLinearEquiv.surjective x
      refine ⟨P.toLin' y,⟨y,rfl⟩,?_⟩
      change U.val *ᵥ (P *ᵥ y) = P *ᵥ (U.val *ᵥ y)
      rw [mulVec_mulVec,mulVec_mulVec,h])

theorem acts.conjugate (h : U.val * P = P * U.val)
    (e : U.val * A = A' * U.val) {B : Module.End F (image P)} (hB : acts A B) :
    acts A' ((onImage U h).conj B) := by
  intro x
  obtain ⟨y,rfl⟩ := (onImage U h).surjective x
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  change U.val *ᵥ (B y).val = A' *ᵥ (U.val *ᵥ y.val)
  rw [hB,mulVec_mulVec,mulVec_mulVec,e]

theorem regular.conjugate (h : U.val * P = P * U.val)
    (e : U.val * A = A' * U.val) (a : regular P A n) : regular P A' n := by
  obtain ⟨B,hB,hp⟩ := a
  exact ⟨(onImage U h).conj B,hB.conjugate h e,
    (minpoly.algEquiv_eq (A:=F) (B:=Module.End F (image P))
      (B':=Module.End F (image P)) ((onImage U h).algConj F) B).trans hp⟩
def Flag.conjugate (Y : Flag P R n) (h : U.val * P = P * U.val)
    (e : ∀ g, U.val * R g = R' g * U.val) : Flag P R' n where
  T g := (onImage U h).conj (Y.T g)
  applied g := (Y.applied g).conjugate h (e g)
  H j := (Y.H j).comap (onImage U h).symm.toLinearMap
  decreasing := by
    intro a b hab
    exact Submodule.comap_mono (Y.decreasing hab)
  dimension := by
    intro j
    have t := ((onImage U h).submoduleMap (Y.H j)).finrank_eq
    rw [Submodule.map_equiv_eq_comap_symm] at t
    exact t.symm.trans (Y.dimension j)
  stable := by
    intro j g x hx
    change (onImage U h).symm ((onImage U h).conj (Y.T g) x) ∈ Y.H j
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact Y.stable j g _ hx
  χ := Y.χ
  lines := by
    intro i g x hx
    change (onImage U h).symm ((onImage U h).conj (Y.T g) x -
      (Y.χ i g).val • x) ∈ Y.H (i.val+1)
    rw [map_sub,map_smul,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact Y.lines i g _ hx
end BUFM.PositiveBG.RealCohomology.IntegralPencil.Summand
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
open OrderedFlag RationalPeriods
namespace Completion
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {v : PointAt K p}

theorem localBasis.change {B : Model p} {d : Position v}
    {r r' : Chart.Loc v.v → Matrix ι ι ℚ_[p]} {U : GL ι ℚ_[p]}
    (e : ∀ g, U.val * r g = r' g * U.val) (h : localBasis B d r) :
    localBasis B d r' := by
  obtain ⟨Y,hY⟩ := h
  let f := algebraMap ℚ_[p] B.R
  refine ⟨GeneralLinearGroup.map f U * Y,?_⟩
  intro g
  let σ := (B.σ (d.i.push g)).toRingEquiv.toRingHom
  have hu : σ.mapMatrix (f.mapMatrix U.val) = f.mapMatrix U.val := by
    ext i j
    exact (B.σ _).commutes _
  change f.mapMatrix (r' g) * σ.mapMatrix (f.mapMatrix U.val * Y.val) =
    f.mapMatrix U.val * Y.val
  rw [map_mul,hu,← mul_assoc,← map_mul,← e,map_mul,mul_assoc]
  exact congrArg (f.mapMatrix U.val * ·) (hY g)

theorem localBasis.integral_change {B : Model p} {d : Position v}
    {r r' : Chart.Loc v.v → Matrix ι ι ℤ_[p]} {U : GL ι ℤ_[p]}
    (e : ∀ g, U.val * r g = r' g * U.val)
    (h : localBasis B d (fun g ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g))) :
    localBasis B d (fun g ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r' g)) := by
  let f := algebraMap ℤ_[p] ℚ_[p]
  exact h.change (U:=GeneralLinearGroup.map f U) (fun g ↦
    (map_mul f.mapMatrix _ _).symm.trans ((congrArg f.mapMatrix (e g)).trans
      (map_mul f.mapMatrix _ _)))
end Completion
end BUFM.PositiveBG.Crystalline.Rational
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

variable {ρ ρ' : GK L →* Matrix ι ι ℤ_[p]} {S : GL ι ℤ_[p]}
    {κ : ℤ_[p] →+* V.D} {D₀ : Matrix ι ι (world V)} {n : ℕ}

omit [CharZero V.D] [NumberField L] in
theorem pointFull.change (κ : ℤ_[p] →+* V.D) (d : ℕ)
    (h : ∀ g, S.val * ρ g = ρ' g * S.val) (g : GK L) :
    ((toWorld V).comp κ).mapMatrix S.val * pointFull ρ κ d g =
      pointFull ρ' κ d g * ((toWorld V).comp κ).mapMatrix S.val := by
  unfold pointFull
  rw [← map_mul,← map_mul,Matrix.mul_smul,Matrix.smul_mul,h]

omit [NeZero m] [CharZero V.D] in
theorem pointPole.change {x : L}
    (h : ∀ g, S.val * ρ g = ρ' g * S.val)
    (e : ((toWorld V).comp κ).mapMatrix S.val * D₀ =
      D₀ * ((toWorld V).comp κ).mapMatrix S.val)
    (a : pointPole ρ m x κ D₀ n) : pointPole ρ' m x κ D₀ n := by
  intro v h₁ h₂ h₃ h₄ h₅
  obtain ⟨w,hw,g,hg⟩ := a v h₁ h₂ h₃ h₄ h₅
  exact ⟨w,hw,g,hg.conjugate (U:=GeneralLinearGroup.map ((toWorld V).comp κ) S)
    e (pointFull.change κ 0 h g.val)⟩

theorem pointCompletion.change {M : Rational.Models} {v : atPrime L p}
    (h : ∀ g, S.val * ρ g = ρ' g * S.val)
    (a : pointCompletion ρ M v) : pointCompletion ρ' M v := by
  intro w hw
  let d := Rational.position (Rational.Completion.point v w hw)
  exact (a w hw).integral_change (U:=S) (r':=fun g ↦ ρ' (Rational.Completion.localMap d g))
    (fun g ↦ h _)

omit [NeZero m] in
theorem pointFlag.change {P₀ : ReciprocitySystem.{u}} {v : PointAt L p}
    (h : ∀ g, S.val * ρ g = ρ' g * S.val)
    (e : ((toWorld V).comp κ).mapMatrix S.val * D₀ =
      D₀ * ((toWorld V).comp κ).mapMatrix S.val)
    (a : pointFlag ρ m P₀ κ D₀ n v) : pointFlag ρ' m P₀ κ D₀ n v := by
  obtain ⟨H,U,hU⟩ := a
  exact ⟨H.conjugate (U:=GeneralLinearGroup.map ((toWorld V).comp κ) S)
    e (fun g ↦ pointFull.change κ _ h g.val),U,hU⟩
end PrimeAction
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

omit [NumberField K] in
theorem Circles.Geometric.symmetry_onBetti
    (u : (Circles.onBetti C b₀).Geometric)
    (a : Bool × diagonals m (AlgebraicClosure K)) (i : ZMod m) :
    (b₀ i).val * C.symmetryMatrix a = C.symmetryMatrix a * (b₀ i).val := by
  have e : Commute (b₀ i).val C.J := u.reversal i
  have f : Commute (b₀ i).val (C.a a.2) := u.natural i a.2
  unfold Betti.symmetryMatrix
  split
  · exact f.eq
  exact (e.mul_right f).eq

omit [NumberField K] in
theorem Betti.centralizes_projector {R : Type u} [Field R] [CharZero R]
    {S : GL C.W ℤ_[p]} (f : ℤ_[p] →+* R) (hω : IsPrimitiveRoot ω m)
    (z : Rˣ) (n : ℕ) (h : ∀ g, S.val * (Int.castRingHom ℤ_[p]).mapMatrix (C.symmetryMatrix g) =
      (Int.castRingHom ℤ_[p]).mapMatrix (C.symmetryMatrix g) * S.val) :
    f.mapMatrix S.val * (C.stalk R).projector hω z n =
      (C.stalk R).projector hω z n * f.mapMatrix S.val := by
  unfold Mirror.Stalk.projector
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  have acts : f.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix (C.symmetryMatrix g)) =
      (C.stalk R).act g := by
    have hi (X : Matrix C.W C.W ℤ) :
        f.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix X) = (Int.castRingHom R).mapMatrix X :=
      Matrix.ext fun i j ↦ map_intCast f (X i j)
    rw [hi,Betti.symmetryMatrix,Mirror.Stalk.act]
    split
    · rfl
    rw [map_mul]
    rfl
  rw [Matrix.mul_smul,Matrix.smul_mul,← acts,← map_mul,← map_mul,h]
def EvenPeriodFibre {β : AlgebraicClosure K →+* ℂ}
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
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1), ∃ η : Between Y x hx,
    ∀ ρ : GK L →* Matrix C.W C.W ℤ_[p], (∀ g, T.entries η g (ρ g)) →
    pointPole ρ m x κ.toRingHom A n ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      pointCompletion ρ M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      pointFlag ρ m D κ.toRingHom A n v)

theorem EvenPeriodFibre.all {T : Levels β X p} {D : ReciprocitySystem.{u}}
    {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ}
    (d : changes T (fun i ↦ (b₀ i).val)) (r : T.recovers)
    (u : (Circles.onBetti C b₀).Geometric)
    (h : EvenPeriodFibre (C:=C) T D M hω n) :
    EvenArithmeticPeriods (C:=C) T D M hω n := by
  let V := (fixedLattice.{u} p).valn
  haveI := (fixedLattice.{u} p).char
  let κ := (fixedLattice.{u} p).identify
  intro hd
  dsimp only
  intro L _ _ _ Y hr x hx η ρ hρ
  obtain ⟨η',hη'⟩ := h hd Y hr x hx
  obtain ⟨S,hS,hs⟩ := d η' η
  obtain ⟨ρ',_,hρ'⟩ := r.2 η'
  obtain ⟨a,b,c⟩ := hη' ρ' (fun g ↦ (hρ' g).entries)
  have e (g) : S.val * ρ' g = ρ g * S.val := hs g _ _ (hρ' g).entries (hρ g)
  have z := Betti.centralizes_projector (C:=C) (S:=S)
    ((toWorld V).comp κ.toRingHom) hω (Betti.chosenAt (fieldChoice p K) hω) n
    (fun g ↦ hS _ (u.symmetry_onBetti g))
  exact ⟨a.change e z,fun v hv a₀ h₀ u₀ ↦ (b v hv a₀ h₀ u₀).change e,
    fun v hv a₀ h₀ u₀ ↦ (c v hv a₀ h₀ u₀).change e z⟩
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

open Meridians

open IntegralLine.SeparateLevels

inductive EvenPeriodPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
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
        EvenTraceFibre (C:=Y.betti) T hω ∧
        EvenPeriodFibre (C:=Y.betti) T P M hω (Fintype.card ι))

theorem EvenPeriodPaths.traces (P : ReciprocitySystem.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    Chebotarev K → EvenPeriodPaths P M m K ι ht dim ho he → EvenTraces P M m K ι ht dim ho he := by
  rintro E ⟨Y,X,s₁,b,hω,hv,hr,hn,s,t⟩
  refine .sheaves Y X s₁ b hω hv hr hn s ?_
  intro p hp hl hd
  obtain ⟨Z,T,hZ,hM,hP⟩ := t p hl hd
  have h := hZ.recovers s₁ (lt_of_le_of_lt (Nat.le_add_left _ _) dim) hv E hω hd
  have u := Circles.from_rotation Y hω X (Circles.onBetti Y.betti b) hv hr hn
  have F : Levels.Transport.changes T (fun i ↦ (b i).val) := hZ.changes s₁ (lt_of_le_of_lt (Nat.le_add_left _ _) dim) hv E hω hd
  exact ⟨Z,T,hZ,hM,hP.all F h (u.geometric hω ho)⟩

def EvenFromPeriods (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenPeriodPaths Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromPeriods.traces {M : Rational.Models}
    (e : EvenFromPeriods.{u} M)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : EvenFromTraces.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenPeriodPaths.traces _ _ _ _ _ _ _ _ _ (E K) hQ.2⟩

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
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromTraces (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromPeriods.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_even_periods : Boston.Inertial.{u,u} :=
  torsion_from_path_transport d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromPeriods.traces e
      (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem away_from_even_periods : Boston.FiniteImage.{u,u} :=
  away_from_path_transport d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromPeriods.traces e
      (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem statements_from_even_periods : Boston.FullResults.{u} :=
  statements_from_path_transport d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromPeriods.traces e
      (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem witt_from_even_periods : Deformation.FullWittCorollary.{u} :=
  witt_from_path_transport d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g
    c' a₀ r (RealCohomology.IntegralPencil.EvenFromPeriods.traces e
      (fun K _ _ ↦ (E₁.split K).quotients)) M
end BUFM.PositiveBG

end



end
