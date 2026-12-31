import CoreBatch10024
import CoreBatch10005
import Mathlib.RingTheory.PowerSeries.Inverse
import CoreBatch00134
import Mathlib.RingTheory.Henselian
import CoreBatch00198
import BUFM.CompleteEvaluation
import Mathlib.RingTheory.PowerSeries.Trunc
import CoreBatch00741


-- Positive.TheLoopAtThePunctureAsADeckSubstitutionOnTheOtherFibre
section


/-! # The turn at the puncture acts by a deck substitution up to a change of base point -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable {M : Type u} [CommGroup M] (u : M →* S) (hu : ∀ b, u b ^ d = 1)

variable {G : Type u} [Group G] (r : G → V →ₐ[S] V)

variable {K : Type u} [Field K] {w : RootIdeal K} {t : K}
    {s : inertia w →* G} {a : G} {F : Type u} [Field F] [Algebra S F]
    {j : AlgebraicClosure K →+* E}

variable {r} (A : AtSection z r t s j) (P : AtPuncture z r a F) {i : Level w}
    (v : rootsOfUnity i.degree (AInt K) →* S) (hv : ∀ b, v b ^ i.degree = 1)
    (he : ∀ b, algebraMap S E (v b) = j b.val.val.val)
    [IsDomain (RootRing i.degree z)] {I : Type u} [Fintype I]
    (β : RootRing i.degree z ⊗[S] V ≃ₐ[RootRing i.degree z] (I → RootRing i.degree z))

variable [IsDomain S] [IsDomain E] [CharZero E] [CharZero K] [CharZero F] [IsAlgClosed F]

include P he in
theorem AtPuncture.turn {c : S} (hc : IsPrimitiveRoot c i.degree)
    (x : Fibre t⁻¹ i) : ∃ y b, perm v hv (A.named β x) b y = y * a := by
  obtain ⟨σ,hσ⟩ := P.action
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap S F z) (NeZero.pos i.degree)
  have hn : y ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne _)] at hy
    exact P.nz hy.symm
  have ht : (σ y / y) ^ i.degree = 1 := by
    rw [div_pow,← map_pow,hy,AlgHom.commutes,div_self P.nz]
  obtain ⟨b,hb⟩ := all_roots j hc v hv he ht
  have ha : σ (evaluate y hy (radical i.degree z)) =
      evaluate y hy (radical i.degree z) * algebraMap S F (v b) := by
    rw [evaluate_apply,hb,mul_div_cancel₀ _ hn]
  obtain ⟨u,hu⟩ := secondary v hv (evaluate y hy) (points β _) P.chart b σ a ha hσ
    (A.named β x) (A.compatible β x)
  exact ⟨u,b,hu⟩

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheDeckTestFromAnAlgebraicSplittingOverTheRadicalRing
section


/-! # The two permutation tests follow from a splitting over the root algebra -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
variable {S T V E : Type u} [CommRing S] [CommRing T] [CommRing V] [CommRing E]
    [Algebra S T] [Algebra S V] [Algebra S E] {J : Type u} [Fintype J]

variable {d : ℕ} {z : S}

variable {M : Type u} [CommGroup M] (u : M →* S) (hu : ∀ b, u b ^ d = 1)

variable {G : Type u} [Group G] (r : G → V →ₐ[S] V)

variable {K : Type u} [Field K] {w : RootIdeal K} {t : K}
    {s : inertia w →* G} {a : G} {F : Type u} [Field F] [Algebra S F]
    {j : AlgebraicClosure K →+* E}

variable {r} (A : AtSection z r t s j) (P : AtPuncture z r a F) {i : Level w}
    (v : rootsOfUnity i.degree (AInt K) →* S) (hv : ∀ b, v b ^ i.degree = 1)
    (he : ∀ b, algebraMap S E (v b) = j b.val.val.val)
    [IsDomain (RootRing i.degree z)] {I : Type u} [Fintype I]
    (β : RootRing i.degree z ⊗[S] V ≃ₐ[RootRing i.degree z] (I → RootRing i.degree z))

variable [IsDomain S] [IsDomain E] [CharZero E] [CharZero K] [CharZero F] [IsAlgClosed F]

include A P β in
theorem finite_test {c : S} (hc : IsPrimitiveRoot c i.degree) : FiniteTest w t s a := by
  obtain ⟨v,hv,he⟩ := lift_roots j hc
  let x := point t⁻¹ i
  refine ⟨i,perm v hv (A.named β x),?_,⟨x,A.inertia_action v hv he β x⟩,?_⟩
  · exact right v hv (A.named β x) (A.compatible β x)
  · exact AtPuncture.turn A P v hv he β hc x

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EmbeddingThePuncturedFormalDiscInALaurentSeriesField
section




/-! # Embedding the punctured formal disc in the fraction field of a power series ring -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
open scoped PowerSeries
variable {A : Type u} [CommRing A] [IsDomain A] {F : Type u} [Field F] [Algebra A F]
    [IsFractionRing A F] {S : Type u} [CommRing S] [Algebra A⟦X⟧ S]
    [IsLocalization.Away (PowerSeries.X : A⟦X⟧) S]
    {R : Type u} [Field R] [Algebra F⟦X⟧ R] [IsFractionRing F⟦X⟧ R]

abbrev parameter (A S : Type u) [CommRing A] [CommRing S] [Algebra A⟦X⟧ S] :=
  algebraMap A⟦X⟧ S PowerSeries.X

theorem disc_embedding :
    ∃ f : S →+* R, Function.Injective f ∧
      f (parameter A S) = algebraMap F⟦X⟧ R PowerSeries.X := by
  let ι := (algebraMap F⟦X⟧ R).comp (PowerSeries.map (algebraMap A F))
  have hi : Function.Injective ι := (IsFractionRing.injective _ _).comp
    (PowerSeries.map_injective _ (IsFractionRing.injective _ _))
  have hu : IsUnit (ι PowerSeries.X) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ι hi).mpr PowerSeries.X_ne_zero)
  let f : S →+* R := IsLocalization.Away.lift _ hu
  have he (x : A⟦X⟧) : f (algebraMap A⟦X⟧ S x) = ι x := IsLocalization.Away.lift_eq _ hu x
  refine ⟨f,?_,?_⟩
  · apply IsLocalization.injective_of_map_algebraMap_zero
      (M:=Submonoid.powers (PowerSeries.X : A⟦X⟧))
    intro x hx
    rw [he] at hx
    rw [(map_eq_zero_iff ι hi).mp hx,map_zero]
  · rw [parameter,he]
    simp only [ι,RingHom.comp_apply,PowerSeries.map_X]

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheRootAlgebraOfTheActualPuncturedDiscIsADomain
section



/-! # The radical algebra over the punctured formal disc is a domain -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
open scoped PowerSeries
variable {A : Type u} [CommRing A] [IsDomain A] {F : Type u} [Field F] [Algebra A F]
    [IsFractionRing A F] {S : Type u} [CommRing S] [Algebra A⟦X⟧ S]
    [IsLocalization.Away (PowerSeries.X : A⟦X⟧) S]
    {R : Type u} [Field R] [Algebra F⟦X⟧ R] [IsFractionRing F⟦X⟧ R]

theorem radical_domain {d : ℕ} [NeZero d] :
    IsDomain (RootRing d (parameter A S)) := by
  let L := FractionRing A
  let D := FractionRing L⟦X⟧
  obtain ⟨f,hf,hx⟩ := disc_embedding (A:=A) (S:=S) (F:=L) (R:=D)
  letI : IsDomain S := hf.isDomain f
  let q := equation d (parameter A S)
  have hm : q.Monic := monic_X_pow_sub_C _ (NeZero.ne d)
  have hp : Irreducible (q.map f) := by
    unfold q equation
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,hx]
    exact irreducible_radical D PowerSeries.X_irreducible (NeZero.ne d)
  have hq := Monic.irreducible_of_irreducible_map f q hm hp
  apply AdjoinRoot.isDomain_of_prime
  refine ⟨hq.ne_zero,hq.not_isUnit,?_⟩
  intro x y h
  have h' (a : S[X]) : q.map f ∣ a.map f ↔ q ∣ a := Polynomial.map_dvd_map f hf hm
  have hh := (h' (x*y)).mpr h
  rw [Polynomial.map_mul] at hh
  exact (hp.prime.dvd_or_dvd hh).imp (h' x).mp (h' y).mp

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.PrimitiveRootsOnACompleteStrictlyLocalBase
section



/-! # Hensel lifting of primitive roots of order invertible in the residue field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
open scoped PowerSeries
open IsLocalRing
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [IsAlgClosed (ResidueField A)] {d : ℕ} [NeZero d] (hd : (d : ResidueField A) ≠ 0)

include hd in
theorem lift_primitive : ∃ b : A, IsPrimitiveRoot b d := by
  letI : NeZero (d : ResidueField A) := ⟨hd⟩
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ResidueField A) d
  obtain ⟨x,hx⟩ := residue_surjective (R:=A) ξ
  let f := X^d - C (1:A)
  have h₀ : f.eval x ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff]
    simp only [f,eval_sub,eval_pow,eval_X,eval_C,eval_one,map_sub,map_pow,hx,hξ.pow_eq_one,map_one,sub_self]
  have h₁ : IsUnit (residue A (f.derivative.eval x)) := by
    simp only [f,Polynomial.derivative_sub,derivative_X_pow,derivative_C,sub_zero,
      eval_mul,eval_C,eval_natCast,eval_pow,eval_X,map_mul,map_pow,map_natCast,hx]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hd (pow_ne_zero _ (hξ.ne_zero (NeZero.ne d))))
  obtain ⟨y,hy,hm⟩ := HenselianRing.is_henselian f
    (monic_X_pow_sub_C 1 (NeZero.ne d)) x h₀ h₁
  have he : residue A y = ξ := by
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,hx] at hm
    exact hm
  refine ⟨y,?_,?_⟩
  · simpa only [Polynomial.IsRoot,f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using hy
  · intro m h
    exact hξ.dvd_of_pow_eq_one m (by rw [← he,← map_pow,h,map_one])

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.RootsOfUnityOnThePuncturedFormalDisc
section


/-! # Constants of the punctured formal disc of order prime to the residue characteristic -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
open scoped PowerSeries
open IsLocalRing
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [IsAlgClosed (ResidueField A)] {d : ℕ} [NeZero d] (hd : (d : ResidueField A) ≠ 0)

abbrev Punctured (A : Type u) [CommRing A] :=
  Localization.Away (PowerSeries.X : A⟦X⟧)

def puncturedDomain (A : Type u) [CommRing A] [IsDomain A] :
    IsDomain (Punctured A) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors A⟦X⟧
    (powers_le_nonZeroDivisors_of_noZeroDivisors PowerSeries.X_ne_zero)

include hd in
theorem disc_roots [IsDomain A] : ∃ b : Punctured A, IsPrimitiveRoot b d := by
  obtain ⟨c,hc⟩ := lift_primitive hd
  have hi : Function.Injective (algebraMap A⟦X⟧ (Punctured A)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors PowerSeries.X_ne_zero)
  exact ⟨_,(hc.map_of_injective (PowerSeries.C_injective (R:=A))).map_of_injective hi⟩

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.AbhyankarForOneSmoothDivisorInAStrictLocalDisc
section


/-! # The one divisor theorem and the residue characteristic of the specified prolongation -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
open scoped PowerSeries
open IsLocalRing
variable {K : Type u} [Field K] {w : RootIdeal K} {v : Place K} {t : K}
    {G : Type u} [Group G] {s : inertia w →* G} {a : G}

/-- SGA 1, XIII, 5.3.0 and Corollary 5.3 applied to the smooth coordinate
divisor of the complete strictly local disc. -/
def Raynaud : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)],
    ringChar (ResidueField A) ≠ 0 →
    ∀ (V : Type u) [CommRing V] [Algebra (Punctured A) V] [Module.Finite (Punctured A) V]
    [Module.Flat (Punctured A) V] [Algebra.Etale (Punctured A) V],
    ∃ d : ℕ, (d : ResidueField A) ≠ 0 ∧
      let T := RootRing d (parameter A (Punctured A))
      ∃ (I : Type u) (_ : Fintype I), Nonempty (T ⊗[Punctured A] V ≃ₐ[T] (I → T))

theorem degree_allowed {A : Type u} [CommRing A] [IsLocalRing A] (hw : Above w v)
    (h : ringChar (ResidueField A) = Primes.below v)
    {d : ℕ} (hd : (d : ResidueField A) ≠ 0) : (d : AInt K) ∉ w := by
  intro hm
  have hv : (d : OK K) ∈ v.val :=
    (hw.2 d).mpr ⟨_,hm,by simp⟩
  apply hd
  rw [ringChar.spec,h]
  apply (ringChar.spec _ _).mp
  rw [← map_natCast (Ideal.Quotient.mk v.val),Ideal.Quotient.eq_zero_iff_mem]
  exact hv

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.FinitePoleMonodromyFromTheOneDivisorTheorem
section



/-! # From the punctured disc model to the finite monodromy test by the one divisor theorem -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
open scoped PowerSeries
open IsLocalRing
variable {K : Type u} [Field K] {w : RootIdeal K} {v : Place K} {t : K}
    {G : Type u} [Group G] {s : inertia w →* G} {a : G}

structure DiscModel (v : Place K) (t : K) (s : inertia w →* G) (a : G) where
  A : Type u
  [localRing : CommRing A]
  [domain : IsDomain A]
  [valuation : IsDiscreteValuationRing A]
  [zero : CharZero A]
  [complete : IsAdicComplete (maximalIdeal A) A]
  [closed : IsAlgClosed (ResidueField A)]
  residue : ringChar (ResidueField A) = Primes.below v
  V : Type u
  [cover : CommRing V]
  [over : Algebra (Punctured A) V]
  [finite : Module.Finite (Punctured A) V]
  [flat : Module.Flat (Punctured A) V]
  [etale : Algebra.Etale (Punctured A) V]
  r : G → V →ₐ[Punctured A] V
  E : Type u
  [sectionField : Field E]
  [zeroE : CharZero E]
  [atSection : Algebra (Punctured A) E]
  j : AlgebraicClosure K →+* E
  sectionPoint : AtSection (parameter A (Punctured A)) r t s j
  F : Type u
  [genericField : Field F]
  [zeroF : CharZero F]
  [bar : IsAlgClosed F]
  [atGeneric : Algebra (Punctured A) F]
  geometric : AtPuncture (parameter A (Punctured A)) r a F

attribute [instance] DiscModel.localRing DiscModel.domain DiscModel.valuation DiscModel.zero
    DiscModel.complete DiscModel.closed DiscModel.cover DiscModel.over DiscModel.finite
    DiscModel.flat DiscModel.etale DiscModel.sectionField DiscModel.zeroE DiscModel.atSection
    DiscModel.genericField DiscModel.zeroF DiscModel.bar DiscModel.atGeneric

theorem DiscModel.decks [NumberField K] (R : Raynaud.{u})
    (hw : Above w v) (X : DiscModel v t s a) : FiniteTest w t s a := by
  have hn : ringChar (ResidueField X.A) ≠ 0 := X.residue.symm ▸ (RationalSet.prime v).ne_zero
  obtain ⟨d,hd,I,hI,⟨β⟩⟩ := R X.A hn X.V
  let i : Level w := ⟨d,degree_allowed hw X.residue hd⟩
  letI : NeZero d := ⟨by intro h; simp [h] at hd⟩
  letI := puncturedDomain X.A
  letI := radical_domain (A:=X.A) (S:=Punctured X.A) (d:=i.degree)
  obtain ⟨c,hc⟩ := disc_roots hd
  exact finite_test (i:=i) X.sectionPoint X.geometric β hc

end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheInverseCoordinateOnThePuncturedDiscOmitsTheRootsOfUnity
section


/-! # The identity at infinity and the omitted roots -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace OpenLine
open scoped PowerSeries
variable {A : Type u} [CommRing A] {m p : ℕ} {R : Type u} [CommRing R]

/-- The coordinate on the original affine line near infinity. -/
def coordinate (A : Type u) [CommRing A] : Punctured A :=
  IsLocalization.Away.invSelf (PowerSeries.X : A⟦X⟧)

theorem coordinate_eq (A : Type u) [CommRing A] :
    parameter A (Punctured A) * coordinate A = 1 :=
  IsLocalization.Away.mul_invSelf (PowerSeries.X : A⟦X⟧)

theorem away_roots (A : Type u) [CommRing A] (hm : m ≠ 0) :
    IsUnit (coordinate A ^ m - 1) := by
  have h : IsUnit (1 - (PowerSeries.X : A⟦X⟧)^m) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,map_sub,map_one,map_pow,
      PowerSeries.constantCoeff_X,zero_pow hm,sub_zero]
    exact isUnit_one
  have h₁ : IsUnit (1 - parameter A (Punctured A) ^ m) := by
    simpa only [map_sub,map_one,map_pow] using h.map (algebraMap A⟦X⟧ (Punctured A))
  have h₂ : IsUnit (coordinate A) := ⟨⟨_,_,(mul_comm _ _).trans (coordinate_eq A),coordinate_eq A⟩,rfl⟩
  have he : parameter A (Punctured A) ^ m * coordinate A ^ m = 1 := by
    rw [← mul_pow,coordinate_eq,one_pow]
  simpa only [sub_mul,one_mul,he] using h₁.mul (h₂.pow m)

end OpenLine
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheValueOfATruncationAtAPointInTheIdeal
section




/-! # Truncated evaluation in the quotients by the powers of an ideal -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace SeriesPoint
open scoped PowerSeries
open Polar
variable {A : Type u} [CommRing A] {I : Ideal A} {a : A} {m n : ℕ}

def reduceAt (I : Ideal A) (a : A) (n : ℕ) : A[X] →+* Lower I n :=
  (πn I n).comp (evalRingHom a)

theorem eq_at_jet (ha : a ∈ I) (f g : A[X])
    (he : ∀ s < n, f.coeff s = g.coeff s) :
    reduceAt I a n f = reduceAt I a n g := by
  have hd : X^n ∣ f - g := X_pow_dvd_iff.mpr fun i hi ↦ by
    rw [coeff_sub,he i hi,sub_self]
  have hx : reduceAt I a n X ^ n = 0 := by
    rw [reduceAt,RingHom.comp_apply,coe_evalRingHom,eval_X,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha _)
  obtain ⟨t,ht⟩ := hd
  rw [← sub_eq_zero,← map_sub,ht,map_mul,map_pow,hx,zero_mul]

theorem stabilize (ha : a ∈ I) (h : m ≤ n) (f : A⟦X⟧) :
    lower I h (reduceAt I a n (f.trunc n)) = reduceAt I a m (f.trunc m) := by
  change πn I m _ = _
  apply eq_at_jet ha
  intro s hs
  rw [PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,if_pos hs,if_pos (hs.trans_le h)]

end SeriesPoint
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ACompleteStrictLocalRingWithAnActionOfTheGivenInertiaGroup
section



/-! # The strictly local coefficient ring at a prolongation of a place -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Unramified
open IsLocalRing
open scoped PowerSeries
variable {K : Type u} [Field K] {v : Place K} {w : RootIdeal K} {t : K}

/-- A complete discrete valuation ring over the given place in
a field containing the fixed algebraic closure of the number field. -/
structure Strict (v : Place K) (w : RootIdeal K) where
  A : Type u
  [localRing : CommRing A]
  [domain : IsDomain A]
  [valuation : IsDiscreteValuationRing A]
  [complete : IsAdicComplete (maximalIdeal A) A]
  [closed : IsAlgClosed (ResidueField A)]
  E : Type u
  [field : Field E]
  j : AlgebraicClosure K →+* E
  b : A →+* E
  e : OK K →+* A
  center : ∀ x, e x ∈ maximalIdeal A ↔ x ∈ v.val
  agrees : ∀ x, b (e x) = j (algebraMap K (AlgebraicClosure K) x.val)
  lift : ∀ g : inertia w, ∃ σ : E →+* E,
    (∀ x, σ (j x) = j (actOn g.val x)) ∧ ∀ y, σ (b y) = b y

attribute [instance] Strict.localRing Strict.domain Strict.valuation Strict.complete
    Strict.closed Strict.field

def StrictExtensions : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (v : Place K) (w : RootIdeal K),
    Above w v → Nonempty (Strict v w)

end Unramified
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EvaluationAtInfinityInvertsTheIntegralDiscriminantOfTheOpenLine
section


/-! # A map from the good integral base at every allowed residue prime -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace OpenLine
open scoped PowerSeries
variable {A : Type u} [CommRing A] {m p : ℕ} {R : Type u} [CommRing R]


open IsLocalRing

def denominator (R : Type u) [CommRing R] (m p : ℕ) : R[X] :=
  ((m*p : ℕ) : R[X]) * (X^m - 1)

def atInfinity (e : R →+* A) : R[X] →+* Punctured A :=
  Polynomial.eval₂RingHom
    ((algebraMap A⟦X⟧ (Punctured A)).comp ((PowerSeries.C (R:=A)).comp e)) (coordinate A)

theorem atInfinity_X (e : R →+* A) : atInfinity e X = coordinate A := by
  simp [atInfinity]

theorem atInfinity_C (e : R →+* A) (a : R) :
    atInfinity e (C a) = algebraMap A⟦X⟧ (Punctured A) (PowerSeries.C A (e a)) := by
  simp [atInfinity]

theorem atInfinity_unit [IsLocalRing A] (e : R →+* A)
    (h : ¬ringChar (ResidueField A) ∣ m*p) :
    IsUnit (atInfinity e (denominator R m p)) := by
  rw [denominator,map_mul,map_natCast,map_sub,map_one,map_pow,atInfinity_X]
  have hm : m ≠ 0 := by intro hm; simp [hm] at h
  have hs : IsUnit ((m*p : ℕ):A) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast]
    exact fun h₀ ↦ h ((ringChar.spec _ _).mp h₀)
  refine IsUnit.mul ?_ (away_roots A hm)
  simpa only [map_natCast] using (hs.map (PowerSeries.C A)).map (algebraMap A⟦X⟧ (Punctured A))

end OpenLine
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheFiniteEvaluationMapsOnFormalSeriesInOneVariable
section


/-! # The multiplicative evaluation maps and their values on the generators -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace SeriesPoint
open scoped PowerSeries
open Polar
variable {A : Type u} [CommRing A] {I : Ideal A} {a : A} {m n : ℕ}

def evalJet (ha : a ∈ I) (n : ℕ) : A⟦X⟧ →+* Lower I n where
  toFun f := reduceAt I a n (f.trunc n)
  map_add' f g := by rw [PowerSeries.trunc_add,map_add]
  map_zero' := by rw [PowerSeries.trunc_zero,map_zero]
  map_one' := by
    rw [← map_one (reduceAt I a n)]
    apply eq_at_jet ha
    intro s hs
    rw [PowerSeries.coeff_trunc,if_pos hs,PowerSeries.coeff_one,coeff_one]
  map_mul' f g := by
    rw [← map_mul]
    apply eq_at_jet ha
    intro s hs
    rw [PowerSeries.coeff_trunc,if_pos hs,
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hs,← Polynomial.coe_mul,
      Polynomial.coeff_coe]

theorem evalJet_C (ha : a ∈ I) (n : ℕ) (x : A) :
    evalJet ha n (PowerSeries.C A x) = πn I n x := by
  have he : reduceAt I a n (C x) = πn I n x := by simp [reduceAt]
  rw [← he]
  apply eq_at_jet ha
  intro s hs
  rw [PowerSeries.coeff_trunc,if_pos hs,PowerSeries.coeff_C,coeff_C]

theorem evalJet_X (ha : a ∈ I) (n : ℕ) :
    evalJet ha n PowerSeries.X = πn I n a := by
  have he : reduceAt I a n X = πn I n a := by simp [reduceAt]
  rw [← he]
  apply eq_at_jet ha
  intro s hs
  rw [PowerSeries.coeff_trunc,if_pos hs,PowerSeries.coeff_X,coeff_X]
  simp only [eq_comm (a:=s)]

end SeriesPoint
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ASectionOfTheFormalDiscFromAdicCompleteness
section


/-! # Assembling the section over the complete coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace SeriesPoint
open scoped PowerSeries
open Polar
variable {A : Type u} [CommRing A] {I : Ideal A} {a : A} {m n : ℕ}

theorem evaluate [IsAdicComplete I A] (ha : a ∈ I) :
    ∃ f : A⟦X⟧ →+* A, (∀ x, f (PowerSeries.C A x) = x) ∧ f PowerSeries.X = a := by
  obtain ⟨f,hf⟩ := Series.assemble I (evalJet ha)
    (fun h ↦ RingHom.ext (stabilize ha h))
  refine ⟨f,fun x ↦ ?_,?_⟩
  · exact Patch.eq_of_precisions I fun n ↦ (hf _ _).trans (evalJet_C ha n x)
  · exact Patch.eq_of_precisions I fun n ↦ (hf _ _).trans (evalJet_X ha n)

end SeriesPoint
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheRingMapFromTheOpenIntegralLineToThePuncturedFormalDisc
section


/-! # The open integral line and the restriction homomorphism at infinity -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace OpenLine
open scoped PowerSeries
variable {A : Type u} [CommRing A] {m p : ℕ} {R : Type u} [CommRing R]


open IsLocalRing

abbrev Base (R : Type u) [CommRing R] (m p : ℕ) :=
  Localization.Away (denominator R m p)

def ofPoly (m p : ℕ) : R[X] →+* Base R m p := algebraMap _ _

variable [IsLocalRing A] (e : R →+* A) (h : ¬ ringChar (ResidueField A) ∣ m*p)

def mapToDisc : Base R m p →+* Punctured A :=
  IsLocalization.Away.lift (denominator R m p) (atInfinity_unit e h)

theorem disc_poly (f : R[X]) : mapToDisc e h (ofPoly m p f) = atInfinity e f :=
  IsLocalization.Away.lift_eq _ _ f

theorem disc_X : mapToDisc e h (ofPoly m p X) = coordinate A := by
  rw [disc_poly,atInfinity_X]

theorem disc_C (x : R) : mapToDisc e h (ofPoly m p (C x)) =
    algebraMap A⟦X⟧ (Punctured A) (PowerSeries.C A (e x)) := by
  rw [disc_poly,atInfinity_C]

theorem disc_inverse :
    parameter A (Punctured A) * mapToDisc e h (ofPoly m p X) = 1 := by
  rw [disc_X,coordinate_eq]

end OpenLine
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheCharacteristicsAndCenterOfTheLocalCoefficientRing
section


/-! # The characteristic of the two fields and the embedding of the integers -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Unramified
open IsLocalRing
open scoped PowerSeries
variable {K : Type u} [Field K] {v : Place K} {w : RootIdeal K} {t : K}

variable (D : Strict v w)

theorem Strict.char_E [CharZero K] : CharZero D.E :=
  (RingHom.charZero_iff D.j.injective).mp inferInstance

theorem Strict.char_A [CharZero K] : CharZero D.A := by
  letI := D.char_E
  exact D.b.charZero

theorem Strict.residue_prime :
    ringChar (ResidueField D.A) = Primes.below v := by
  letI : CharP (ResidueField D.A) (Primes.below v) := by
    constructor
    intro n
    rw [← map_natCast (residue D.A),← map_natCast D.e,residue_eq_zero_iff,D.center,
      Primes.below,← ringChar.spec,← map_natCast (Ideal.Quotient.mk v.val),
      Ideal.Quotient.eq_zero_iff_mem]
  exact ringChar.eq _ _

theorem Strict.injective : Function.Injective D.e := by
  intro x y h
  have he := congrArg D.b h
  rw [D.agrees,D.agrees] at he
  exact Subtype.ext ((algebraMap K (AlgebraicClosure K)).injective (D.j.injective he))

end Unramified
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
