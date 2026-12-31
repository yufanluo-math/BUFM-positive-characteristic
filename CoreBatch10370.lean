import CoreBatch10365
import CoreBatch00464
import CoreBatch10361
import CoreBatch00480
import CoreBatch10329
import CoreBatch00296
import CoreBatch10272
import CoreBatch10339
import Mathlib.RingTheory.Nilpotent.Exp
import CoreBatch00453


-- Positive.ComparisonOverSplitCoefficientFields
section



/-! # Comparison before extending the coefficient field -/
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

def splitComponent (Φ : RationalTheory.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      T.rationalSmooth J Φ (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.rationalHodge J (algebraMap N K ζ) κ hx ∧
        T.rationalComponent J κ hx (algebraMap H K t)

omit [NumberField N] in
theorem splitComponent.crystal {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.splitComponent Φ hn P) : T.splitCrystal Φ hn P := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht
  letI := matrixOrder ι
  obtain ⟨s,a⟩ := h w z Q' hr hd hs t ht
  refine ⟨s,?_⟩
  intro V _ κ ξ hx
  obtain ⟨b,c⟩ := a κ hx
  exact ⟨b,c.crystal⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.HodgePeriodsWithTheGivenEmbeddingOfTheCMField
section



/-! # The period comparisons with the root of unity transported along the section -/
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

def periodsOnConstants (Φ : RationalTheory.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      T.rationalSmooth J Φ (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.rationalHodge J (algebraMap N K ζ) κ hx ∧
        T.rationalComponent J κ hx (algebraMap H K t)

omit [NumberField N] in
theorem periodsOnConstants.all {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.periodsOnConstants Φ hn P) : T.splitComponent Φ hn P := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht
  exact h w Q' hr hd (FieldView.Rigidity.constants_of_square hs) t ht

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheIntegralSummandAtAnEmbedding
section


/-! # Transport of the projected lattice to an embedded coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Module Matrix Polynomial
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 380000
open RealOrder
namespace RealOrder.ReductionMap.LatticeAction
variable {R k Δ W : Type u} [CommRing R] [Field k] [Group Δ]
    [Fintype W] [DecidableEq W] (j : R →+* k) {P : Matrix W W R} {A : Δ →* Matrix W W R}
    (h : ∀ g, Commute (A g) P)

def extend : Image P →+ Image (j.mapMatrix P) where
  toFun x := ⟨j ∘ x.val,by
    obtain ⟨y,hy⟩ := x.property
    refine ⟨j ∘ y,?_⟩
    rw [← hy]
    exact funext fun i ↦ (j.map_mulVec P y i).symm⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero j)
  map_add' x y := Subtype.ext (funext fun i ↦ map_add j (x.val i) (y.val i))

theorem faithful (hj : Function.Injective j) :
    Function.Injective (extend j (P:=P)) := by
  intro x y he
  exact Subtype.ext (funext fun i ↦ hj (congrFun (congrArg Subtype.val he) i))

def embedded (g : Δ) : End k (Image (j.mapMatrix P)) :=
  restrict (A := j.mapMatrix.toMonoidHom.comp A) (fun z ↦ (h z).map j.mapMatrix) g

theorem intertwine (g : Δ) (x : Image P) :
    extend j (restrict h g x) = embedded j h g (extend j x) := by
  apply Subtype.ext
  exact funext fun i ↦ j.map_mulVec (A g) x.val i

end RealOrder.ReductionMap.LatticeAction

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.TheSquareRelationOnTheIntegralBettiSummand
section



/-! # The quadratic equation descends to the coefficient order -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Module Matrix Polynomial
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 380000
open RealOrder
namespace RealOrder.ReductionMap.LatticeAction
variable {R k Δ W : Type u} [CommRing R] [Field k] [Group Δ]
    [Fintype W] [DecidableEq W] (j : R →+* k) {P : Matrix W W R} {A : Δ →* Matrix W W R}
    (h : ∀ g, Commute (A g) P)

theorem difference (g : Δ) (x : Image P) :
    extend j ((restrict h g - 1) x) = (embedded j h g - 1) (extend j x) := by
  simp only [LinearMap.sub_apply,End.one_apply,map_sub,intertwine]

theorem integral_square (hj : Function.Injective j) (g : Δ) {n : ℕ}
    (hx : atOne (embedded j h g) n) : (restrict h g - 1)^2 = 0 := by
  apply LinearMap.ext
  intro x
  apply faithful j hj
  rw [sq,End.mul_apply,difference,difference,← End.mul_apply,← sq,hx.square,
    LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

end RealOrder.ReductionMap.LatticeAction

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.TheDeckEquivalenceOnTheProjectedMiddleCohomology
section


/-! # Restricting a deck operator and its inverse to a projected space -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 400000
namespace Deck
open RealOrder ReductionMap
variable {R k Δ V : Type u} [CommRing R] [Field k] [Group Δ] [Fintype V] [DecidableEq V]
    {P : Matrix V V k}

variable {B D : Matrix V V k}

def onImage (hB : Commute B P) : End k (Image P) :=
  (Matrix.toLin' B).restrict (p:=Image P) (q:=Image P) (by
    rintro _ ⟨x,rfl⟩
    refine ⟨B *ᵥ x,?_⟩
    simp only [Matrix.toLin'_apply,Matrix.mulVec_mulVec,hB.eq])

def equiv (hB : Commute B P) (hD : Commute D P) (he : B * D = 1) :
    Image P ≃ₗ[k] Image P :=
  LinearEquiv.ofLinear (onImage hB) (onImage hD)
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change B *ᵥ D *ᵥ x.val = x.val
      rw [mulVec_mulVec,he,one_mulVec])
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change D *ᵥ B *ᵥ x.val = x.val
      rw [mulVec_mulVec,Matrix.mul_eq_one_comm.mp he,one_mulVec])

theorem powers (hB : Commute B P) (hD : Commute D P) (he : B * D = 1)
    (a : ℕ) (x : Image P) :
    ((equiv hB hD he ^ a) x).val = B ^ a *ᵥ x.val := by
  induction a with
  | zero => rw [pow_zero,pow_zero,one_mulVec]; rfl
  | succ a ih =>
    rw [pow_succ',LinearEquiv.mul_apply]
    change B *ᵥ ((equiv hB hD he ^ a) x).val = _
    rw [ih,mulVec_mulVec,pow_succ']

end Deck
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.MonodromyConjugacyOnTheEmbeddedIntegralImage
section



/-! # Conjugation by the restricted deck equivalence at a complex embedding -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 400000
namespace Deck
open RealOrder ReductionMap
variable {R k Δ V : Type u} [CommRing R] [Field k] [Group Δ] [Fintype V] [DecidableEq V]
    {P : Matrix V V k}

variable {P₀ : Matrix V V R} {A : Δ →* Matrix V V R}
    (j : R →+* k) (hs : ∀ g, Commute (A g) P₀)
    {B D : Matrix V V R} (hB : Commute B P₀) (hD : Commute D P₀) (he : B * D = 1)

def lift : Image (j.mapMatrix P₀) ≃ₗ[k] Image (j.mapMatrix P₀) :=
  equiv (hB.map j.mapMatrix) (hD.map j.mapMatrix)
    (by rw [← map_mul,he,map_one])

theorem lift_power (n : ℕ) (x : Image (j.mapMatrix P₀)) :
    ((lift j hB hD he ^ n) x).val = j.mapMatrix (B ^ n) *ᵥ x.val := by
  rw [lift,powers,map_pow]

theorem conjugate (g h : Δ) (n : ℕ) (hg : A g * B ^ n = B ^ n * A h) :
    LatticeAction.embedded j hs g =
      (lift j hB hD he ^ n).conj (LatticeAction.embedded j hs h) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (lift j hB hD he ^ n).surjective x
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [lift_power]
  change j.mapMatrix (A g) *ᵥ ((lift j hB hD he ^ n) y).val =
    j.mapMatrix (B ^ n) *ᵥ j.mapMatrix (A h) *ᵥ y.val
  rw [lift_power,mulVec_mulVec,mulVec_mulVec,← map_mul,hg,map_mul]

end Deck
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.WeilExponentialTrace
section



/-! # Trace invariance under the Weil–Deligne exponential and unipotent factors -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module Reduction Primes
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 280000

variable {n : ℕ} {N A B : Square n} {x : ℂ}

theorem twist_power (h : N * A = x • (A * N)) (i : ℕ) :
    N^i * A = x^i • (A * N^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',pow_succ',Matrix.mul_assoc,ih,Matrix.mul_smul,← Matrix.mul_assoc,h,
      Matrix.smul_mul,← MulAction.mul_smul,mul_comm (x^i),Matrix.mul_assoc]

theorem trace_twisted (h : N * A = x • (A * N)) (hn : IsNilpotent N) (i : ℕ) :
    trace (A * N ^ (i+1)) = 0 := by
  have he := twist_power h (i+1)
  by_cases hx : x^(i+1) = 1
  · rw [hx,one_smul] at he
    have hc : Commute A (N^(i+1)) := he.symm
    exact isNilpotent_iff_eq_zero.mp
      (Matrix.isNilpotent_trace_of_isNilpotent (hc.isNilpotent_mul_right (hn.pow_of_pos (Nat.succ_ne_zero i))))
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_mul_comm,Matrix.trace_smul,smul_eq_mul] at ht
  exact (mul_eq_zero.mp (show (x^(i+1)-1) * (A * N^(i+1)).trace = 0 by
    rw [sub_mul,one_mul,← ht,sub_self])).resolve_left (sub_ne_zero.mpr hx)

theorem trace_series (h : N * A = x • (A * N)) (hn : IsNilpotent N)
    (s : Finset ℕ) (f : ℕ → ℂ) :
    trace (A * (1 + ∑ i ∈ s, f i • N^(i+1))) = trace A := by
  simp only [Matrix.mul_add,Matrix.mul_one,Matrix.mul_sum,Matrix.trace_add,Matrix.trace_sum,
    Matrix.mul_smul,Matrix.trace_smul,trace_twisted h hn,smul_zero,Finset.sum_const_zero,add_zero]

theorem trace_unipotent (hc : Commute A B) (h : IsNilpotent (B - 1)) :
    trace (A * B) = trace A := by
  have ht := (hc.sub_right (Commute.one_right _)).isNilpotent_mul_right h
  have he := isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent ht)
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,sub_eq_zero] at he

end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.CommonExponentialDegree
section


/-! # The common truncation of the local exponential polynomial -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module Reduction Primes
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 280000

variable {n : ℕ} {N A B : Square n} {x : ℂ}

def coeff (x : ℂ) (i : ℕ) := ((Nat.factorial (i+1) : ℂ)⁻¹) * x^(i+1)

theorem series_eq (N : Square n) (x : ℂ) :
    series (x • N) = 1 + ∑ i ∈ Finset.range (n+1), coeff x i • N^(i+1) := by
  rw [series,tail,Matrix.mul_add,Matrix.mul_one,Finset.sum_range_succ',add_comm _ (coeff x 0 • _)]
  have he : coeff x 0 = x := by simp [coeff]
  rw [he,pow_one,Matrix.mul_sum,Matrix.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.mul_smul,← pow_succ',← pow_succ',smul_pow,smul_smul]
  rfl

theorem longer (hn : N^n = 0) {q : ℕ} (hq : n ≤ q) (x : ℂ) :
    series (x • N) = 1 + ∑ i ∈ Finset.range (q+1), coeff x i • N^(i+1) := by
  rw [series_eq]
  congr 1
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq)) ?_
  intro i _ hi
  rw [Finset.mem_range] at hi
  rw [pow_eq_zero_of_le (show n ≤ i+1 by omega) hn,smul_zero]

theorem trace_exp (h : N * A = x • (A * N)) (hn : IsNilpotent N) (v : ℂ) :
    trace (A * series (v • N)) = trace A := by
  rw [series_eq,trace_series h hn]

end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.ExponentialLawOfMonodromy
section





/-! # The nilpotent exponential and the truncation used for local parameters -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil
open scoped Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 330000

open Common ScalarTransport
namespace SingleLift
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {z f : Frobenius K}
    {p q : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {σ τ : G}


variable {n : ℕ} {N M A B : Square n} {a b c : ℂ}

theorem series_exponential (hn : N^n = 0) (x : ℂ) :
    series (x • N) = IsNilpotent.exp (x • N) := by
  have hz : (x • N)^(n+2) = 0 := by
    rw [smul_pow,pow_eq_zero_of_le (show n ≤ n+2 by omega) hn,smul_zero]
  rw [IsNilpotent.exp_eq_sum hz,Finset.sum_range_succ',series_eq,add_comm (1 : Square n)]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul]
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← Rat.cast_smul_eq_qsmul ℂ,Rat.cast_inv,Rat.cast_natCast,smul_pow,smul_smul]
  rfl

theorem series_add (hn : N^n = 0) (a b : ℂ) :
    series ((a+b) • N) = series (a • N) * series (b • N) := by
  have h : IsNilpotent N := ⟨n,hn⟩
  rw [series_exponential hn,series_exponential hn,series_exponential hn,add_smul,
    IsNilpotent.exp_add_of_commute (((Commute.refl N).smul_left a).smul_right b) (h.smul a) (h.smul b)]

theorem series_sub (hn : N^n = 0) (a : ℂ) : series (a • N) * series ((-a) • N) = 1 := by
  rw [← series_add hn,add_neg_cancel,zero_smul,series_zero]

theorem log_conj (hn : N^n = 0) (B : GL (Fin n) ℂ) (ha : a ≠ 0)
    (h : conjugation B (series (a • N)) = series ((a*b) • N)) :
    conjugation B N = b • N := by
  have h₀ : IsNilpotent N := ⟨n,hn⟩
  rw [Uniqueness.conj_series,Uniqueness.conj_smul,← smul_smul] at h
  exact smul_right_injective _ ha (Uniqueness.injective
    ((h₀.map (conjugation B)).smul _) ((h₀.smul b).smul _) h)

end SingleLift
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.UnipotentFrobeniusPowers
section


/-! # The unipotent correction for integral powers of a Frobenius lift -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil
open scoped Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 330000

open Common ScalarTransport
namespace SingleLift
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {z f : Frobenius K}
    {p q : ℕ} [Fact p.Prime]
    {G : Type u} [Group G]


variable {n : ℕ} {N M A B : Square n} {a b c : ℂ}

variable {U : GL (Fin n) ℂ}

theorem unipotent_nat (h : IsNilpotent (U.val-1)) (d : ℕ) :
    IsNilpotent ((U^d).val - 1) := by
  rw [Units.val_pow_eq_pow_val,← mul_geom_sum]
  exact (Commute.sum_right _ _ _ fun i _ ↦
    ((Commute.refl U.val).pow_right i).sub_left (Commute.one_left _)).isNilpotent_mul_left h

theorem unipotent_inv (h : IsNilpotent (U.val-1)) : IsNilpotent (U⁻¹.val-1) := by
  have he : U⁻¹.val-1 = -(U⁻¹.val * (U.val-1)) := by
    rw [mul_sub,Units.inv_mul,mul_one,neg_sub]
  rw [he]
  have hc : Commute U⁻¹.val U.val := (Commute.refl U.val).units_inv_left
  exact ((hc.sub_right (Commute.one_right _)).isNilpotent_mul_right h).neg

theorem unipotent_power (h : IsNilpotent (U.val-1)) (d : ℤ) :
    IsNilpotent ((U^d).val-1) := by
  cases d with
  | ofNat i => rw [Int.ofNat_eq_coe,zpow_natCast]; exact unipotent_nat h i
  | negSucc i => rw [zpow_negSucc]; exact unipotent_inv (unipotent_nat h _)

variable (ρ s : G →* GL (Fin n) ℂ) (U : GL (Fin n) ℂ)

def corrections : Subgroup G where
  carrier := {x | Commute (s x) U ∧ ∃ d : ℤ, ρ x = s x * U^d}
  one_mem' := by simp only [Set.mem_setOf_eq,map_one]; exact ⟨Commute.one_left _,0,by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,d,hd⟩ ⟨hy,e,he⟩
    refine ⟨by rw [map_mul]; exact hx.mul_left hy,d+e,?_⟩
    rw [map_mul,hd,he,map_mul,zpow_add,mul_assoc,← mul_assoc (U^d),
      (hy.zpow_right d).symm.eq,mul_assoc,mul_assoc]
  inv_mem' := by
    rintro x ⟨hx,d,hd⟩
    refine ⟨by rw [map_inv]; exact hx.inv_left,-d,?_⟩
    rw [map_inv,hd,_root_.mul_inv_rev,map_inv,zpow_neg,(hx.zpow_right d).inv_left.inv_right.eq]

theorem correction (h : IsNilpotent (U.val-1)) {x : G} (hx : x ∈ corrections ρ s U) :
    ∃ V : Square n, Commute (s x).val V ∧ IsNilpotent (V-1) ∧
      (ρ x).val = (s x).val * V := by
  obtain ⟨hc,d,hd⟩ := hx
  exact ⟨_,(hc.zpow_right d).units_val,unipotent_power h _,congrArg Units.val hd⟩

end SingleLift
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.WeilTracesBeforeTheTwoSemisimplifications
section



/-! # The trace of the Weil restriction before removing the exponential and the unipotent part -/

noncomputable section
namespace BUFM.Patch.Monodromy.Expansion.WeilData
open Matrix
universe u v
set_option maxHeartbeats 2500000
variable {G F : Type u} [Group G] [Field F]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N A B : Matrix ι ι F} {x : F}
    {D : Expansion G F} {r : G →* Matrix ι ι F}
theorem twist_power (h : N * A = x • (A * N)) (i : ℕ) :
    N^i * A = x^i • (A * N^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',pow_succ',Matrix.mul_assoc,ih,Matrix.mul_smul,← Matrix.mul_assoc,h,
      Matrix.smul_mul,← MulAction.mul_smul,mul_comm (x^i),Matrix.mul_assoc]

theorem trace_twisted (h : N * A = x • (A * N)) (hn : IsNilpotent N) (i : ℕ) :
    trace (A * N ^ (i+1)) = 0 := by
  have he := twist_power h (i+1)
  by_cases hx : x^(i+1) = 1
  · rw [hx,one_smul] at he
    have hc : Commute A (N^(i+1)) := he.symm
    exact isNilpotent_iff_eq_zero.mp
      (Matrix.isNilpotent_trace_of_isNilpotent (hc.isNilpotent_mul_right (hn.pow_of_pos (Nat.succ_ne_zero i))))
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_mul_comm,Matrix.trace_smul,smul_eq_mul] at ht
  exact (mul_eq_zero.mp (show (x^(i+1)-1) * (A * N^(i+1)).trace = 0 by
    rw [sub_mul,one_mul,← ht,sub_self])).resolve_left (sub_ne_zero.mpr hx)

theorem trace_series (h : N * A = x • (A * N)) (hn : IsNilpotent N)
    (s : Finset ℕ) (f : ℕ → F) :
    trace (A * (1 + ∑ i ∈ s, f i • N^(i+1))) = trace A := by
  simp only [Matrix.mul_add,Matrix.mul_one,Matrix.mul_sum,Matrix.trace_add,Matrix.trace_sum,
    Matrix.mul_smul,Matrix.trace_smul,trace_twisted h hn,smul_zero,Finset.sum_const_zero,add_zero]

theorem trace_unipotent (hc : Commute A B) (h : IsNilpotent (B - 1)) :
    trace (A * B) = trace A := by
  have ht := (hc.sub_right (Commute.one_right _)).isNilpotent_mul_right h
  have he := isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent ht)
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,sub_eq_zero] at he

theorem trace_semisimple (Q : WeilData D r) (g : G) : (r g).trace = (Q.ss g).trace := by
  rw [Q.comparison,trace_series (Q.twist g) Q.nil]
  obtain ⟨U,hc,hn,he⟩ := Q.unip g
  rw [he,trace_unipotent hc hn]
end BUFM.Patch.Monodromy.Expansion.WeilData

end
end


-- Positive.CombiningMonodromyWordsAtDistinctPrimes
section


/-! # Combining words at distinct residue characteristics -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual
variable {α : Type u} {G : Divisors J → Type u} [∀ i, Group (G i)]
    (π : ∀ i, FreeGroup α →* G i)
    (orders : ∀ i x, π i (FreeGroup.of x) ^ prime i = 1)

include orders in
theorem simultaneous (h : Good J) (t : ∀ i, G i) (hs : ∀ i, t i ∈ (π i).range) :
    ∃ w, ∀ i, π i w = t i := by
  have aux (S : Finset (Divisors J)) :
      ∃ w, (∀ i ∈ S, π i w = t i) ∧ ∀ i ∉ S, π i w = 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by simp,fun i _ ↦ map_one _⟩
    | @insert i S hi ih =>
      obtain ⟨w,hw,hw'⟩ := ih
      obtain ⟨z,hz⟩ := hs i
      obtain ⟨u,hu,hu'⟩ := single π orders h i z
      refine ⟨u*w,?_,?_⟩
      · intro j hj
        rw [map_mul]
        rcases Finset.mem_insert.mp hj with rfl|he
        · rw [hu,hz,hw' _ hi,mul_one]
        · rw [hu' j (by rintro rfl; exact hi he),one_mul,hw _ he]
      · intro j hj
        rw [map_mul,hu' j (fun e ↦ hj (Finset.mem_insert.mpr (.inl e))),
          one_mul,hw' j (fun he ↦ hj (Finset.mem_insert.mpr (.inr he)))]
  letI := finite h
  letI := Fintype.ofFinite (Divisors J)
  obtain ⟨w,hw,_⟩ := aux Finset.univ
  exact ⟨w,fun i ↦ hw i (Finset.mem_univ _)⟩

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.DetectingAnElementOfTheLatticeModuloARadicalIdeal
section


/-! # Joint injectivity for a radical coefficient ideal -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual

theorem detect (hp : P * P = P) (h : Good J) (x y : Fibre P J)
    (hxy : ∀ i : Divisors J, pass i x = pass i y) : x = y := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  apply (comparison P J hp).injective
  rw [compare_mk,compare_mk]
  apply Subtype.ext
  funext j
  change Ideal.Quotient.mk J (x.val j) = Ideal.Quotient.mk J (y.val j)
  rw [Ideal.Quotient.eq,← h.radical.radical,Ideal.radical_eq_sInf,Ideal.mem_sInf]
  intro I hI
  let i : Divisors J := ⟨I,hI⟩
  have e := congrArg (comparison P i.val hp) (hxy i)
  rw [pass_mk,pass_mk,compare_mk,compare_mk] at e
  exact Ideal.Quotient.eq.mp (congrArg (fun z ↦ z.val j) e)

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.PreservationOfTheFormAfterFurtherReduction
section



/-! # Preservation of the reduced symplectic form at each prime divisor -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual
variable (i : Divisors J)

theorem symplectic (hp : P * P = P) {f : Fibre P J ≃ₗ[R] Fibre P J}
    (h : symplecticMod P J Q f) : symplecticMod P i.val Q (push i f) := by
  intro x y z t hz ht
  obtain ⟨z',hz'⟩ := Submodule.Quotient.mk_surjective _ (f (Submodule.Quotient.mk x))
  obtain ⟨t',ht'⟩ := Submodule.Quotient.mk_surjective _ (f (Submodule.Quotient.mk y))
  have ez : Submodule.Quotient.mk (p:=multiples P i.val) z' = Submodule.Quotient.mk z :=
    (congrArg (pass i) hz').trans ((push_pass i f _).symm.trans hz)
  have et : Submodule.Quotient.mk (p:=multiples P i.val) t' = Submodule.Quotient.mk t :=
    (congrArg (pass i) ht').trans ((push_pass i f _).symm.trans ht)
  have h₁ := congrArg (comparison P i.val hp) ez
  have h₂ := congrArg (comparison P i.val hp) et
  rw [compare_mk,compare_mk] at h₁ h₂
  rw [pairing,← h₁,← h₂,← pairing]
  exact Ideal.Quotient.eq.mpr (i.property.1 (Ideal.Quotient.eq.mp (h x y z' t' hz'.symm ht'.symm)))

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.PrimeOrderOfTheImageOfACircle
section




/-! # The residual characteristic annihilates each unipotent circle action -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual

open LatticeAction

theorem order_dvd (h : ∀ g, Commute (A g) P) (g : Δ)
    (hg : (LatticeAction.restrict h g - 1)^2 = 0) (p : ℕ) (hp : (p : R) ∈ I) :
    LatticeAction.action I h g ^ p = 1 := by
  rw [← map_pow]
  apply LinearEquiv.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    change Submodule.Quotient.mk (p:=multiples P I) (onImage h (g^p) y) =
      Submodule.Quotient.mk y
    have hu : (onImage h g - 1)^2 = 0 := hg
    rw [map_pow,powers (T:=onImage h g) hu,LinearMap.add_apply,End.one_apply,LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul R]
    change Submodule.Quotient.mk y + (p:R) •
      (Submodule.Quotient.mk (p:=multiples P I) ((onImage h g - 1) y)) = _
    rw [annihilates _ hp,add_zero]

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end


-- Positive.JointSurjectivityOnASymplecticLattice
section





/-! # Simultaneous symplectic surjectivity from the prime quotients -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 310000
variable {R Δ W : Type u} [CommRing R] [Group Δ] [Fintype W] [DecidableEq W]
    {Q : GL W ℤ} {P : Matrix W W R} {A : Δ →* Matrix W W R}

variable {I J : Ideal R}
namespace Residual

theorem joint_onto {α : Type u} {π : FreeGroup α →* Matrix W W R}
    (h : ∀ g, Commute (π g) P) (hp : P * P = P) (hJ : Good J)
    (hu : ∀ x : α, (LatticeAction.restrict h (FreeGroup.of x) - 1)^2 = 0)
    (hs : ∀ i : Divisors J, LatticeAction.onto i.val Q h) :
    LatticeAction.onto J Q h := by
  intro f hf
  let r := fun i : Divisors J ↦ LatticeAction.action i.val h
  have ho (i : Divisors J) (x : α) : r i (FreeGroup.of x) ^ prime i = 1 :=
    order_dvd h _ (hu x) _ ((cast_mem i _).mpr dvd_rfl)
  obtain ⟨w,hw⟩ := simultaneous r ho hJ (fun i ↦ push i f)
    (fun i ↦ hs i _ (symplectic i hp hf))
  refine ⟨w,LinearEquiv.ext fun x ↦ detect hp hJ _ _ ?_⟩
  intro i
  rw [← push_pass i f,← hw i]
  induction x using Submodule.Quotient.induction_on with
  | _ y => rfl

end Residual
end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder.ReductionMap

end
end
