import CoreBatch00336
import CoreBatch10378
import CoreBatch10317
import CoreBatch10348
import Mathlib.NumberTheory.NumberField.FinitePlaces
import CoreBatch10358
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import CoreBatch10324


-- Positive.TheSpecialFibreOfAnIndividualMatrixComponent
section



/-! # Special fibres of individual reduced components of the matrix scheme -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 270000
variable {A R S B : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing B]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {q : ℕ} {a : A}
    {c : A →+* B} {X Y : Matrix ι ι B}

namespace PairScheme

def Fibres (R : Type u) [CommRing R] (x : R) : Prop :=
  ∀ P ∈ minimalPrimes R, (P ⊔ Ideal.span {x}).radical.IsPrime

theorem contraction {J : Ideal R} {x : R}
    (h : Fibres (R ⧸ J) (Ideal.Quotient.mk J x)) : ComponentFibres J x := by
  intro P hp
  have ht : ((P ⊔ Ideal.span {x}).map (Ideal.Quotient.mk J)).radical.IsPrime := by
    rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton]
    exact h _ (whole_min hp)
  have hl : J ≤ P ⊔ Ideal.span {x} := hp.1.2.trans le_sup_left
  have hc := Ideal.comap_isPrime (Ideal.Quotient.mk J) _ (H:=ht)
  rwa [Ideal.comap_radical,contract hl] at hc

/-- The special fibre of each reduced component of a scheme representing
the pairs is nonempty and irreducible (Thorne, Lemma 3.15(i)). -/
def Theorem (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {A ι : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [CharP (ResidueField A) p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {a : A} {q : ℕ}, PadicIntegers p A → Irreducible a → IsPrimePow q →
    q ≡ 1 [MOD p] → ∀ {B : Type u} [CommRing B] (c : A →+* B) (X Y : Matrix ι ι B),
      Universal q c X Y → Fibres B (c a)

theorem Theorem.affine {p : ℕ} [Fact p.Prime] (h : Theorem.{u} p) :
    FixedResidue.Affine.{u} p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ a q hA ha hq he
  let j := localize (determinant ι A)
  let I := (alg ι A q).map j
  let s := baseMap (alg ι A q) (determinant ι A)
  have hf := h (ι:=ι) (B:=openRing (alg ι A q) (determinant ι A)) hA ha hq he
    (s.comp MvPolynomial.C) (s.mapMatrix (variableMatrix ι A false))
    (s.mapMatrix (variableMatrix ι A true)) (universal q ι A)
  exact contraction (J:=I) (x:=j (scalar (Cells ι) a)) hf

end PairScheme
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TheUniqueRepresentingAlgebraOfTheFramedLiftingProblem
section


/-! # Uniqueness of the universal framed lifting ring over the coefficient ring -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
variable {A R B : Type u} [CommRing A] [IsLocalRing A] [Finite (ResidueField A)]
    [CommRing R] [CommRing B]
namespace Yoneda

variable {X Y : Source A} {G ι : Type u} [Group G] [TopologicalSpace G]
    [Fintype ι] [DecidableEq ι] {I : G → Prop} {ψ : ι → G →* Aˣ}

theorem representing_iso (hX : Natural X.l I ψ) (hY : Natural Y.l I ψ) :
    ∃ f : Y.R ≃+* X.R, ∀ a, f (Y.l a) = X.l a := by
  obtain ⟨e,he⟩ := hX
  obtain ⟨d,hd⟩ := hY
  let T : Transform X Y :=
    { obj := fun Z v ↦ (d Z).symm (e Z v)
      natural := by
        intro Z Z' w hw hl v
        apply (d Z').injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        rw [he Z Z' w hw hl,hd Z Z' w hw hl,Equiv.apply_symm_apply] }
  let S : Transform Y X :=
    { obj := fun Z v ↦ (e Z).symm (d Z v)
      natural := by
        intro Z Z' w hw hl v
        apply (e Z').injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        rw [hd Z Z' w hw hl,he Z Z' w hw hl,Equiv.apply_symm_apply] }
  have h (Z) (v : Maps X.l Z) : S.obj Z (T.obj Z v) = v := by
    simp [S,T]
  have k (Z) (v : Maps Y.l Z) : T.obj Z (S.obj Z v) = v := by
    simp [S,T]
  exact ⟨T.iso S h k,fun a ↦ DFunLike.congr_fun T.over_base a⟩

end Yoneda
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TransportOfComponentsAndTheirDimensionsAlongTheRepresentingIsomorphism
section


/-! # Transport of the components of the representing ring -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
variable {A R B : Type u} [CommRing A] [IsLocalRing A] [Finite (ResidueField A)]
    [CommRing R] [CommRing B]
namespace Yoneda

variable (f : R ≃+* B) {I : Ideal R} {P Q : Ideal B} {d : ℕ} {x : R}

theorem contract (h : P ∈ (Ideal.map f I).minimalPrimes) :
    P.comap f ∈ I.minimalPrimes := by
  refine ⟨⟨h.1.1.comap f,Ideal.map_le_iff_le_comap.mp h.1.2⟩,?_⟩
  intro J hj hj'
  haveI := hj.1
  have hl : P ≤ J.map f := h.2 ⟨Ideal.map_isPrime_of_equiv f,Ideal.map_mono hj.2⟩
    (Ideal.map_le_iff_le_comap.mpr hj')
  exact (Ideal.comap_mono hl).trans (Ideal.comap_map_of_bijective f f.bijective).le

theorem minimum (h : P ∈ minimalPrimes B) : P.comap f ∈ minimalPrimes R :=
  contract f (I:=⊥) (by rw [Ideal.map_bot]; exact h)

theorem whole (h : Whole R x d) : Whole B (f x) d := by
  intro P hP
  obtain ⟨hd,hx⟩ := h _ (minimum f hP)
  have hf : P = Ideal.map f.toRingHom (P.comap f) :=
    (Ideal.map_comap_of_surjective f f.surjective P).symm
  exact ⟨(ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ f hf)).symm.trans hd,hx⟩

end Yoneda
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TransportOfIrreducibilityAndTheUniqueWholeComponent
section


/-! # Uniqueness of the component above a special generic point under isomorphism -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
variable {A R B : Type u} [CommRing A] [IsLocalRing A] [Finite (ResidueField A)]
    [CommRing R] [CommRing B]
namespace Yoneda

variable (f : R ≃+* B) {I : Ideal R} {P Q : Ideal B} {d : ℕ} {x : R}

theorem mapped {T : Ideal R} (h : T ∈ minimalPrimes R) :
    T.map f ∈ minimalPrimes B := by
  rw [← Ideal.comap_symm]
  exact minimum f.symm h

include f in
theorem irreducible (h : IrreducibleSpectrum R) : IrreducibleSpectrum B := by
  obtain ⟨T,hT,ht⟩ := h
  refine ⟨T.map f,mapped f hT,fun P hp ↦ ?_⟩
  rw [← ht _ (minimum f hp),Ideal.map_comap_of_surjective f f.surjective]

theorem unique_lift (h : UniqueLift R x) : UniqueLift B (f x) := by
  intro Q hQ
  have hq : Q.comap f ∈ (Ideal.span {x}).minimalPrimes := by
    apply contract f
    rw [Ideal.map_span,Set.image_singleton]
    exact hQ
  obtain ⟨T,⟨ht,hT⟩,he⟩ := h _ hq
  refine ⟨T.map f,⟨mapped f ht,Ideal.map_le_iff_le_comap.mpr hT⟩,?_⟩
  rintro P ⟨hp,hPQ⟩
  rw [← he _ ⟨minimum f hp,Ideal.comap_mono hPQ⟩,
    Ideal.map_comap_of_surjective f f.surjective]

end Yoneda
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.OneFramedLiftingRingForEachOfTheTwoTypes
section


/-! # The local theorem on a single representing ring per inertial type -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
variable {A R B : Type u} [CommRing A] [IsLocalRing A] [Finite (ResidueField A)]
    [CommRing R] [CommRing B]
namespace Yoneda

/-- Thorne, Proposition 3.16. Only the representing ring in the theorem
is supplied with its component properties. -/
def OneRing (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {A ι : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [CharP (ResidueField A) p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {a : A} {q : ℕ},
    PadicIntegers p A → PadicIntegers ℓ V.D → ℓ ≠ p →
    Irreducible a → IsPrimePow q → q ≡ 1 [MOD p] → Nat.card (ResidueField V.D) = q →
    ∀ (ψ : ι → LocalGroup V.D →* Aˣ),
    (∀ i, IsLocallyConstant (ψ i) ∧ (∀ x, residue A (ψ i x) = 1) ∧ (Set.range (ψ i)).Finite) →
    ((∀ i x, ResiduePower V.D x 1 → ψ i x = 1) ∨
      Distinct (fun x ↦ ResiduePower V.D x 1) ψ) →
      ∃ X : Source A, Natural X.l (fun x ↦ ResiduePower V.D x 1) ψ ∧
        Whole X.R (X.l a) (Fintype.card ι ^ 2) ∧
        ((∀ i x, ResiduePower V.D x 1 → ψ i x = 1) → UniqueLift X.R (X.l a)) ∧
        (Distinct (fun x ↦ ResiduePower V.D x 1) ψ → IrreducibleSpectrum X.R)

end Yoneda
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.ThornesTheoremTransferredToEveryNaturalPresentation
section


/-! # Transfer of the two component assertions to any natural presentation -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
variable {A R B : Type u} [CommRing A] [IsLocalRing A] [Finite (ResidueField A)]
    [CommRing R] [CommRing B]
namespace Yoneda

theorem OneRing.all {p : ℕ} [Fact p.Prime] (h : OneRing.{u} p) : LocalLaw.{u} p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ ℓ _ V _ a q hA hV hn ha hq hqp hc ψ hψ
    B _ _ _ _ c _ hs hB
  let X : Source A := { R := B, l := c, same := hs }
  constructor
  · intro h₁
    obtain ⟨Y,hY,hw,hu,_⟩ := h hA hV hn ha hq hqp hc ψ hψ (.inl h₁)
    obtain ⟨f,hf⟩ := representing_iso (X:=X) (Y:=Y) hB hY
    change Whole X.R (X.l a) _ ∧ UniqueLift X.R (X.l a)
    rw [← hf a]
    exact ⟨whole f hw,unique_lift f (hu h₁)⟩
  intro h₂
  obtain ⟨Y,hY,hw,_,hi⟩ := h hA hV hn ha hq hqp hc ψ hψ (.inr h₂)
  obtain ⟨f,hf⟩ := representing_iso (X:=X) (Y:=Y) hB hY
  change Whole X.R (X.l a) _ ∧ IrreducibleSpectrum X.R
  rw [← hf a]
  exact ⟨whole f hw,irreducible f (hi h₂)⟩

end Yoneda
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.UnitBallsUnderTopologicalFieldIsomorphisms
section




/-! # The maximal ideal is characterized by topological nilpotence -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable {E F : Type u} [NormedField E] [NormedField F]

theorem contracts (g : E →+* F) (hc : Continuous g) {x : E} (hx : ‖x‖ < 1) :
    ‖g x‖ < 1 := by
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hx ⊢
  simpa only [Function.comp_def,map_pow,map_zero] using (hc.tendsto 0).comp hx

theorem openBall (e : E ≃+* F) (h : Continuous e) (h' : Continuous e.symm) (x : E) :
    ‖e x‖ < 1 ↔ ‖x‖ < 1 := by
  refine ⟨fun hx ↦ ?_,contracts e.toRingHom h⟩
  simpa using contracts e.symm.toRingHom h' (x:=e x) hx

theorem closedBall (e : E ≃+* F) (h : Continuous e) (h' : Continuous e.symm) (x : E)
    (hx : ‖x‖ ≤ 1) : ‖e x‖ ≤ 1 := by
  by_contra! hb
  have hc : ‖e x⁻¹‖ < 1 := by rw [map_inv₀,norm_inv]; exact inv_lt_one_of_one_lt₀ hb
  have hd := (openBall e h h' _).mp hc
  have hn : x ≠ 0 := by
    intro he
    rw [he,map_zero,norm_zero] at hb
    exact not_lt.mpr zero_le_one hb
  rw [norm_inv,inv_lt_one₀ (norm_pos_iff.mpr hn)] at hd
  exact not_lt.mpr hx hd

end CompletedPoints
end BUFM.PositiveBG.Specialization

end
end


-- Positive.ThePrimeInducedByACompletedEmbedding
section


/-! # The prime induced by an isomorphism of the local extensions -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (w : Place L)

theorem at_w : Induces (algebraMap L (completion (spectrum w))) w := by
  refine ⟨fun x ↦ ?_,fun x ↦ ?_⟩
  · exact FinitePlace.norm_le_one (spectrum w) x
  exact FinitePlace.norm_lt_one_iff_mem (spectrum w) x

theorem prime {E : Type u} [NormedField E] (e : completion (spectrum w) ≃+* E)
    (h : Continuous e) (h' : Continuous e.symm) :
    Induces (e.toRingHom.comp (algebraMap L (completion (spectrum w)))) w := by
  refine ⟨fun x ↦ closedBall e h h' _ ((at_w w).bounded x),fun x ↦ ?_⟩
  exact (openBall e h h' _).trans ((at_w w).reduction x)

end CompletedPoints
end BUFM.PositiveBG.Specialization

end
end


-- Positive.EisensteinAfterPassingToThePadicIntegers
section



/-! # Eisenstein for the shifted prime power cyclotomic polynomial over the prime-adic integers -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Demushkin.Primary
open Ordinary Primes Module
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
open Polynomial IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

theorem multiple_iff (p : ℕ) [Fact p.Prime] (x : ℤ) (k : ℕ) :
    algebraMap ℤ ℤ_[p] x ∈ (maximalIdeal ℤ_[p]) ^ k ↔
      x ∈ (Submodule.span ℤ {(p:ℤ)} : Ideal ℤ) ^ k := by
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,← PadicInt.ker_toZModPow,
    RingHom.mem_ker,algebraMap_int_eq,eq_intCast,map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow,Ideal.submodule_span_eq,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem shifted_monic (m : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    ((cyclotomic m R).comp (X + 1)).Monic := by
  rw [show (X + 1 : R[X]) = X + C 1 by simp]
  exact (cyclotomic.monic m R).comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; exact one_ne_zero)

theorem shifted_eisenstein (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((cyclotomic (p^(n+1)) ℤ_[p]).comp (X + 1)).IsEisensteinAt (maximalIdeal ℤ_[p]) := by
  let f := (cyclotomic (p^(n+1)) ℤ).comp (X + 1)
  have he := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n
  have hm : f.Monic := shifted_monic _ _
  have e : f.map (algebraMap ℤ ℤ_[p]) = (cyclotomic (p^(n+1)) ℤ_[p]).comp (X + 1) := by
    simp only [f,map_comp,map_cyclotomic,Polynomial.map_add,map_X,Polynomial.map_one]
  rw [← e]
  apply (hm.map _).isEisensteinAt_of_mem_of_not_mem (Ideal.IsMaximal.ne_top (inferInstance))
  · intro i hi
    rw [hm.natDegree_map] at hi
    rw [coeff_map]
    simpa only [pow_one] using (multiple_iff p (f.coeff i) 1).mpr
      (by rw [pow_one]; exact he.mem hi)
  rw [coeff_map, multiple_iff]
  exact he.not_mem
end BUFM.PositiveBG.AtCoefficient.Demushkin.Primary

end
end


-- Positive.CyclotomicDegreesBoundTheLocalRootsOfUnity
section


/-! # Cyclotomic degrees in finite extensions of the prime-adic field -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Demushkin.Primary
open Ordinary Primes Module
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
open Polynomial IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

theorem shifted_degree (m : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    ((cyclotomic m R).comp (X + 1)).natDegree = m.totient := by
  rw [natDegree_comp,natDegree_cyclotomic,show (X + 1 : R[X]) = X + C 1 by simp,
    natDegree_X_add_C,mul_one]

theorem shifted_irreducible (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible ((cyclotomic (p^(n+1)) ℚ_[p]).comp (X + 1)) := by
  have hp := (shifted_monic (p^(n+1)) ℤ_[p]).isPrimitive
  have hpos : 0 < ((cyclotomic (p^(n+1)) ℤ_[p]).comp (X + 1)).natDegree := by
    rw [shifted_degree,Nat.totient_pos]
    exact pow_pos (Fact.out : p.Prime).pos _
  have hi := (shifted_eisenstein p n).irreducible inferInstance hp hpos
  letI := Classical.arbitrary (NormalizedGCDMonoid ℤ_[p])
  have h := (hp.irreducible_iff_irreducible_map_fraction_map (K:=ℚ_[p])).mp hi
  rwa [map_comp,map_cyclotomic,Polynomial.map_add,map_X,Polynomial.map_one] at h

omit [FiniteDimensional ℚ_[p] F] in
theorem shifted_minpoly {z : F} (hz : IsPrimitiveRoot z (p^(n+1))) :
    (minpoly ℚ_[p] (z - 1)).natDegree = (p^(n+1)).totient := by
  have e : aeval (z - 1) ((cyclotomic (p^(n+1)) ℚ_[p]).comp (X + 1)) = 0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_comp,map_cyclotomic,Polynomial.map_add,
      map_X,Polynomial.map_one,eval_comp,eval_add,eval_X,eval_one,sub_add_cancel]
    exact hz.isRoot_cyclotomic (pow_pos (Fact.out : p.Prime).pos _)
  rw [← minpoly.eq_of_irreducible_of_monic (shifted_irreducible p n) e (shifted_monic _ _),
    shifted_degree]

theorem exponent_bound {z : F} (hz : IsPrimitiveRoot z (p^n)) : n ≤ finrank ℚ_[p] F := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hp := (Fact.out : p.Prime)
    have h := minpoly.natDegree_le (K:=ℚ_[p]) (z-1)
    rw [shifted_minpoly hz,Nat.totient_prime_pow hp (Nat.succ_pos _),Nat.add_one_sub_one] at h
    exact le_trans (Nat.lt_pow_self hp.one_lt) (le_trans
      (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)) h)
end BUFM.PositiveBG.AtCoefficient.Demushkin.Primary

end
end


-- Positive.TheOrderOfTheLocalPrimaryRoots
section


/-! # The order of the primary roots and the parity of the local degree in Labute's theorem -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Demushkin.Primary
open Ordinary Primes Module
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
open Polynomial IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

abbrev rootCount (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] :=
  Nat.card (CommGroup.primaryComponent Fˣ p)

theorem local_primary (h : ∃ z : F, IsPrimitiveRoot z (p^2)) :
    ∃ m : ℕ, 2 ≤ m ∧ rootCount p F = p^m ∧ (∃ z : F, IsPrimitiveRoot z (p^m)) ∧
      ∀ n, (∃ z : F, IsPrimitiveRoot z (p^n)) → n ≤ m := by
  let P (n : ℕ) := ∃ z : F, IsPrimitiveRoot z (p^n)
  let d := finrank ℚ_[p] F
  let m := Nat.findGreatest P d
  have hd {n : ℕ} (hn : P n) : n ≤ d := exponent_bound hn.choose_spec
  have h₂ : P 2 := h
  have hl : 2 ≤ m := Nat.le_findGreatest (hd h₂) h₂
  obtain ⟨z,hz⟩ : P m := Nat.findGreatest_spec (hd h₂) h₂
  have eq : CommGroup.primaryComponent Fˣ p = rootsOfUnity (p^m) F := by
    ext a
    change (∃ n : ℕ, orderOf a = p^n) ↔ _
    rw [mem_rootsOfUnity,← orderOf_dvd_iff_pow_eq_one]
    constructor
    · rintro ⟨n,hn⟩
      have hroot : P n := ⟨a,IsPrimitiveRoot.coe_units_iff.mpr (by
        rw [← hn]; exact IsPrimitiveRoot.orderOf _)⟩
      rw [hn]
      exact pow_dvd_pow p (Nat.le_findGreatest (hd hroot) hroot)
    intro ha
    obtain ⟨n,_,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp ha
    exact ⟨n,e⟩
  refine ⟨m,hl,?_,⟨z,hz⟩,fun _ hroot ↦ Nat.le_findGreatest (hd hroot) hroot⟩
  haveI : NeZero (p^m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [rootCount,eq,Nat.card_eq_fintype_card,hz.card_rootsOfUnity]

theorem rootCount_gt_two (h : ∃ z : F, IsPrimitiveRoot z (p^2)) :
    2 < rootCount p F := by
  obtain ⟨m,hm,e,_⟩ := local_primary h
  have hp := (Fact.out : p.Prime)
  rw [e]
  exact lt_of_lt_of_le (by decide : 2 < 2^2) ((Nat.pow_le_pow_left hp.two_le 2).trans
    (Nat.pow_le_pow_right hp.pos hm))

theorem local_even (h : ∃ z : F, IsPrimitiveRoot z (p^2)) : Even (finrank ℚ_[p] F) := by
  obtain ⟨z,hz⟩ := h
  have hp := (Fact.out : p.Prime)
  have he := Nat.totient_even (lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_left hp.two_le 2))
  have hd : (p^2).totient ∣ finrank ℚ_[p] F := by
    rw [← shifted_minpoly (n:=1) hz,← IntermediateField.adjoin.finrank
      (IsIntegral.of_finite ℚ_[p] (z-1))]
    exact ⟨_,(finrank_mul_finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {z-1}) F).symm⟩
  exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hd)
end BUFM.PositiveBG.AtCoefficient.Demushkin.Primary

end
end


-- Positive.ExtendingTheQuotientProjectionAndBaseChanging
section


/-! # Extending the quotient map and computing both images after base change -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
open TensorProduct
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W]
    {M N : Submodule k W}

theorem projection (C : Type v) [Field C] [Algebra k C] (h : M ≤ N) :
    ∃ ρ : W →ₗ[k] slice M N,
      (∀ x : N, ρ x.val = proj M N x) ∧
        (M.baseChange C).map (ρ.baseChange C) = ⊥ ∧
          (N.baseChange C).map (ρ.baseChange C) = ⊤ := by
  obtain ⟨ρ,hρ⟩ := (proj M N).exists_extend
  have ht (x : N) : ρ x.val = proj M N x := LinearMap.congr_fun hρ x
  refine ⟨ρ,ht,eq_bot_iff.mpr ?_,eq_top_iff.mpr ?_⟩
  · rw [Submodule.baseChange,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hz : ρ x = 0 := (ht ⟨x,h hx⟩).trans
      ((Submodule.Quotient.mk_eq_zero (M.comap N.subtype)).mpr hx)
    rw [TensorProduct.mk_apply,LinearMap.baseChange_tmul,hz,TensorProduct.tmul_zero]
    exact zero_mem _
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | tmul a b =>
    obtain ⟨x,rfl⟩ := (M.comap N.subtype).mkQ_surjective b
    exact ⟨a ⊗ₜ[k] x.val,Submodule.tmul_mem_baseChange_of_mem a x.prop,by
      rw [LinearMap.baseChange_tmul,ht]
      rfl⟩
end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.TheLinearActionInducedOnTheRationalQuotient
section


/-! # The induced rational endomorphism and semilinearity after base change -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
open TensorProduct
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W]
    {M N : Submodule k W}

theorem induced (r : W →ₗ[k] W) (hM : ∀ x ∈ M, r x ∈ M)
    (hN : ∀ x ∈ N, r x ∈ N) :
    ∃ t : slice M N →ₗ[k] slice M N,
      ∀ x y : N, y.val = r x.val → t (proj M N x) = proj M N y := by
  let U := M.comap N.subtype
  refine ⟨U.mapQ U (r.restrict hN) (fun x hx ↦ hM x.val hx),?_⟩
  intro x y he
  have hey : y = r.restrict hN x := Subtype.ext he
  subst y
  rfl

theorem semilinear (σ : C →ₐ[k] C) (r : W →ₗ[k] W) (a : C) (x : C ⊗[k] W) :
    TensorProduct.map σ.toLinearMap r (a • x) =
      σ a • TensorProduct.map σ.toLinearMap r x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul b y =>
    rw [smul_tmul',map_tmul,map_tmul,smul_tmul']
    simp [smul_eq_mul]
end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.EquivarianceOnlyOnTheOriginalUpperSubobject
section


/-! # The extended projection is equivariant on the upper subobject -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
open TensorProduct
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W]
    {M N : Submodule k W}

theorem equivariant (σ : C →ₐ[k] C) (r : W →ₗ[k] W) (hN : ∀ x ∈ N, r x ∈ N)
    {ρ : W →ₗ[k] slice M N} (hρ : ∀ x : N, ρ x.val = proj M N x)
    {t : slice M N →ₗ[k] slice M N}
    (ht : ∀ x y : N, y.val = r x.val → t (proj M N x) = proj M N y)
    (z : C ⊗[k] W) (hz : z ∈ N.baseChange C) :
    TensorProduct.map σ.toLinearMap t (ρ.baseChange C z) =
      ρ.baseChange C (TensorProduct.map σ.toLinearMap r z) := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul a x _ hx => rw [map_smul,semilinear,hx,semilinear,map_smul]
  | mem z h =>
    obtain ⟨x,hx,rfl⟩ := h
    let u : N := ⟨x,hx⟩
    let v : N := ⟨r x,hN x hx⟩
    rw [mk_apply,LinearMap.baseChange_tmul,map_tmul,map_tmul,LinearMap.baseChange_tmul]
    exact congrArg (fun y ↦ σ 1 ⊗ₜ[k] y)
      (((congrArg t (hρ u)).trans (ht u v rfl)).trans (hρ v).symm)
end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.TheDualRationalCoordinatesOfAWeightedPeriodBasis
section


/-! # The dual rational coordinates of a weighted basis of periods -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
open TensorProduct
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W]
    {M N : Submodule k W}

variable {J : Type w} [Fintype J]

def dual (b : Basis J C (C ⊗[k] W)) : Basis J C (W →ₗ[k] C) :=
  b.dualBasis.map (LinearMap.liftBaseChangeEquiv C).symm

theorem coordinate (b : Basis J C (C ⊗[k] W))
    (σ : C →ₐ[k] C) (r : W →ₗ[k] W) (χ : J → C)
    (hb : ∀ i, TensorProduct.map σ.toLinearMap r (b i) = χ i • b i)
    (i : J) (x : C ⊗[k] W) :
    b.dualBasis i (TensorProduct.map σ.toLinearMap r x) =
      χ i * σ (b.dualBasis i x) := by
  have hx : x ∈ Submodule.span C (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,mul_add]
  | smul a y _ hy =>
    rw [semilinear,map_smul,hy,map_smul,smul_eq_mul,smul_eq_mul,map_mul,mul_left_comm]
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    rw [hb,map_smul,Basis.dualBasis_apply_self]
    split
    · subst j
      simp
    simp

theorem dual_action (b : Basis J C (C ⊗[k] W))
    (σ : C →ₐ[k] C) (r : W →ₗ[k] W) (χ : J → C)
    (hb : ∀ i, TensorProduct.map σ.toLinearMap r (b i) = χ i • b i)
    (i : J) (x : W) :
    dual b i (r x) = χ i * σ (dual b i x) := by
  have he := coordinate b σ r χ hb i (1 ⊗ₜ[k] x)
  rw [map_tmul,AlgHom.toLinearMap_apply,map_one] at he
  simpa only [dual,Basis.map_apply,LinearMap.liftBaseChangeEquiv_symm_apply] using he
end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.PassingTheAmbientWeightEquationToBothEndsOfAQuotient
section


/-! # The ambient weight equation on both sides of a quotient -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
open TensorProduct
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W]
    {M N : Submodule k W}

theorem dual_projected {J : Type w} [Fintype J]
    (b : Basis J C (C ⊗[k] slice M N)) {ρ : W →ₗ[k] slice M N}
    (hρ : ∀ x : N, ρ x.val = proj M N x)
    (σ : C →ₐ[k] C) (r : W →ₗ[k] W) (hM : ∀ x ∈ M, r x ∈ M)
    (hN : ∀ x ∈ N, r x ∈ N) (χ : J → C)
    (h : ∀ i, ∃ z ∈ N.baseChange C, b i = ρ.baseChange C z ∧
      TensorProduct.map σ.toLinearMap r z = χ i • z)
    (i : J) (x y : N) (he : y.val = r x.val) :
    dual b i (proj M N y) = χ i * σ (dual b i (proj M N x)) := by
  obtain ⟨t,ht⟩ := induced r hM hN
  rw [← ht x y he]
  apply dual_action b σ t χ
  intro j
  obtain ⟨z,hz,hb,hw⟩ := h j
  rw [hb,equivariant σ r hN hρ ht z hz,hw,map_smul]
end BUFM.Periods.Weil.RationalDescent.Stages

end
end
