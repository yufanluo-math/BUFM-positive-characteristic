import CoreBatch10369
import CoreBatch10364
import CoreBatch10363
import CoreBatch10344
import CoreBatch10365


-- Positive.ScalarCharactersAtFermat
section



/-! # The product-one character and all Fermat characters kill projective scalars -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder.Projective
variable {K : Type u} [Field K] 
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
omit [NeZero m] in
theorem weight_scalar (t : rootsOfUnity m K) (n : ℕ) : Mirror.weight n (scalar t) = 1 := by
  simp only [Mirror.weight,MonoidHom.coe_mk,OneHom.coe_mk]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  split
  · exact (congrArg (· ^ (i.val+1)) (div_self' t)).trans (one_pow _)
  rfl

omit [NeZero m] in
theorem unit_power {n : ℕ} (t : rootsOfUnity m K) (h : (n : ZMod m) = 0) : t^n = 1 := by
  have hm : n % m = 0 := by rw [← ZMod.val_natCast,h,ZMod.val_zero]
  obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  have he : t^m = 1 := Subtype.ext ((mem_rootsOfUnity m t.val).mp t.property)
  rw [pow_mul,he,one_pow]

theorem scalar_character (t : rootsOfUnity m K)
    (u : Dwork.Fermat.Characters (Fin m) m) : RealLabels.tuple u.val (scalar t) = 1 := by
  change (∏ i, t ^ (u.val i).val) = 1
  rw [Finset.prod_pow_eq_pow_sum]
  apply unit_power
  simpa only [Nat.cast_sum,ZMod.natCast_zmod_val] using u.prop.2

theorem power_invariant {z : K} (hz : IsPrimitiveRoot z m)
    (t : rootsOfUnity m K) (d : diagonals m K) (n : ℕ) :
    Mirror.power n hz (d * scalar t) = Mirror.power n hz d := by
  simp only [Mirror.power,map_inv,map_mul,weight_scalar,mul_one]
end RealOrder.Projective
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.ProjectiveActionAtFermat
section



/-! # Triviality of the scalar action on the integral Fermat cohomology -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder.Projective
variable {K : Type u} [Field K] 
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable [CharZero K] {C : Betti m K} (X : RealLabels.FermatBasis C)
    (t : rootsOfUnity m (AlgebraicClosure K))

omit [CharZero K] in
theorem trivial_character (u : RealLabels.Lines.{u} m) :
    Dwork.Fermat.tupleChar (Dwork.DualPair.Integral.Diagonal.eigenvalue
      (RingHom.id (AlgebraicClosure K))) u.down.val (scalar t).val = 1 := by
  rw [← RealLabels.evaluation]
  change (RealLabels.tuple u.down.val (scalar t)).val.val = 1
  rw [scalar_character]
  rfl

include X in
theorem trivial_action : C.a (scalar t) = 1 := by
  let E := AlgebraicClosure K
  let a := (scalar t).val
  have hh : bettiAt E X.a a * X.U = X.U := by
    rw [X.eigen]
    simp only [a,trivial_character,diagonal_one,Matrix.mul_one]
  have he : bettiAt E X.a a = 1 := by
    rw [← Matrix.mul_one (bettiAt E X.a a),← X.ul,← Matrix.mul_assoc,hh,X.ul]
  rw [← X.restrict]
  have h : Function.Injective (fun M : Matrix C.W C.W ℤ ↦ (Int.castRingHom E).mapMatrix M) :=
    Matrix.map_injective (show Function.Injective (Int.castRingHom E) from Int.cast_injective)
  apply h
  dsimp only
  rw [map_one]
  exact he

include X in
theorem invariant_twist (b : Bool) (d : diagonals m (AlgebraicClosure K)) :
    C.integral_twist (b,d * scalar t) = C.integral_twist (b,d) := by
  simp only [Betti.integral_twist,map_mul,trivial_action X,Matrix.mul_one]
end RealOrder.Projective
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.AveragingOverProjectiveDiagonals
section


/-! # The change of denominator under projective normalization -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder.Projective
variable {K : Type u} [Field K] 
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {ω : K} (hω : IsPrimitiveRoot ω m)

include hω in
theorem projective_card :
    Fintype.card (diagonals m K) = Fintype.card (H₀ m K) * m := by
  rw [Fintype.card_congr (split (m:=m) (K:=K)), Fintype.card_prod,hω.card_rootsOfUnity]

include hω in
theorem fibre_sum {X : Type*} [AddCommMonoid X] (f : diagonals m K → X)
    (h : ∀ d t, f (d * scalar t) = f d) :
    (∑ d, f d) = ∑ d : H₀ m K, m • f d.val := by
  rw [← (split (K:=K) (m:=m)).symm.sum_comp f,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  change ∑ t : rootsOfUnity m K, f (d.val * scalar t) = _
  simp only [h,Finset.sum_const,Finset.card_univ,hω.card_rootsOfUnity]

include hω in
theorem scalar_average [CharZero K] (x : K) :
    (m : K) * (x / (2 * (Fintype.card (diagonals m K) : K))) =
      x / (2 * (Fintype.card (H₀ m K) : K)) := by
  rw [projective_card hω,Nat.cast_mul,← mul_assoc]
  have hm : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [div_eq_mul_inv,_root_.mul_inv,div_eq_mul_inv]
  rw [← mul_assoc x,mul_comm (m:K),mul_assoc,inv_mul_cancel₀ hm,mul_one]
end RealOrder.Projective
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.OneSummandPerScalarOrbit
section


/-! # The integral coefficient for each projective class -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder.Projective
variable {K : Type u} [Field K] 
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m) [CharZero K]
    {C : Betti m K} (X : RealLabels.FermatBasis C) (n : ℕ)

/-- The literal denominator 2 times the order of the product-one
diagonal group modulo simultaneous scalar multiplication. -/
def coefficient (d : H₀ m (AlgebraicClosure K)) : coeff m ω :=
  ⟨symmetric (Betti.chosen hω) (Mirror.power n hω d.val) /
    (2 * Fintype.card (H₀ m (AlgebraicClosure K))),by
    rw [← scalar_average hω]
    exact (coeff m ω).mul_mem (natCast_mem _ m) (weight hω n (true,d.val)).property⟩

def summand (C : Betti m K) (b : Bool) (d : diagonals m (AlgebraicClosure K)) :=
  weight hω n (b,d) • (Int.castRingHom (coeff m ω)).mapMatrix (C.integral_twist (b,d))

include X in
theorem same (b : Bool) (d : diagonals m (AlgebraicClosure K))
    (t : rootsOfUnity m (AlgebraicClosure K)) :
    summand hω n C b (d * scalar t) = summand hω n C b d := by
  have e : weight hω n (b,d * scalar t) = weight hω n (b,d) := by
    apply Subtype.ext
    simp only [weight,realWeight,power_invariant]
  rw [summand,summand,e,invariant_twist X]

theorem times (b : Bool) (d : H₀ m (AlgebraicClosure K)) :
    (m : coeff m ω) * weight hω n (b,d.val) = coefficient hω n d := by
  apply Subtype.ext
  simpa only [Subring.coe_mul,Subring.coe_natCast,weight,realWeight,coefficient] using
    scalar_average hω (symmetric (Betti.chosen hω) (Mirror.power n hω d.val))
end RealOrder.Projective
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.ProjectiveRealCorrespondence
section


/-! # The projective correspondence in the normalization of BLGHT -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder.Projective
variable {K : Type u} [Field K] 
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m) [CharZero K]
    {C : Betti m K} (X : RealLabels.FermatBasis C) (n : ℕ)


def term (C : Betti m K) (b : Bool) (d : H₀ m (AlgebraicClosure K)) :=
  coefficient hω n d • (Int.castRingHom (coeff m ω)).mapMatrix (C.integral_twist (b,d.val))

include X in
theorem normalized (b : Bool) :
    (∑ g, summand hω n C b g) = ∑ d, term hω n C b d := by
  rw [fibre_sum hω _ (same hω X n b)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [summand,term,← Nat.cast_smul_eq_nsmul (coeff m ω),smul_smul,times]

def correspondence (C : Betti m K) :=
  ((Int.castRingHom (coeff m ω)).mapMatrix C.J + 1) *
    ∑ d : H₀ m (AlgebraicClosure K),
      coefficient hω n d • (Int.castRingHom (coeff m ω)).mapMatrix (C.a d.val)

include X in
theorem formula : projector hω C n = correspondence hω n C := by
  rw [projector,Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ g, summand hω n C true g) + (∑ g, summand hω n C false g) = _
  rw [normalized hω X,normalized hω X,correspondence,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [term,Betti.integral_twist,if_true,Bool.false_eq_true,if_false,map_mul,
    add_mul,Matrix.one_mul,mul_smul_comm,smul_add,add_comm]
end RealOrder.Projective
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.RealProjectiveCharacter
section



/-! # The character and its inverse in the real correspondence -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder.Projective
variable {K : Type u} [Field K] 
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m) [CharZero K]
    {C : Betti m K} (X : RealLabels.FermatBasis C) (n : ℕ)


/-- Character on the product-one diagonal group, written in the
coordinate order of BLGHT, Section 4. -/
def chi (n : ℕ) (d : H₀ m (AlgebraicClosure K)) :=
  (Mirror.weight n d.val).val

def factor (n : ℕ) (d : H₀ m (AlgebraicClosure K)) :=
  ((chi n d).val + ((chi n d)⁻¹).val) /
    (2 * Fintype.card (H₀ m (AlgebraicClosure K)) : AlgebraicClosure K)

theorem factor_eq (d : H₀ m (AlgebraicClosure K)) :
    (coefficient hω n d).val = factor n d := by
  have hc : Mirror.character n hω (Betti.chosen_primitive hω) d.val = chi n d := by
    apply Units.ext
    change ω ^ Dwork.Fermat.Orientation.index hω (Mirror.weight n d.val) = _
    exact Dwork.Fermat.Orientation.eval _ _
  have he := Mirror.evaluation (n:=n) hω (Betti.chosen_primitive hω) d.val
  rw [map_inv,hc] at he
  simp only [coefficient,symmetric,factor,← he,inv_inv,add_comm]

def operator (C : Betti m K) :=
  ((Int.castRingHom (AlgebraicClosure K)).mapMatrix C.J + 1) *
    ∑ d : H₀ m (AlgebraicClosure K),
      factor n d • (Int.castRingHom (AlgebraicClosure K)).mapMatrix (C.a d.val)
end RealOrder.Projective
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.FixedOrderBettiLattice
section


/-! # Integral lattice in the projective diagonal convention -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder.Projective
variable {K : Type u} [Field K] 
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
variable {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m) [CharZero K]
    {C : Betti m K} (X : RealLabels.FermatBasis C) (n : ℕ)


include X in
theorem projective_average :
    (coeff m ω).subtype.mapMatrix (projector hω C n) = operator n C := by
  let j := (coeff m ω).subtype
  have hi (M : Matrix C.W C.W ℤ) :
      j.mapMatrix ((Int.castRingHom (coeff m ω)).mapMatrix M) =
        (Int.castRingHom (AlgebraicClosure K)).mapMatrix M :=
    Matrix.ext fun i k ↦ map_intCast j (M i k)
  have he (x : coeff m ω) (M : Matrix C.W C.W (coeff m ω)) :
      j.mapMatrix (x • M) = x.val • j.mapMatrix M := Matrix.map_smul' j x M (map_mul j)
  rw [formula hω X,correspondence,operator,map_mul,map_add,map_one,hi,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [he,hi,factor_eq]

variable {Δ : Type u} [Group Δ] {r : Δ →* Matrix C.W C.W ℤ}

def lattice (C : Betti m K) (A : Subring (AlgebraicClosure K)) (r : Δ →* Matrix C.W C.W ℤ) :
    Prop :=
  ∃ P : Matrix C.W C.W A, A.subtype.mapMatrix P = operator n C ∧
    ∀ J : Ideal A, Good J → ReductionMap.ontoSp P J C.Q r

include X in
theorem from_fixed_order (j : AlgebraicClosure K →+* ℂ)
    (s : lattice n C (real m ω j) r) : integral_image hω C n r := by
  rw [← fixed hω j] at s
  obtain ⟨P,hP,hs⟩ := s
  have e : P = projector hω C n := Matrix.map_injective Subtype.val_injective
    (hP.trans (projective_average hω X n).symm)
  rw [e] at hs
  exact hs
end RealOrder.Projective
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.RealPencilAtFermatFibre
section



/-! # Real pencil through the standard Fermat decomposition -/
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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

inductive FermatSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (hp : 2 < p) (hl : 2 < ℓ) (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1)
    (dim : Fintype.card ι + 2 < m) (ho : Odd m) (he : Even (Fintype.card ι)) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (C : Betti m K) (G : Loops C π) (T : Etale C π V) (T' : Etale C π W)
    (c : G.realizes T) (c' : G.realizes T')
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (j : AlgebraicClosure K →+* world V) (j' : AlgebraicClosure K →+* world W)
    (X : RealLabels.FermatBasis C)
    (s : BettiSurjective C.Q
      (both (Betti.imageAt j (X.count hω ho he dim) dim hp hc hV).reduced
        (Betti.imageAt j' (X.count hω ho he dim) dim hl (split_ne ha) (split_trace _ ha)).reduced) G.r)
    (h₁ : T.specialize Z hω) (h₂ : T'.specialize Z hω)
    (hlocal : ((Betti.imageAt j' (X.count hω ho he dim) dim hl (split_ne ha) (split_trace _ ha)).original T' ht).placeLaws Z B A)

def FermatFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ (hp : 2 < p) (hl : 2 < ℓ), p ≠ ℓ → 2 < m → ∀ (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1),
    0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      FermatSystems B A p ℓ m K ι ht hp hl hc ha dim ho he

theorem FermatFamilies.sized (e : FermatFamilies B A) : SizedFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hc ha hi he hr hz dim
  have ho := im.out.odd_of_ne_two (by omega)
  cases e hp hl hd hm hc ha hi he hr hz dim ho with
  | sheaves V W hV π hπ Z hZ C G T T' c c' hω j j' X s h₁ h₂ hlocal =>
    exact .sheaves V W hV π hπ Z hZ C G T T' c c' hω j j'
      (X.count hω ho he dim) s h₁ h₂ hlocal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.RealPencilAtComplexFermat
section



/-! # Real projectors from the complex diagonal action -/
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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

inductive ComplexSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (hp : 2 < p) (hl : 2 < ℓ) (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1)
    (dim : Fintype.card ι + 2 < m) (ho : Odd m) (he : Even (Fintype.card ι)) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (C : Betti m K) (G : Loops C π) (T : Etale C π V) (T' : Etale C π W)
    (c : G.realizes T) (c' : G.realizes T')
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (j : AlgebraicClosure K →+* world V) (j' : AlgebraicClosure K →+* world W)
    (X : RealLabels.ComplexFermat C)
    (s : BettiSurjective C.Q
      (both (Betti.imageAt j ((X.betti hω).count hω ho he dim) dim hp hc hV).reduced
        (Betti.imageAt j' ((X.betti hω).count hω ho he dim) dim hl (split_ne ha) (split_trace _ ha)).reduced) G.r)
    (h₁ : T.specialize Z hω) (h₂ : T'.specialize Z hω)
    (hlocal : ((Betti.imageAt j' ((X.betti hω).count hω ho he dim) dim hl (split_ne ha) (split_trace _ ha)).original T' ht).placeLaws Z B A)

def ComplexFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ (hp : 2 < p) (hl : 2 < ℓ), p ≠ ℓ → 2 < m → ∀ (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1),
    0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      ComplexSystems B A p ℓ m K ι ht hp hl hc ha dim ho he

theorem ComplexFamilies.fermat (e : ComplexFamilies B A) : FermatFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hc ha hi he hr hz dim ho
  cases e hp hl hd hm hc ha hi he hr hz dim ho with
  | sheaves V W hV π hπ Z hZ C G T T' c c' hω j j' X s h₁ h₂ hlocal =>
    exact .sheaves V W hV π hπ Z hZ C G T T' c c' hω j j' (X.betti hω) s h₁ h₂ hlocal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.RealPencilAtSquareFreeLevel
section



/-! # Monodromy at square-free level, uniformly in each real pencil -/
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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

inductive OrderSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (hp : 2 < p) (hl : 2 < ℓ) (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1)
    (dim : Fintype.card ι + 2 < m) (ho : Odd m) (he : Even (Fintype.card ι)) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (C : Betti m K) (G : Loops C π) (T : Etale C π V) (T' : Etale C π W)
    (c : G.realizes T) (c' : G.realizes T')
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (X : RealLabels.ComplexFermat C)
    (s : RealOrder.all_quotients hω C (Fintype.card ι) G.r)
    (j : AlgebraicClosure K →+* world V) (j' : AlgebraicClosure K →+* world W)
    (D : RealOrder.Place (V:=V) m ω j) (D' : RealOrder.Place (V:=W) m ω j')
    (h₁ : T.specialize Z hω) (h₂ : T'.specialize Z hω)
    (hlocal : ((Betti.imageAt j' ((X.betti hω).count hω ho he dim) dim hl (split_ne ha) (split_trace _ ha)).original T' ht).placeLaws Z B A)

def OrderFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ (hp : 2 < p) (hl : 2 < ℓ), p ≠ ℓ → 2 < m → ∀ (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1),
    0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      OrderSystems B A p ℓ m K ι ht hp hl hc ha dim ho he

theorem OrderFamilies.complex (e : OrderFamilies B A) : ComplexFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hc ha hi he hr hz dim ho
  cases e hp hl hd hm hc ha hi he hr hz dim ho with
  | sheaves V W π hπ Z hZ C G T T' c c' hω X s j j' D D' h₁ h₂ hlocal =>
    exact .sheaves V W (D.trace hω hc) π hπ Z hZ C G T T' c c' hω j j' X
      (RealOrder.at_the_pair hω hd D D' s _ _) h₁ h₂ hlocal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.RealPencilOnIntegralQuotients
section



/-! # The lattice quotient version of the real pencil -/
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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

inductive LatticeSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (hp : 2 < p) (hl : 2 < ℓ) (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1)
    (dim : Fintype.card ι + 2 < m) (ho : Odd m) (he : Even (Fintype.card ι)) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (C : Betti m K) (G : Loops C π) (T : Etale C π V) (T' : Etale C π W)
    (c : G.realizes T) (c' : G.realizes T')
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (X : RealLabels.ComplexFermat C)
    (s : RealOrder.integral_image hω C (Fintype.card ι) G.r)
    (j : AlgebraicClosure K →+* world V) (j' : AlgebraicClosure K →+* world W)
    (D : RealOrder.Place (V:=V) m ω j) (D' : RealOrder.Place (V:=W) m ω j')
    (h₁ : T.specialize Z hω) (h₂ : T'.specialize Z hω)
    (hlocal : ((Betti.imageAt j' ((X.betti hω).count hω ho he dim) dim hl (split_ne ha) (split_trace _ ha)).original T' ht).placeLaws Z B A)

def LatticeFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ (hp : 2 < p) (hl : 2 < ℓ), p ≠ ℓ → 2 < m → ∀ (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1),
    0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      LatticeSystems B A p ℓ m K ι ht hp hl hc ha dim ho he

theorem LatticeFamilies.order (e : LatticeFamilies B A) : OrderFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hc ha hi he hr hz dim ho
  cases e hp hl hd hm hc ha hi he hr hz dim ho with
  | sheaves V W π hπ Z hZ C G T T' c c' hω X s j j' D D' h₁ h₂ hlocal =>
    exact .sheaves V W π hπ Z hZ C G T T' c c' hω X
      (RealOrder.integral_image.specializes hω C dim s) j j' D D' h₁ h₂ hlocal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.RealPencilModScalars
section



/-! # Real Betti monodromy with the projective correspondence of BLGHT -/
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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

inductive ProjectiveSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (hp : 2 < p) (hl : 2 < ℓ) (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1)
    (dim : Fintype.card ι + 2 < m) (ho : Odd m) (he : Even (Fintype.card ι)) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (C : Betti m K) (G : Loops C π) (T : Etale C π V) (T' : Etale C π W)
    (c : G.realizes T) (c' : G.realizes T')
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (X : RealLabels.ComplexFermat C)
    (s : RealOrder.Projective.lattice (Fintype.card ι) C (RealOrder.real m ω X.j) G.r)
    (j : AlgebraicClosure K →+* world V) (j' : AlgebraicClosure K →+* world W)
    (D : RealOrder.Place (V:=V) m ω j) (D' : RealOrder.Place (V:=W) m ω j')
    (h₁ : T.specialize Z hω) (h₂ : T'.specialize Z hω)
    (hlocal : ((Betti.imageAt j' ((X.betti hω).count hω ho he dim) dim hl (split_ne ha) (split_trace _ ha)).original T' ht).placeLaws Z B A)

def ProjectiveFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ (hp : 2 < p) (hl : 2 < ℓ), p ≠ ℓ → 2 < m → ∀ (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1),
    0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      ProjectiveSystems B A p ℓ m K ι ht hp hl hc ha dim ho he

theorem ProjectiveFamilies.lattice (e : ProjectiveFamilies B A) : LatticeFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hc ha hi he hr hz dim ho
  cases e hp hl hd hm hc ha hi he hr hz dim ho with
  | sheaves V W π hπ Z hZ C G T T' c c' hω X s j j' D D' h₁ h₂ hlocal =>
    exact .sheaves V W π hπ Z hZ C G T T' c c' hω X
      (RealOrder.Projective.from_fixed_order hω (X.betti hω) _ X.j s)
      j j' D D' h₁ h₂ hlocal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.IndividualRealPencilComparisons
section




/-! # A single comparison for each rational prime of a fixed real pencil -/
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

/-- The period and boundary comparisons at a split coefficient prime.
Only a copy of the ordinary p-adic integers is used in these three tests. -/
def PrimeAction.SplitTests [NumberField K] (T : PrimeAction G p)
    (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (Z : LinePaths π m)
    (ht : RootTrace m K) (hp : 2 < p) (hω : IsPrimitiveRoot ω m)
    (X : RealLabels.ComplexFermat C)
    (dim : Fintype.card ι + 2 < m) (ho : Odd m) (he : Even (Fintype.card ι)) : Prop :=
  ∀ (ha : m ∣ p-1) (W : Curves.Valuation.{u} p) [CharZero W.D] (κ : ℤ_[p] ≃+* W.D),
    ∃ j : AlgebraicClosure K →+* world W,
      ((Betti.imageAt j ((X.betti hω).count hω ho he dim) dim hp (split_ne ha)
          (split_trace _ ha)).original (T.extend W κ.toRingHom) ht).placeLaws Z B A

/-- Fix the geometric family, paths, integral Betti realization and complex labels
before asking for a single prime-adic realization at a time. -/
inductive IndividualSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u})
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (C : Betti m K) (G : Loops C π)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (X : RealLabels.ComplexFermat C)
    (s : RealOrder.Projective.lattice (Fintype.card ι) C (RealOrder.real m ω X.j) G.r)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime] (hp : 2 < p), ¬ p ∣ m →
      ∃ T : PrimeAction G p, T.at_good Z hω ∧
        T.SplitTests (ι:=ι) B A Z ht hp hω X dim ho he)

def IndividualFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      IndividualSystems B A m K ι ht dim ho he

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.PairingIndividualRealPrimes
section


/-! # Assembling the real pencil at the coefficient and auxiliary primes -/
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

theorem IndividualFamilies.projective (e : IndividualFamilies B A) : ProjectiveFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl _hd hm hc ha hi he hr ht dim ho
  cases e hm hi he hr ht dim ho with
  | sheaves π hπ Z hZ C G hω X s h =>
    obtain ⟨T,hT,_⟩ := h p hp hc
    obtain ⟨S,hS,hs⟩ := h ℓ hl (split_ne ha)
    obtain ⟨V,hV,_,hD⟩ := RealOrder.choose_place hω X.j hp hc
    let j := (IsAlgClosed.lift (R:=ℚ) (S:=AlgebraicClosure K) (M:=world V)).toRingHom
    obtain ⟨D⟩ := hD j
    let κ := (Coefficient.canonical p V.D).exists.choose
    obtain ⟨W,hW,hu,ht'⟩ := RealOrder.witt_minimal.{u} (split_ne ha)
    let κ' := (Coefficient.canonical ℓ W.D).exists.choose
    have hi' := RealOrder.unramified_bijective κ' hu (RealOrder.small_residue ht' ha)
    obtain ⟨j',hlocal⟩ := hs ha W (RingEquiv.ofBijective κ' hi')
    obtain ⟨U,hU⟩ := RealOrder.local_presentation hω X.j hl (split_ne ha) ht' hu j'
    exact .sheaves V W π hπ Z hZ C G (T.extend V κ) (S.extend W κ') (T.realizes κ)
      (S.realizes κ') hω X s j j' D ⟨U,hU⟩ (T.good Z κ hT) (S.good Z κ' hS) hlocal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end
