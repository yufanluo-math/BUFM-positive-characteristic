import CoreBatch18162
import ChInfinite
import PencilJOrigin
import CoreBatch19159
import SpMultiplicity
import CoreBatch19217


-- PencilRestoreEven
section



/-! # The even pencil using only split commutation, split linearity and real comparison -/
set_option Elab.async false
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

inductive SplitEvenData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : PencilCheck.Levels (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        BUFM.PoleProof.Fermat.tests (evenOrigin hD m hm ho)
          (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree hm ho) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        T.fullMapsOrigin (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a ∧
        ∀ c : T.Tower, evenMapsTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        evenStalkLocalPeriods (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι) c)

def SplitEven (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      SplitEvenData hF hD M m K ι ht dim ho he hm


set_option synthInstance.maxHeartbeats 920000

theorem SplitEven.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {M : Rational.Models} (X : SplitEven hF hD M) :
    PencilCheckEvenReduced hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨t⟩ := X (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves ?_
  intro p hpr h₂ hpm h
  obtain ⟨Y₀,hx,ht₁,hu⟩ := t p h₂ hpm h
  let Y := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  let o := BUFM.Singular.Central.Orientation.odd_degree hm ho
  let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) o
  have hc : Chebotarev K := (BUFM.Theorem13.chebotarev K).quotients
  obtain ⟨h₁,h₂⟩ := BUFM.PoleProof.Fermat.even_compatible (evenOrigin hD m hm ho) Y C₀ o
    hc hr ht hm ho hpm rfl ht₁ hx
  exact ⟨Y₀,h₁,h₂,ht₁,hu⟩



end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- PencilAssembleEven
section



/-! The arithmetic action at zero is a prescribed permutation. -/
set_option Elab.async false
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

inductive ExplicitEvenData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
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
        evenStalkLocalPeriods (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι) c)

def ExplicitEven (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      ExplicitEvenData hF hD M m K ι ht dim ho he hm


set_option synthInstance.maxHeartbeats 920000

theorem ExplicitEven.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {M : Rational.Models} (X : ExplicitEven hF hD M) :
    PencilCheckEvenReduced hF hD M := by
  apply SplitEven.restore
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨t⟩ := X (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves ?_
  intro p hpr h₂ hpm h
  obtain ⟨Y₀,hx,hu⟩ := t p h₂ hpm h
  let Y := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  let o := BUFM.Singular.Central.Orientation.odd_degree hm ho
  let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) o
  have hc : Chebotarev K := (BUFM.Theorem13.chebotarev K).quotients
  obtain ⟨_,hv,_,_⟩ := Circles.EvenFrame.loops (Y:=Y.reversal) Y.U ht.choose_spec.1 Y.acts
  obtain ⟨hs,c⟩ := BUFM.PoleProof.Fermat.even_assemble (evenOrigin hD m hm ho) Y C₀ o
    hc hr ht hm hpm hv hx
  exact ⟨Y₀,hs,BUFM.PoleProof.Fermat.even_geometric (evenOrigin hD m hm ho) Y C₀ o
    hr ht hm ho hpm hx c (hu c).1,hu⟩



end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- JacHasseDavenport
section


/-! # Hasse–Davenport lifting over arbitrary finite fields

We sum the weight given by the signed constant coefficient and the negative
next coefficient over all monic polynomials of a fixed degree. Translating
the next coefficient gives cancellation above degree one. Counting the
same sum with each root counted with multiplicity gives the recursion for
the lifted sums. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4420
noncomputable section
namespace BUFM.PoleProof.Jacobi.Lifting
universe u v w
open scoped Classical
open Function Polynomial Finset Module IntermediateField
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) {n k : ℕ}

abbrev Monics (F : Type u) [Field F] (n : ℕ) :=
  {P : F[X] // P.Monic ∧ P.natDegree = n}

instance monicsFinite (F : Type u) [Field F] [Fintype F] (n : ℕ) : Fintype (Monics F n) :=
  Fintype.ofEquiv (Fin n → F)
    ((monicEquivDegreeLT (R:=F) n).trans (degreeLTEquiv F n).toEquiv).symm

def weight (P : F[X]) : E :=
  χ ((-1)^P.natDegree * constantCoeff P) * ψ (-P.nextCoeff)

theorem multiplicative {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic) :
    weight χ ψ (P*Q) = weight χ ψ P * weight χ ψ Q := by
  rw [weight,weight,weight,hP.nextCoeff_mul hQ,hP.natDegree_mul hQ,map_mul constantCoeff,
    pow_add,mul_mul_mul_comm _ _ (constantCoeff P),map_mul χ,neg_add,ψ.map_add_eq_mul]
  ring

def total (n : ℕ) : E := ∑ P : Monics F n, weight χ ψ P.val

theorem degree_zero (P : Monics F 0) : P.val = 1 := by
  have h := P.prop.1.coeff_natDegree
  rw [P.prop.2] at h
  rw [eq_C_of_natDegree_eq_zero P.prop.2,h,map_one]

theorem total_zero : total χ ψ 0 = 1 := by
  letI : Unique (Monics F 0) :=
    ⟨⟨⟨1,monic_one,natDegree_one⟩⟩,fun P => Subtype.ext (degree_zero P)⟩
  rw [total,Fintype.sum_unique,degree_zero]
  simp [weight,nextCoeff]

def linear : F ≃ Monics F 1 where
  toFun x := ⟨X-C x,monic_X_sub_C x,natDegree_X_sub_C x⟩
  invFun P := - P.val.coeff 0
  left_inv x := by simp
  right_inv P := by
    apply Subtype.ext
    change X-C (-P.val.coeff 0) = P.val
    rw [map_neg,sub_neg_eq_add]
    exact (P.prop.1.eq_X_add_C P.prop.2).symm

theorem total_one : total χ ψ 1 = gaussSum χ ψ := by
  symm
  refine Fintype.sum_equiv linear _ _ fun x => ?_
  change χ x * ψ x = weight χ ψ (X-C x)
  simp [weight,nextCoeff,natDegree_X_sub_C]

end BUFM.PoleProof.Jacobi.Lifting
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4420
noncomputable section
namespace BUFM.PoleProof.Jacobi.Lifting
universe u v w
open scoped Classical
open Function Polynomial Finset Module IntermediateField
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) {n k : ℕ}

def shiftMonic (x : F) (P : Monics F (n+2)) : Monics F (n+2) := by
  have hl : (C x * X^(n+1)).degree < P.val.degree := by
    rw [degree_eq_natDegree P.prop.1.ne_zero,P.prop.2]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast Nat.lt_succ_self _)
  have hn : (C x * X^(n+1)).natDegree < P.val.natDegree := by
    rw [P.prop.2]
    exact lt_of_le_of_lt (natDegree_le_of_degree_le (degree_C_mul_X_pow_le _ _)) (Nat.lt_succ_self _)
  exact ⟨P.val + C x * X^(n+1),P.prop.1.add_of_left hl,
    (natDegree_add_eq_left_of_natDegree_lt hn).trans P.prop.2⟩

def translate (n : ℕ) (x : F) : Equiv.Perm (Monics F (n+2)) where
  toFun := shiftMonic x
  invFun := shiftMonic (-x)
  left_inv P := Subtype.ext (by simp [shiftMonic])
  right_inv P := Subtype.ext (by simp [shiftMonic])

theorem shift_formula (x : F) (P : Monics F (n+2)) :
    weight χ ψ (shiftMonic x P).val = ψ (-x) * weight χ ψ P.val := by
  rw [weight,weight,nextCoeff,nextCoeff,(shiftMonic x P).prop.2,P.prop.2]
  simp only [shiftMonic,Nat.add_one_sub_one,Nat.succ_ne_zero,if_false,coeff_add,
    coeff_C_mul_X_pow,if_true,constantCoeff_apply,if_neg (Ne.symm (Nat.succ_ne_zero _)),
    add_zero,neg_add,ψ.map_add_eq_mul]
  ring

theorem nontrivial (h : ψ.IsPrimitive) : ∃ x : F, ψ (-x) ≠ 1 := by
  by_contra! ht
  apply h one_ne_zero
  refine AddChar.ext _ _ fun x => ?_
  simpa [AddChar.mulShift_apply] using ht (-x)

theorem total_high (h : ψ.IsPrimitive) (hn : 2 ≤ n) : total χ ψ n = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨x,hx⟩ := nontrivial ψ h
  have he : total χ ψ (n+2) = ψ (-x) * total χ ψ (n+2) := by
    rw [total,mul_sum]
    exact Fintype.sum_equiv (translate n x).symm _ _ fun P => by
      obtain ⟨Q,rfl⟩ := (translate n x).surjective P
      rw [Equiv.symm_apply_apply]
      exact shift_formula χ ψ x Q
  exact by_contra fun hn => hx ((mul_eq_right₀ hn).mp he.symm)

end BUFM.PoleProof.Jacobi.Lifting
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4420
noncomputable section
namespace BUFM.PoleProof.Jacobi.Lifting
universe u v w
open scoped Classical
open Function Polynomial Finset Module IntermediateField
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) {n k : ℕ}
variable (a : AlgebraicClosure F)
local notation "mp" => minpoly F a
local notation "d" => natDegree (minpoly F a)
local notation "j" => algebraMap F (AlgebraicClosure F)

theorem poly_monic : (mp).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
theorem degree_pos : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral a)

theorem simple_root : rootMultiplicity a ((mp).map j) = 1 := by
  rw [← count_roots]
  refine Multiset.count_eq_one_of_mem (nodup_roots (Polynomial.Separable.map ?_))
    ((mem_roots_map (poly_monic a).ne_zero).mpr (minpoly.aeval F a))
  exact PerfectField.separable_of_irreducible (minpoly.irreducible (Algebra.IsIntegral.isIntegral a))

def extendRoot (n : ℕ) (Q : Monics F n) : Monics F (d+n) :=
  ⟨mp * Q.val,(poly_monic a).mul Q.prop.1,by rw [(poly_monic a).natDegree_mul Q.prop.1,Q.prop.2]⟩

theorem extend_inj (n : ℕ) : Injective (extendRoot a n) := by
  intro P Q h
  exact Subtype.ext (mul_left_cancel₀ (poly_monic a).ne_zero (congrArg Subtype.val h))

theorem image_root (P : Monics F (d+n)) (h : (P.val.map j).IsRoot a) :
    P ∈ Set.range (extendRoot a n) := by
  rw [Polynomial.IsRoot.def,eval_map,← aeval_def] at h
  obtain ⟨Q,hQ⟩ := minpoly.dvd F a h
  have h₀ : (mp * Q).Monic := hQ ▸ P.prop.1
  have hm := (poly_monic a).of_mul_monic_left h₀
  have hn := P.prop.2
  rw [hQ,(poly_monic a).natDegree_mul hm,add_right_inj] at hn
  exact ⟨⟨Q,hm,hn⟩,Subtype.ext hQ.symm⟩

def moment (n : ℕ) : E :=
  ∑ P : Monics F n, weight χ ψ P.val * (rootMultiplicity a (P.val.map j) : E)

theorem moment_lt (hn : n < d) : moment χ ψ a n = 0 := by
  apply sum_eq_zero
  intro P _
  have h : ¬(P.val.map j).IsRoot a := by
    intro he
    rw [Polynomial.IsRoot.def,eval_map,← aeval_def] at he
    exact not_le_of_gt hn ((natDegree_le_of_dvd (minpoly.dvd F a he) P.prop.1.ne_zero).trans_eq P.prop.2)
  rw [rootMultiplicity_eq_zero h,Nat.cast_zero,mul_zero]

theorem moment_add (n : ℕ) :
    moment χ ψ a (d+n) = weight χ ψ mp * (total χ ψ n + moment χ ψ a n) := by
  symm
  rw [moment,moment,total,← sum_add_distrib,mul_sum]
  refine Fintype.sum_of_injective (extendRoot a n) (extend_inj a n) _ _ ?_ ?_
  · intro P h
    rw [rootMultiplicity_eq_zero (mt (image_root a P) h),Nat.cast_zero,mul_zero]
  · intro Q
    have hn : (mp).map j * Q.val.map j ≠ 0 :=
      mul_ne_zero ((poly_monic a).map j).ne_zero (Q.prop.1.map j).ne_zero
    dsimp only [extendRoot]
    rw [multiplicative χ ψ (poly_monic a) Q.prop.1,Polynomial.map_mul,rootMultiplicity_mul hn,
      simple_root,Nat.cast_add,Nat.cast_one]
    ring

end BUFM.PoleProof.Jacobi.Lifting
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4420
noncomputable section
namespace BUFM.PoleProof.Jacobi.Lifting
universe u v w
open scoped Classical
open Function Polynomial Finset Module IntermediateField
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) {n k : ℕ}
variable (a : AlgebraicClosure F)

def term (n : ℕ) : E := if 0 < n ∧ (minpoly F a).natDegree ∣ n then weight χ ψ (minpoly F a) ^ (n/(minpoly F a).natDegree) else 0

theorem term_lt (hn : n < (minpoly F a).natDegree) : term χ ψ a n = 0 :=
  if_neg (fun h => not_le_of_gt hn (Nat.le_of_dvd h.1 h.2))

theorem term_zero : term χ ψ a 0 = 0 := term_lt χ ψ a (degree_pos a)

theorem term_add (n : ℕ) :
    term χ ψ a ((minpoly F a).natDegree + n) = weight χ ψ (minpoly F a) * (if n = 0 then 1 else term χ ψ a n) := by
  have hd := degree_pos a
  simp only [term, Nat.dvd_add_right dvd_rfl, Nat.add_div_left n hd]
  have h₁ : 0 < (minpoly F a).natDegree + n := by omega
  by_cases hn : n = 0
  · simp [h₁,hn,hd.ne']
  · simp only [h₁,true_and,if_neg hn,Nat.pos_of_ne_zero hn,true_and,pow_succ']
    split_ifs <;> simp

theorem decompose (h : ψ.IsPrimitive) (n : ℕ) :
    moment χ ψ a (n+1) = term χ ψ a (n+1) + term χ ψ a n * gaussSum χ ψ := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  have hd := degree_pos a
  rcases lt_or_ge (n+1) (minpoly F a).natDegree with hlt|hle
  · rw [moment_lt χ ψ a hlt,term_lt χ ψ a hlt,term_lt χ ψ a (by omega),zero_mul,add_zero]
  rcases eq_or_lt_of_le hle with he|hl
  · rw [← he,← Nat.add_zero (minpoly F a).natDegree,moment_add,total_zero,moment_lt χ ψ a hd,term_add,
      term_lt χ ψ a (show n < (minpoly F a).natDegree by omega)]
    simp
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show (minpoly F a).natDegree ≤ n by omega)
  have ihk := ih k (by omega)
  rw [hk,add_assoc,moment_add,term_add,term_add,ihk,if_neg (Nat.succ_ne_zero k)]
  by_cases hk₀ : k = 0
  · rw [if_pos hk₀,hk₀,total_one,term_zero]
    ring
  · rw [if_neg hk₀,total_high χ ψ h (by omega)]
    ring

end BUFM.PoleProof.Jacobi.Lifting
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4420
noncomputable section
namespace BUFM.PoleProof.Jacobi.Lifting
universe u v w
open scoped Classical
open Function Polynomial Finset Module IntermediateField
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) {n k : ℕ}

def pool (F : Type u) [Field F] [Fintype F] (N : ℕ) : Finset (AlgebraicClosure F) :=
  (range (N+1)).biUnion fun n => univ.biUnion fun P : Monics F n =>
    (P.val.map (algebraMap F (AlgebraicClosure F))).roots.toFinset

variable {N : ℕ}

theorem in_pool (hn : n ≤ N) (P : Monics F n) {a : AlgebraicClosure F}
    (ha : a ∈ (P.val.map (algebraMap F (AlgebraicClosure F))).roots) : a ∈ pool F N :=
  mem_biUnion.mpr ⟨n,mem_range.mpr (Nat.lt_succ.mpr hn),
    mem_biUnion.mpr ⟨P,mem_univ _,Multiset.mem_toFinset.mpr ha⟩⟩

theorem small_degree {a : AlgebraicClosure F} (h : (minpoly F a).natDegree ≤ N) :
    a ∈ pool F N :=
  in_pool h ⟨minpoly F a,poly_monic a,rfl⟩
    ((mem_roots_map (poly_monic a).ne_zero).mpr (minpoly.aeval F a))

theorem sum_moment (hn : n ≤ N) :
    (∑ a ∈ pool F N, moment χ ψ a n) = total χ ψ n * (n : E) := by
  simp only [moment,total]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro P _
  rw [← mul_sum,← Nat.cast_sum]
  have hc := Multiset.sum_count_eq_card (fun a ha => in_pool hn P (a:=a) ha)
  simp only [count_roots] at hc
  rw [hc,← natDegree_eq_card_roots' (IsAlgClosed.splits_codomain _),natDegree_map,P.prop.2]

theorem recurrence (h : ψ.IsPrimitive) (hn : n+1 ≤ N) :
    (∑ a ∈ pool F N, term χ ψ a (n+1)) +
      (∑ a ∈ pool F N, term χ ψ a n) * gaussSum χ ψ =
      total χ ψ (n+1) * ((n+1:ℕ):E) := by
  rw [← sum_moment χ ψ hn, sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun a _ => (decompose χ ψ a h n).symm

theorem sum_terms (h : ψ.IsPrimitive) (hn : n ≤ N) (hn₀ : 0 < n) :
    (∑ a ∈ pool F N, term χ ψ a n) = -(-gaussSum χ ψ)^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have H := recurrence χ ψ h hn
    rcases n with _ | n
    · simpa [term_zero,total_one] using H
    · rw [total_high χ ψ h (by omega),zero_mul,ih (by omega) (by omega)] at H
      rw [eq_neg_of_add_eq_zero_left H,pow_succ _ (n+1)]
      ring

end BUFM.PoleProof.Jacobi.Lifting
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4420
noncomputable section
namespace BUFM.PoleProof.Jacobi.Lifting
universe u v w
open scoped Classical
open Function Polynomial Finset Module IntermediateField
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) {n k : ℕ}
variable {L : Type w} [Field L] [Fintype L] [Algebra F L]
    (i : L →ₐ[F] AlgebraicClosure F)

theorem in_image (a : AlgebraicClosure F)
    (h : (minpoly F a).natDegree ∣ finrank F L) : a ∈ Set.range i := by
  obtain ⟨n,hn⟩ := h
  have hc : a ^ Fintype.card L = a := by
    haveI : FiniteDimensional F (F⟮a⟯) :=
      (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral a)).finite
    haveI := Module.finite_of_finite F (M:=F⟮a⟯)
    letI := Fintype.ofFinite (F⟮a⟯)
    have hx := congrArg (algebraMap (F⟮a⟯) (AlgebraicClosure F))
      (FiniteField.pow_card_pow n (AdjoinSimple.gen F a))
    rw [map_pow,AdjoinSimple.algebraMap_gen,Module.card_eq_pow_finrank (K:=F),
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a),← pow_mul,← hn,
      ← Module.card_eq_pow_finrank] at hx
    exact hx
  have hs : Splits (RingHom.id L) (X ^ Fintype.card L - X) := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]
    exact Finset.card_univ
  have ha : a ∈ ((X ^ Fintype.card L - X : L[X]).map i.toRingHom).roots := by
    rw [mem_roots_map (FiniteField.X_pow_card_sub_X_ne_zero L Fintype.one_lt_card)]
    simp [hc]
  rw [roots_map _ hs,Multiset.mem_map] at ha
  obtain ⟨x,_,hx⟩ := ha
  exact ⟨x,hx⟩

theorem degree_mul (x : L) :
    (minpoly F x).natDegree * finrank F⟮x⟯ L = finrank F L := by
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F x),finrank_mul_finrank]

theorem norm_formula (x : L) :
    Algebra.norm F x =
      ((-1)^(minpoly F x).natDegree * constantCoeff (minpoly F x)) ^ finrank F⟮x⟯ L := by
  have hx := IsIntegral.of_finite F x
  let b := IntermediateField.adjoin.powerBasis hx
  rw [Algebra.norm_eq_norm_adjoin F]
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
  rw [← b.finrank,IntermediateField.adjoin.finrank hx] at h
  change Algebra.norm F (AdjoinSimple.gen F x) = _ * (minpoly F (AdjoinSimple.gen F x)).coeff 0 at h
  rw [IntermediateField.minpoly_gen] at h
  rw [h,constantCoeff_apply]

end BUFM.PoleProof.Jacobi.Lifting
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4420
noncomputable section
namespace BUFM.PoleProof.Jacobi.Lifting
universe u v w
open scoped Classical
open Function Polynomial Finset Module IntermediateField
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) {n k : ℕ}
variable {L : Type w} [Field L] [Fintype L] [Algebra F L]
    (i : L →ₐ[F] AlgebraicClosure F)

theorem term_eq (x : L) :
    term χ ψ (i x) (finrank F L) = χ (Algebra.norm F x) * ψ (Algebra.trace F L x) := by
  have hd := minpoly.natDegree_pos (IsIntegral.of_finite F x)
  have h : 0 < finrank F L ∧ (minpoly F (i x)).natDegree ∣ finrank F L := by
    rw [minpoly.algHom_eq i i.injective]
    exact ⟨Module.finrank_pos,_,(degree_mul (F:=F) x).symm⟩
  rw [term,if_pos h,minpoly.algHom_eq i i.injective,← degree_mul (F:=F) x,
    Nat.mul_div_cancel_left _ hd,weight,mul_pow,norm_formula,map_pow,
    trace_eq_finrank_mul_minpoly_nextCoeff,← nsmul_eq_mul,ψ.map_nsmul_eq_pow]

theorem lifting (L : Type w) [Field L] [Fintype L] [Algebra F L] (h : ψ.IsPrimitive) :
    ∑ x : L, χ (Algebra.norm F x) * ψ (Algebra.trace F L x) =
      -(-gaussSum χ ψ)^finrank F L := by
  let i : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let n := finrank F L
  have hn : 0 < n := Module.finrank_pos
  have hx (x : L) : i x ∈ pool F n := by
    apply small_degree
    rw [minpoly.algHom_eq i i.injective]
    exact Nat.le_of_dvd hn ⟨_,(degree_mul (F:=F) x).symm⟩
  let j : L → ↥(pool F n) := fun x => ⟨i x,hx x⟩
  rw [← sum_terms χ ψ h le_rfl hn,← sum_coe_sort (pool F n)]
  refine Fintype.sum_of_injective j (fun x y hxy => i.injective (congrArg Subtype.val hxy))
    (fun x => χ (Algebra.norm F x) * ψ (Algebra.trace F L x))
    (fun a => term χ ψ a.val n) ?_
    (fun x => (term_eq χ ψ i x).symm)
  intro a ha
  refine if_neg fun he => ha ?_
  obtain ⟨x,hx'⟩ := in_image i a.val he.2
  exact ⟨x,Subtype.ext hx'⟩

end BUFM.PoleProof.Jacobi.Lifting
end




end


-- KMGeometric
section



/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}

/-- The two geometric convolution estimates are the only input. -/
theorem GeometricEstimates.matrix (H : GeometricEstimates.{u}) :
    MatrixIndependence.{u} := ⟨multiplicity_closed,H.independence⟩


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CPEquivariance
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
open scoped Classical
open Finset Module Equiv Equiv.Perm
namespace BUFM.Capelli
variable {n : ℕ} {k E : Type*} [Field k] [CharZero k] [Ring E] [Algebra k E]


set_option linter.unusedSectionVars false
abbrev Vec (k : Type*) (n : ℕ) := Fin n → k
abbrev Action (k E : Type*) [Field k] [Ring E] [Algebra k E] (n : ℕ) :=
  Vec k n →ₗ[k] Vec k n →ₗ[k] E

/-- A representation of the matrix Lie algebra, evaluated on rank-one operators.
This permits the central scalar matrix to act by zero. -/
def Brackets (D : Action k E n) : Prop :=
  ∀ x y u v, D x y * D u v - D u v * D x y =
    (y ⬝ᵥ u) • D x v - (v ⬝ᵥ x) • D u y

def entry (D : Action k E n) (s : k) (x y : Vec k n) :=
  (x ⬝ᵥ y) • (s • (1:E)) - D x y

def cell (D : Action k E n) (s : k) : Action k E n := by
  refine LinearMap.mk₂ k (entry D s) ?_ ?_ ?_ ?_
  · intro x y z
    simp only [entry,add_dotProduct,add_smul,map_add,LinearMap.add_apply]
    abel
  · intro c x y
    simp only [entry,smul_dotProduct,map_smul,LinearMap.smul_apply,smul_sub,smul_assoc]
  · intro x y z
    simp only [entry,dotProduct_add,add_smul,map_add]
    abel
  · intro c x y
    simp only [entry,dotProduct_smul,map_smul,smul_sub,smul_assoc]

theorem cell_apply (D : Action k E n) (s : k) (x y : Vec k n) :
    cell D s x y = entry D s x y := rfl

theorem Brackets.swap_two {D : Action k E n} (h : Brackets D) (s : k) (x u y v : Vec k n) :
    cell D s x y * cell D (s - 1) u v + cell D s u y * cell D (s - 1) x v =
    cell D s x v * cell D (s - 1) u y + cell D s u v * cell D (s - 1) x y := by
  have h₁ := h x y u v
  have h₂ := h x v u y
  rw [dotProduct_comm y u,dotProduct_comm v x] at h₁
  rw [dotProduct_comm v u,dotProduct_comm y x] at h₂
  simp only [cell_apply,entry,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [show D x y * D u v = _ from sub_eq_iff_eq_add.mp h₁,
      show D x v * D u y = _ from sub_eq_iff_eq_add.mp h₂]
  module

set_option linter.unusedSectionVars false
abbrev Frame (k : Type*) (n : ℕ) := Fin n → Vec k n

def term (D : Action k E n) (s : k) (x y : Frame k n) (σ : Perm (Fin n)) : E :=
  ((List.finRange n).map (fun i ↦ cell D (s - i.val) (x i) (y (σ i)))).prod

def quantity (D : Action k E n) (s : k) (x y : Frame k n) : E :=
  ∑ σ : Perm (Fin n), sign σ • term D s x y σ

def columns (D : Action k E n) (s : k) (x : Frame k n) :
    (Vec k n) [⋀^Fin n]→ₗ[k] E :=
  MultilinearMap.alternatization ((MultilinearMap.mkPiAlgebraFin k n E).compLinearMap
    (fun i ↦ cell D (s-i.val) (x i)))

theorem columns_apply (D : Action k E n) (s : k) (x y : Frame k n) :
    columns D s x y = quantity D s x y := by
  simp only [columns,MultilinearMap.alternatization_apply,MultilinearMap.domDomCongr_apply,
    MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebraFin_apply,List.ofFn_eq_map]
  rfl

def rowForm (D : Action k E n) (s : k) (y : Frame k n) :
    MultilinearMap k (fun _ : Fin n ↦ Vec k n) E :=
  ∑ σ : Perm (Fin n), ((sign σ : ℤ):k) •
    ((MultilinearMap.mkPiAlgebraFin k n E).compLinearMap
      (fun i ↦ (cell D (s-i.val)).flip (y (σ i))))

theorem rowForm_apply (D : Action k E n) (s : k) (x y : Frame k n) :
    rowForm D s y x = quantity D s x y := by
  simp only [rowForm,MultilinearMap.sum_apply,MultilinearMap.smul_apply,
    MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebraFin_apply,List.ofFn_eq_map,
    Int.cast_smul_eq_zsmul]
  rfl

set_option linter.unusedSectionVars false
theorem adjacent {i j : Fin n} (h : i.val + 1 = j.val) :
    ∃ l m, List.finRange n = l ++ i :: j :: m := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        cases n with
        | zero => exact Fin.elim0 j
        | succ n =>
          have : j = 0 := Fin.ext (by simp at h; simpa using h)
          subst j
          rw [List.finRange_succ,List.finRange_succ,List.map_cons]
          exact ⟨[],_,rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        obtain ⟨l,m,e⟩ := ih (i:=i) (j:=j) (by simpa using h)
        rw [List.finRange_succ,e,List.map_append,List.map_cons,List.map_cons]
        exact ⟨0 :: l.map Fin.succ,m.map Fin.succ,rfl⟩

theorem adjacent_ne {i j : Fin n} (h : i.val + 1 = j.val) : i ≠ j := by omega

theorem outside {l m : List (Fin n)} {i j : Fin n} (h : List.finRange n = l ++ i :: j :: m) :
    ∀ a ∈ l ++ m, Equiv.swap i j a = a := by
  have hn := List.nodup_finRange n
  rw [h,List.nodup_append] at hn
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact Equiv.swap_apply_of_ne_of_ne (fun he ↦ hn.2.2 ha (by simp [he]))
      (fun he ↦ hn.2.2 ha (by simp [he]))
  have h' := hn.2.1
  rw [List.nodup_cons,List.nodup_cons] at h'
  exact Equiv.swap_apply_of_ne_of_ne (fun he ↦ h'.1 (by rw [← he];exact List.mem_cons_of_mem _ ha))
    (fun he ↦ h'.2.1 (he ▸ ha))

set_option linter.unusedSectionVars false
theorem split_term (D : Action k E n) (s : k) (x y : Frame k n) (σ : Perm (Fin n))
    {i j : Fin n} (h : i.val+1 = j.val) :
    ∃ L R : E, ∀ ρ τ : Perm (Fin n), (ρ = 1 ∨ ρ = Equiv.swap i j) →
      (τ = 1 ∨ τ = Equiv.swap i j) →
      term D s (x ∘ ρ) y (σ*τ) =
      L * (cell D (s-i.val) (x (ρ i)) (y (σ (τ i))) *
        cell D (s-i.val-1) (x (ρ j)) (y (σ (τ j)))) * R := by
  obtain ⟨l,m,he⟩ := adjacent h
  let T (ρ τ : Perm (Fin n)) (a : Fin n) :=
    cell D (s-a.val) (x (ρ a)) (y (σ (τ a)))
  refine ⟨(l.map (T 1 1)).prod,(m.map (T 1 1)).prod,?_⟩
  intro ρ τ hρ hτ
  have hT (a) (ha : a ∈ l ++ m) : T ρ τ a = T 1 1 a := by
    have hp := outside he a ha
    rcases hρ with rfl|rfl <;> rcases hτ with rfl|rfl <;> simp only [T,hp,one_apply]
  have hl : l.map (T ρ τ) = l.map (T 1 1) := List.map_congr_left fun a ha ↦
    hT a (List.mem_append_left _ ha)
  have hm : m.map (T ρ τ) = m.map (T 1 1) := List.map_congr_left fun a ha ↦
    hT a (List.mem_append_right _ ha)
  change ((List.finRange n).map (T ρ τ)).prod = _
  have hc : s - j.val = s - i.val - 1 := by rw [←h];push_cast;ring
  rw [he,List.map_append,List.prod_append,hl,List.map_cons,List.map_cons,hm,
    List.prod_cons,List.prod_cons]
  simp only [T,hc,mul_assoc]

theorem Brackets.swap_sum {D : Action k E n} (H : Brackets D) (s : k) (x y : Frame k n)
    (σ : Perm (Fin n)) {i j : Fin n} (h : i.val+1 = j.val) :
    term D s x y σ + term D s (x ∘ Equiv.swap i j) y σ =
    term D s x y (σ * Equiv.swap i j) + term D s (x ∘ Equiv.swap i j) y (σ * Equiv.swap i j) := by
  obtain ⟨L,R,e⟩ := split_term D s x y σ h
  have p := e 1 1 (.inl rfl) (.inl rfl)
  have q := e _ 1 (.inr rfl) (.inl rfl)
  have a := e 1 _ (.inl rfl) (.inr rfl)
  have b := e _ _ (.inr rfl) (.inr rfl)
  simp only [mul_one,Perm.coe_one,Function.comp_id,id,swap_apply_left,swap_apply_right] at p q a b
  rw [p,q,a,b,← add_mul,← add_mul,← mul_add,← mul_add,H.swap_two]

set_option linter.unusedSectionVars false
theorem Brackets.swap_value {D : Action k E n} (H : Brackets D) (s : k) (x y : Frame k n)
    {i j : Fin n} (h : i.val+1 = j.val) :
    quantity D s (x ∘ Equiv.swap i j) y = -quantity D s x y := by
  apply eq_neg_of_add_eq_zero_right
  let T (σ : Perm (Fin n)) :=
    sign σ • (term D s x y σ + term D s (x ∘ Equiv.swap i j) y σ)
  have hs (σ : Perm (Fin n)) : T ((Equiv.mulRight (Equiv.swap i j)) σ) = -T σ := by
    change sign (σ * Equiv.swap i j) • (term D s x y (σ * Equiv.swap i j) +
      term D s (x ∘ Equiv.swap i j) y (σ * Equiv.swap i j)) = -T σ
    rw [← H.swap_sum s x y σ h,Perm.sign_mul,sign_swap (adjacent_ne h)]
    simp only [T, Units.smul_def, Units.val_mul,Units.val_neg,Units.val_one,mul_neg_one,neg_smul]
  have hz : ∑ σ, T σ = 0 := by
    apply (neg_eq_self k E).mp
    rw [← Finset.sum_neg_distrib,← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) T]
    exact Finset.sum_congr rfl fun i _ ↦ (hs i).symm
  simp only [T,smul_add,Finset.sum_add_distrib] at hz
  exact hz

theorem Brackets.permute {D : Action k E n} (H : Brackets D) (s : k)
    (x y : Frame k n) (σ : Perm (Fin n)) :
    quantity D s (x ∘ σ) y = sign σ • quantity D s x y := by
  cases n with
  | zero =>
    have he : σ = 1 := Subsingleton.elim _ _
    rw [he,Perm.sign_one,one_smul]
    rfl
  | succ n =>
    have he := (Equiv.Perm.mclosure_swap_castSucc_succ n).symm ▸
      (show σ ∈ (⊤ : Submonoid (Perm (Fin (n+1)))) from trivial)
    induction he using Submonoid.closure_induction generalizing x with
    | mem ρ hρ =>
      obtain ⟨i,rfl⟩ := hρ
      have hi : i.castSucc.val+1 = i.succ.val := rfl
      rw [H.swap_value s x y hi,sign_swap (adjacent_ne hi)]
      simp only [Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul]
    | one =>
      rw [Perm.sign_one,one_smul]
      rfl
    | mul ρ τ _ _ hρ hτ =>
      change quantity D s ((x ∘ ρ) ∘ τ) y = _
      rw [hτ,hρ,Perm.sign_mul,← mul_smul,mul_comm]

set_option linter.unusedSectionVars false
def Brackets.rows {D : Action k E n} (h : Brackets D) (s : k) (y : Frame k n) :
    (Vec k n) [⋀^Fin n]→ₗ[k] E := by
  refine ⟨rowForm D s y, ?_⟩
  intro x i j h₁ h₂
  have he : x ∘ Equiv.swap i j = x := by
    funext a
    rw [Function.comp_apply,Equiv.swap_apply_def]
    split_ifs with e he
    · rw [e,h₁]
    · rw [he,h₁]
    · rfl
  have hp := h.permute s x y (Equiv.swap i j)
  rw [he,Perm.sign_swap h₂,Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul] at hp
  change rowForm D s y x = 0
  rw [rowForm_apply]
  exact (neg_eq_self k E).mp hp.symm

def standard (k : Type*) [Field k] (n : ℕ) : Frame k n :=
  Pi.basisFun k (Fin n)

theorem value_formula (a : (Vec k n) [⋀^Fin n]→ₗ[k] E) (x : Frame k n) :
    a x = (Matrix.of x).det • a (standard k n) := by
  let b := Module.Free.chooseBasis k E
  apply b.ext_elem
  intro i
  let f := b.coord i
  change f (a x) = f ((Matrix.of x).det • a (standard k n))
  have h := DFunLike.congr_fun
    (AlternatingMap.eq_smul_basis_det (Pi.basisFun k (Fin n)) (f.compAlternatingMap a)) x
  rw [AlternatingMap.smul_apply,Pi.basisFun_det_apply,smul_eq_mul,mul_comm] at h
  rw [map_smul,smul_eq_mul]
  exact h

def operator (D : Action k E n) (s : k) := quantity D s (standard k n) (standard k n)

theorem Brackets.change {D : Action k E n} (h : Brackets D) (s : k) (x y : Frame k n) :
    quantity D s x y = ((Matrix.of x).det * (Matrix.of y).det) • operator D s := by
  have he := value_formula (h.rows s y) x
  change rowForm D s y x = _ • rowForm D s y (standard k n) at he
  rw [rowForm_apply,rowForm_apply] at he
  rw [he,←columns_apply,value_formula (columns D s (standard k n)) y,columns_apply,mul_smul]
  rfl


end BUFM.Capelli
end

end


-- CPCentral
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
open scoped Classical
open Finset Module Equiv Equiv.Perm
namespace BUFM.Capelli
variable {n : ℕ} {k E : Type*} [Field k] [CharZero k] [Ring E] [Algebra k E]


set_option linter.unusedSectionVars false
open Function

theorem list_leibniz {ι : Type*} [DecidableEq ι] (T : E) (a : ι → E)
    (l : List ι) (hl : l.Nodup) :
    T * (l.map a).prod - (l.map a).prod * T =
      ∑ i ∈ l.toFinset, (l.map (update a i (T * a i - a i * T))).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    have he : (l.map (update a j (T * a j - a j * T))) = l.map a := by
      exact List.map_congr_left fun i hi ↦ update_of_ne (show i ≠ j from
        fun e ↦ hj (e ▸ hi)) _ _
    have hx (i) (hi : i ∈ l.toFinset) :
        ((j :: l).map (update a i (T * a i - a i * T))).prod =
          a j * (l.map (update a i (T * a i - a i * T))).prod := by
      have hn : j ≠ i := fun h ↦ hj (h.symm ▸ List.mem_toFinset.mp hi)
      rw [List.map_cons,List.prod_cons,update_of_ne hn]
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hj),Finset.sum_congr rfl hx,
        ← Finset.mul_sum,←ih hl]
    simp only [List.map_cons,List.prod_cons,he,update_self]
    noncomm_ring

theorem product_leibniz (T : E) (a : Fin n → E) :
    T * (MultilinearMap.mkPiAlgebraFin k n E a) -
      (MultilinearMap.mkPiAlgebraFin k n E a) * T =
      ∑ i, MultilinearMap.mkPiAlgebraFin k n E
        (update a i (T * a i - a i * T)) := by
  simp only [MultilinearMap.mkPiAlgebraFin_apply,List.ofFn_eq_map]
  rw [list_leibniz T a _ (List.nodup_finRange n),List.toFinset_finRange]

theorem det_single (i : Fin n) (x : Vec k n) :
    (Matrix.of (update (standard k n) i x)).det = x i := by
  have he : Matrix.of (standard k n) = (1 : Matrix (Fin n) (Fin n) k) := by
    ext a b
    simp [standard,Pi.single_apply,Matrix.one_apply,eq_comm]
  have hs : ∑ j, x j • (Matrix.of (standard k n)) j = x := by
    ext a
    simp [standard,Pi.single_apply,Finset.sum_apply]
  have ht := Matrix.det_updateRow_sum (Matrix.of (standard k n)) i x
  rw [hs,he,Matrix.det_one,smul_eq_mul,mul_one] at ht
  rw [← he] at ht
  exact ht

set_option linter.unusedSectionVars false
open Function
def Infinitesimal (D : Action k E n) (x y F G : Frame k n) (T : E) :=
  ∀ i j t, T * cell D t (x i) (y j) - cell D t (x i) (y j) * T =
    cell D t (F i) (y j) + cell D t (x i) (G j)

theorem term_prod (D : Action k E n) (s : k) (x y : Frame k n) (σ : Perm (Fin n)) :
    term D s x y σ = MultilinearMap.mkPiAlgebraFin k n E
      (fun i ↦ cell D (s-i.val) (x i) (y (σ i))) := by
  rw [MultilinearMap.mkPiAlgebraFin_apply,List.ofFn_eq_map]
  rfl

theorem Infinitesimal.expand {D : Action k E n} {x y F G : Frame k n} {T : E}
    (h : Infinitesimal D x y F G T) (s : k) (σ : Perm (Fin n)) :
    T * term D s x y σ - term D s x y σ * T =
      (∑ i, term D s (update x i (F i)) y σ) +
      ∑ j, term D s x (update y j (G j)) σ := by
  rw [←Equiv.sum_comp σ (fun j ↦ term D s x (update y j (G j)) σ),
    ← Finset.sum_add_distrib,term_prod, product_leibniz]
  apply Finset.sum_congr rfl
  intro i _
  rw [h,MultilinearMap.map_update_add,term_prod,term_prod]
  congr 2
  · ext j : 1
    by_cases hj : j = i
    · subst j
      simp
    rw [update_of_ne hj,update_of_ne hj]
  · ext j : 1
    by_cases hj : j = i
    · subst j
      simp
    rw [update_of_ne hj,update_of_ne (σ.injective.ne hj)]

set_option linter.unusedSectionVars false
open Function
theorem Infinitesimal.total {D : Action k E n} {x y F G : Frame k n} {T : E}
    (h : Infinitesimal D x y F G T) (s : k) :
    T * quantity D s x y - quantity D s x y * T =
      (∑ i, quantity D s (update x i (F i)) y) +
      ∑ j, quantity D s x (update y j (G j)) := by
  simp only [quantity,Finset.mul_sum,Finset.sum_mul,Units.smul_def,
    mul_smul_comm,smul_mul_assoc,← Finset.sum_sub_distrib,← smul_sub,h.expand,
    smul_add,Finset.sum_add_distrib,Finset.smul_sum]
  congr 1 <;> exact Finset.sum_comm

theorem det_standard (k : Type*) [Field k] (n : ℕ) :
    (Matrix.of (standard k n)).det = 1 := by
  convert Matrix.det_one (n:=Fin n) (R:=k) using 2
  ext a b
  simp [standard,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem Brackets.commute {D : Action k E n} (h : Brackets D) (s : k) {F G : Frame k n} {T : E}
    (ht : Infinitesimal D (standard k n) (standard k n) F G T)
    (hc : ∀ i, F i i + G i i = 0) : Commute T (operator D s) := by
  change T * quantity D s (standard k n) (standard k n) =
    quantity D s (standard k n) (standard k n) * T
  apply sub_eq_zero.mp
  rw [ht.total, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [h.change,h.change s (standard k n),det_standard,det_single,det_single,mul_one,one_mul,
    ← add_smul,hc,zero_smul]

theorem Brackets.lie {D : Action k E n} (h : Brackets D) (s : k) (a b : Vec k n) :
    Commute (D a b) (operator D s) := by
  apply h.commute s (F:=fun i ↦ b i • a) (G:=fun j ↦ -(a j) • b)
  · intro i j t
    simp only [cell_apply,entry,smul_dotProduct,dotProduct_smul,map_smul,
      LinearMap.smul_apply,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
      smul_assoc]
    have he := h a b (standard k n i) (standard k n j)
    have hs (i : Fin n) (v : Vec k n) : Pi.single i 1 ⬝ᵥ v = v i := by
      rw [dotProduct_comm,dotProduct_single_one]
    simp only [standard,Pi.basisFun_apply,dotProduct_single_one,hs] at he ⊢
    rw [show D a b * D (Pi.single i 1) (Pi.single j 1) = _ from sub_eq_iff_eq_add.mp he]
    module
  · intro i
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

set_option linter.unusedSectionVars false
open Function
theorem through_product {ι : Type*} (a b : ι → E) (T : E)
    (h : ∀ i, T * a i = b i * T) (l : List ι) :
    T * (l.map a).prod = (l.map b).prod * T := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,←mul_assoc,h]
    rw [mul_assoc,ih,mul_assoc]

theorem Brackets.transport {D : Action k E n} (h : Brackets D) (s : k)
    (T : E) (x y : Frame k n)
    (hxy : ∀ i j, (x i ⬝ᵥ y j) = (standard k n i ⬝ᵥ standard k n j))
    (ht : ∀ i j, T * D (standard k n i) (standard k n j) = D (x i) (y j) * T) :
    Commute T (operator D s) := by
  have he : T * operator D s = quantity D s x y * T := by
    simp only [operator,quantity,Finset.mul_sum,Finset.sum_mul,Units.smul_def,
      mul_smul_comm,smul_mul_assoc,term]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    apply through_product
    intro i
    rw [cell_apply,cell_apply,entry,entry,hxy,mul_sub,sub_mul,ht]
    simp only [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  have hm : (Matrix.of x) * (Matrix.of y).transpose =
      (Matrix.of (standard k n)) * (Matrix.of (standard k n)).transpose := by
    ext i j
    exact hxy i j
  have hc := congrArg Matrix.det hm
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_transpose,
    det_standard,mul_one] at hc
  rw [h.change,hc,one_smul] at he
  exact he





end BUFM.Capelli
end

end


-- CPRankOne
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
open scoped Classical
open Finset Module Equiv Equiv.Perm
namespace BUFM.Capelli
variable {n : ℕ} {k E : Type*} [Field k] [CharZero k] [Ring E] [Algebra k E]


set_option linter.unusedSectionVars false
open Function
open Matrix
open scoped Matrix
namespace RankOne
abbrev Sq (k : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) k
def outer (x y : Vec k n) : Sq k n := Matrix.vecMulVec x y

def traceless (x y : Vec k n) : Sq k n :=
  outer x y - ((x ⬝ᵥ y)/(n:k)) • 1

theorem product (x y u v : Vec k n) :
    outer x y * outer u v = (y ⬝ᵥ u) • outer x v := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem left (M : Sq k n) (x y : Vec k n) :
    M * outer x y = outer (M *ᵥ x) y := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply,
    Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem right (M : Sq k n) (x y : Vec k n) :
    outer x y * M = outer x (y ᵥ* M) := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply,
    Matrix.vecMul,dotProduct,Finset.mul_sum,mul_assoc]

theorem relation (x y u v : Vec k n) :
    traceless x y * traceless u v - traceless u v * traceless x y =
    (y ⬝ᵥ u) • traceless x v - (v ⬝ᵥ x) • traceless u y := by
  simp only [traceless,sub_mul,mul_sub,product,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [dotProduct_comm u y,dotProduct_comm v x]
  simp only [div_eq_mul_inv]
  module
end RankOne

set_option linter.unusedSectionVars false
open Function
open Matrix
open scoped Matrix
namespace RankOne
variable {ι : Type*} [DecidableEq ι]
variable (D : (ι → Sq k n) →ₗ[k] E) (s : ι)
def project : Action k E n := by
  refine LinearMap.mk₂ k (fun x y ↦ D (Pi.single s (traceless x y))) ?_ ?_ ?_ ?_
  · intro x u y
    dsimp only
    have h : outer (x+u) y = outer x y + outer u y := by
      ext i j; simp [outer,Matrix.vecMulVec_apply,add_mul]
    rw [traceless,h,add_dotProduct,add_div,add_smul,show outer x y + outer u y -
      (((x ⬝ᵥ y)/(n:k)) • 1 + ((u ⬝ᵥ y)/(n:k)) • 1) = traceless x y + traceless u y by
      unfold traceless;abel,Pi.single_add,map_add]
  · intro a x y
    dsimp only
    have ht : traceless (a • x) y = a • traceless x y := by
      have h : outer (a • x) y = a • outer x y := by
        ext i j; simp [outer,Matrix.vecMulVec_apply,mul_assoc]
      rw [traceless,h,smul_dotProduct,traceless,smul_sub,smul_smul,smul_eq_mul,mul_div_assoc]
    rw [ht,Pi.single_smul,map_smul]
  · intro x y v
    dsimp only
    have h : outer x (y+v) = outer x y + outer x v := by
      ext i j; simp [outer,Matrix.vecMulVec_apply,mul_add]
    rw [traceless,h,dotProduct_add,add_div,add_smul,show outer x y + outer x v -
      (((x ⬝ᵥ y)/(n:k)) • 1 + ((x ⬝ᵥ v)/(n:k)) • 1) = traceless x y + traceless x v by
      unfold traceless;abel,Pi.single_add,map_add]
  · intro a x y
    dsimp only
    have ht : traceless x (a • y) = a • traceless x y := by
      have h : outer x (a • y) = a • outer x y := by
        ext i j; simp [outer,Matrix.vecMulVec_apply,mul_left_comm]
      rw [traceless,h,dotProduct_smul,traceless,smul_sub,smul_smul,smul_eq_mul,mul_div_assoc]
    rw [ht,Pi.single_smul,map_smul]

theorem project_apply (x y : Vec k n) :
    project D s x y = D (Pi.single s (traceless x y)) := rfl

def LieMap := ∀ x y, D (x*y-y*x) = D x * D y - D y * D x

theorem bracket (H : LieMap D) : Brackets (project D s) := by
  intro x y u v
  simp only [project_apply]
  rw [← H,← Pi.single_mul,← Pi.single_mul,← Pi.single_sub,relation,Pi.single_sub,
    Pi.single_smul,Pi.single_smul,map_sub,map_smul,map_smul]

end RankOne

set_option linter.unusedSectionVars false
open Function
open Matrix
open scoped Matrix
namespace RankOne
variable {ι : Type*} [DecidableEq ι]
variable (D : (ι → Sq k n) →ₗ[k] E) (s : ι)
theorem preserve (U V : Sq k n) (h : V * U = 1) (x y : Vec k n) :
    (U *ᵥ x) ⬝ᵥ (y ᵥ* V) = x ⬝ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec,vecMul_vecMul,h,vecMul_one,dotProduct_comm]

theorem conjugated (U V : ι → Sq k n) (hu : U*V = 1) (hv : V*U = 1)
    (x y : Vec k n) :
    U * (Pi.single s (traceless x y)) * V =
    Pi.single s (traceless (U s *ᵥ x) (y ᵥ* V s)) := by
  have hu' : U s * V s = 1 := congrFun hu s
  have hv' : V s * U s = 1 := congrFun hv s
  rw [←Pi.single_mul_right,←Pi.single_mul_left,traceless,traceless,preserve _ _ hv',
    mul_sub,sub_mul,left,right,mul_smul_comm,smul_mul_assoc,mul_one,hu']

theorem rotation (H : LieMap D) (z : k) (U V : ι → Sq k n) (hu : U*V = 1) (hv : V*U = 1)
    (T : E) (he : ∀ M, T * D M = D (U * M * V) * T) :
    Commute T (operator (project D s) z) := by
  have hv' : V s * U s = 1 := congrFun hv s
  apply (bracket D s H).transport z T (fun i ↦ U s *ᵥ standard k n i)
    (fun i ↦ standard k n i ᵥ* V s)
  · intro i j
    exact preserve _ _ hv' _ _
  intro i j
  rw [project_apply,project_apply,he,conjugated _ _ _ hu hv]

theorem LieMap.ident (H : LieMap D) (z : k) (T : E) (he : ∀ M, T * D M = D M * T) :
    Commute T (operator (project D s) z) := by
  apply rotation D s H z 1 1 (one_mul _) (one_mul _) T
  intro M
  rw [one_mul,mul_one,he]

end RankOne

set_option linter.unusedSectionVars false
open Function
open Matrix
open scoped Matrix
namespace RankOne
variable {ι : Type*} [DecidableEq ι]
variable (D : (ι → Sq k n) →ₗ[k] E) (s : ι)
theorem transform (U : Sq k n) (x y : Vec k n) :
    U * traceless x y - traceless x y * U =
      traceless (U *ᵥ x) y + traceless x (-(y ᵥ* U)) := by
  have he : outer x (-(y ᵥ* U)) = -outer x (y ᵥ* U) := by
    ext i j
    simp [outer, Matrix.vecMulVec_apply]
  have hd : (U *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (y ᵥ* U) := by
    rw [dotProduct_comm,dotProduct_mulVec,dotProduct_comm]
  simp only [traceless,mul_sub,sub_mul,left,right,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
    hd,dotProduct_neg,neg_div,neg_smul,he]
  abel

theorem infinitesimal (H : LieMap D) (M : ι → Sq k n) :
    Infinitesimal (project D s) (standard k n) (standard k n)
      (fun i ↦ M s *ᵥ standard k n i) (fun j ↦ -(standard k n j ᵥ* M s)) (D M) := by
  intro i j t
  let x := standard k n i
  let y := standard k n j
  have hd : (M s *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (y ᵥ* M s) := by
    rw [dotProduct_comm,dotProduct_mulVec,dotProduct_comm]
  simp only [cell_apply,entry,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
    project_apply]
  have he := H M (Pi.single s (traceless x y))
  rw [←Pi.single_mul_right,←Pi.single_mul_left,←Pi.single_sub,transform,Pi.single_add,
    map_add] at he
  dsimp only [x,y] at hd he
  rw [hd, dotProduct_neg,neg_smul,show D M * D (Pi.single s (traceless (standard k n i)
    (standard k n j))) = _ from sub_eq_iff_eq_add.mp he.symm]
  abel

theorem all_lie (H : LieMap D) (z : k) (M : ι → Sq k n) :
    Commute (D M) (operator (project D s) z) := by
  apply (bracket D s H).commute z (infinitesimal D s H M)
  intro i
  simp [standard,mulVec,vecMul,Pi.single_apply,dotProduct,Finset.sum_ite]

end RankOne


end BUFM.Capelli
end

end


-- CPDegree
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
open scoped Classical
open Finset Module Equiv Equiv.Perm
namespace BUFM.Capelli
variable {n : ℕ} {k E : Type*} [Field k] [CharZero k] [Ring E] [Algebra k E]


set_option linter.unusedSectionVars false
open Function
open Polynomial

theorem cell_add (D : Action k E n) (u t s : k) (x y : Vec k n) (f : E →ₗ[k] k)
    (v : E) :
    f (cell D (t + s - u) x y * v) =
      (x ⬝ᵥ y) * t * f v + f (cell D (s-u) x y * v) := by
  rw [cell_apply,cell_apply,entry,entry]
  simp only [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul]
  ring

theorem list_polynomial (D : Action k E n) (c : k) (x y : Frame k n)
    (l : List (Fin n)) (f : E →ₗ[k] k) :
    ∃ p : k[X], (∀ t, f ((l.map (fun i ↦ cell D (t+c-i.val) (x i) (y i))).prod) =
      p.eval t) ∧ (∀ j : ℕ, l.length < j → p.coeff j = 0) ∧
      p.coeff l.length = (l.map (fun i ↦ x i ⬝ᵥ y i)).prod * f 1 := by
  induction l generalizing f with
  | nil =>
    refine ⟨C (f 1),by simp,?_,by simp⟩
    intro j hj
    rw [coeff_C,if_neg (by omega)]
  | cons i l ih =>
    let g := f.comp (LinearMap.mul k E (cell D (c-i.val) (x i) (y i)))
    obtain ⟨p,hp,hb,he⟩ := ih f
    obtain ⟨q,hq,hb',_⟩ := ih g
    refine ⟨C (x i ⬝ᵥ y i) * (X * p) + q,?_,?_,?_⟩
    · intro t
      rw [List.map_cons,List.prod_cons,cell_add,eval_add,eval_mul,eval_C,eval_mul,eval_X,
        ← hp t,← hq t,mul_assoc]
      rfl
    · intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [coeff_add,coeff_C_mul,coeff_X_mul,hb j (by simpa using hj),hb' _ (by simp at hj;omega),
          mul_zero,zero_add]
    · rw [List.length_cons,coeff_add,coeff_C_mul,coeff_X_mul,he,hb' _ (by omega),
        List.map_cons,List.prod_cons,add_zero,mul_assoc]

set_option linter.unusedSectionVars false
open Function
open Polynomial

theorem standard_pair (k : Type*) [Field k] (i j : Fin n) :
    (standard k n i ⬝ᵥ standard k n j) = (1 : Matrix (Fin n) (Fin n) k) j i := by
  simp [standard,dotProduct_single_one,Pi.single_apply,Matrix.one_apply]

theorem term_polynomial (D : Action k E n) (c : k) (f : E →ₗ[k] k) (h : f 1 = 1)
    (σ : Perm (Fin n)) : ∃ p : k[X],
    (∀ t, f (sign σ • term D (t+c) (standard k n) (standard k n) σ) = p.eval t) ∧
    p.natDegree ≤ n ∧ p.coeff n = ((sign σ : ℤ) : k) *
      ∏ i, (1 : Matrix (Fin n) (Fin n) k) (σ i) i := by
  obtain ⟨p,hp,hb,he⟩ := list_polynomial D c (standard k n) (standard k n ∘ σ) (List.finRange n) f
  refine ⟨C ((sign σ : ℤ):k) * p, ?_, ?_, ?_⟩
  · intro z
    rw [Units.smul_def,←Int.cast_smul_eq_zsmul k,map_smul,eval_mul,eval_C,←hp,smul_eq_mul]
    rfl
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_C_mul,hb _ (by simpa using hj),mul_zero]
  · simp only [List.length_finRange,Function.comp_apply,standard_pair,h,mul_one] at he
    rw [coeff_C_mul,he,←List.ofFn_eq_map,List.prod_ofFn]

theorem polynomial (D : Action k E n) (c : k) (f : E →ₗ[k] k) (h : f 1 = 1) :
    ∃ p : k[X], p.Monic ∧ p.natDegree = n ∧
      ∀ t, f (operator D (t+c)) = p.eval t := by
  choose p hp hb hc using term_polynomial D c f h
  have ht : (∑ σ, p σ).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ p fun σ _ ↦ hb σ
  have he : (∑ σ, p σ).coeff n = 1 := by
    rw [finset_sum_coeff]
    simp only [hc,←Matrix.det_apply',Matrix.det_one]
  refine ⟨_,monic_of_natDegree_le_of_coeff_eq_one n ht he,
    natDegree_eq_of_le_of_coeff_ne_zero ht (he ▸ one_ne_zero),?_⟩
  intro t
  simp only [operator,quantity,map_sum,hp,eval_finset_sum]



end BUFM.Capelli
end

end


-- DAReflection
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
open scoped Classical
open Finset Module Equiv Equiv.Perm
namespace BUFM.Capelli
variable {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
open scoped ComplexConjugate
namespace Adjoint
variable {R : E → E → Prop}


set_option linter.unusedSectionVars false
structure Laws {E : Type*} [Ring E] [Algebra ℂ E] (R : E → E → Prop) : Prop where
  zero : R 0 0
  one : R 1 1
  add : ∀ {x y a b}, R x y → R a b → R (x+a) (y+b)
  mul : ∀ {x y a b}, R x y → R a b → R (x*a) (b*y)
  scalar : ∀ (c : ℂ) {x y}, R x y → R (c • x) ((conj c) • y)

theorem Laws.neg (h : Laws R) {a b} (ha : R a b) : R (-a) (-b) := by
  simpa only [map_neg,map_one,neg_smul,one_smul] using h.scalar (-1) ha

theorem Laws.sub (h : Laws R) {a b x y} (ha : R a b) (hx : R x y) : R (a-x) (b-y) := by
  simpa only [sub_eq_add_neg] using h.add ha (h.neg hx)

theorem Laws.total {ι : Type*} (h : Laws R) (s : Finset ι) (a b : ι → E)
    (ha : ∀ i, R (a i) (b i)) : R (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using h.zero
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact h.add (ha i) ih

theorem Laws.word {ι : Type*} (h : Laws R) (l : List ι) (a b : ι → E)
    (ha : ∀ i, R (a i) (-(b i))) :
    R (l.map a).prod (((-1:ℂ)^l.length) • (l.reverse.map b).prod) := by
  induction l with
  | nil => simpa using h.one
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.reverse_cons,List.map_append,List.prod_append,
      List.map_singleton,List.prod_singleton,List.length_cons,pow_succ]
    simpa only [smul_mul_assoc,neg_smul,one_smul,mul_neg,mul_one,smul_neg] using
      h.mul (ha i) ih

set_option linter.unusedSectionVars false
abbrev ρ (n : ℕ) := ((n : ℂ) - 1) / 2

theorem rev_shift (z : ℂ) (i : Fin n) :
    conj (z + ρ n - (i.val:ℂ)) = - (-conj z + ρ n - ((Fin.rev i).val:ℂ)) := by
  have he : (((Fin.rev i).val:ℂ) + (i.val:ℂ) + 1) = n := by
    exact_mod_cast (show (Fin.rev i).val + i.val + 1 = n by simp [Fin.rev]; omega)
  simp only [ρ,map_sub,map_add,map_div₀,map_natCast,map_ofNat,map_one]
  linear_combination -he

def Skew (R : E → E → Prop) (D D' : Action ℂ E n) :=
  ∀ i j, R (D (standard ℂ n i) (standard ℂ n j)) (-D' (standard ℂ n i) (standard ℂ n j))

theorem Laws.cell_rev (h : Laws R) {D D' : Action ℂ E n} (H : Skew R D D')
    (z : ℂ) (i j : Fin n) :
    R (cell D (z+ρ n-i.val) (standard ℂ n i) (standard ℂ n j))
      (-(cell D' (-conj z+ρ n-(Fin.rev i).val) (standard ℂ n i) (standard ℂ n j))) := by
  have hd : conj (standard ℂ n i ⬝ᵥ standard ℂ n j) =
      (standard ℂ n i ⬝ᵥ standard ℂ n j) := by
    rw [standard_pair,Matrix.one_apply]
    split <;> simp
  simp only [cell_apply,entry]
  have he :=
    h.sub (h.scalar (standard ℂ n i ⬝ᵥ standard ℂ n j)
        (h.scalar (z+ρ n-i.val) h.one)) (H i j)
  rw [hd,rev_shift,neg_smul,smul_neg,neg_sub_neg] at he
  rw [neg_sub]
  exact he

set_option linter.unusedSectionVars false
theorem Laws.sign_smul (h : Laws R) {x y : E} (ε : ℤˣ) (hxy : R x y) :
    R (ε • x) (ε • y) := by
  rcases Int.units_eq_one_or ε with hε|hε
  · simpa only [hε,one_smul] using hxy
  · simpa only [hε,Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul] using h.neg hxy

theorem Laws.term_rev (h : Laws R) {D D' : Action ℂ E n} (H : Skew R D D') (z : ℂ)
    (σ : Perm (Fin n)) :
    R (term D (z+ρ n) (standard ℂ n) (standard ℂ n) σ)
      (((-1:ℂ)^n) • term D' (-conj z+ρ n) (standard ℂ n ∘ Fin.revPerm) (standard ℂ n)
        (σ * Fin.revPerm)) := by
  have he := h.word (List.finRange n)
    (fun i ↦ cell D (z+ρ n-i.val) (standard ℂ n i) (standard ℂ n (σ i)))
    (fun i ↦ cell D' (-conj z+ρ n-(Fin.rev i).val) (standard ℂ n i) (standard ℂ n (σ i)))
    (fun i ↦ h.cell_rev H z i (σ i))
  simpa only [List.length_finRange,List.finRange_reverse,List.map_map,Function.comp_def,
    Fin.rev_rev,term,Perm.mul_apply,Fin.revPerm_apply] using he

set_option linter.unusedSectionVars false
theorem reflected_quantity {D : Action ℂ E n} (h : Brackets D)
    (x y : Frame ℂ n) (s : ℂ) (τ : Perm (Fin n)) :
    ∑ σ : Perm (Fin n), sign σ • term D s (x ∘ τ) y (σ * τ) = quantity D s x y := by
  have he := Equiv.sum_comp (Equiv.mulRight τ) (fun σ ↦ sign σ • term D s (x ∘ τ) y σ)
  change (∑ σ, sign (σ * τ) • term D s (x ∘ τ) y (σ * τ)) = quantity D s (x ∘ τ) y at he
  rw [h.permute s x y τ] at he
  have hf := congrArg (fun v ↦ sign τ • v) he
  simp only [Finset.smul_sum,← mul_smul,Int.units_mul_self,one_smul] at hf
  rw [← hf]
  refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
  rw [map_mul,mul_left_comm,Int.units_mul_self,mul_one]

theorem Laws.reflection (h : Laws R) {D D' : Action ℂ E n} (H : Skew R D D')
    (H' : Brackets D') (z : ℂ) :
    R (operator D (z+ρ n)) (((-1:ℂ)^n) • operator D' (-conj z+ρ n)) := by
  unfold operator
  rw [← reflected_quantity H' _ _ _ Fin.revPerm, Finset.smul_sum]
  apply h.total
  intro σ
  rw [smul_comm]
  exact h.sign_smul _ (h.term_rev H z σ)




end Adjoint
end BUFM.Capelli
end

end
