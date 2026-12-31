import CoreBatch10322
import CoreBatch10293
import CoreBatch00302
import CoreBatch00295
import CoreBatch00297


-- Positive.DescentToRealCoefficientRing
section



/-! # Real cyclotomic coefficients are integral over the original DVR -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [IsIntegrallyClosed R] [CharZero R]

omit [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem descend_integral {x : Closure R} (hi : IsIntegral R x)
    (hf : ∀ g : Closure R ≃ₐ[FractionRing R] Closure R, g x = x) :
    ∃ c : R, algebraMap R (Closure R) c = x := by
  have hm : x ∈ (⊥ : IntermediateField (FractionRing R) (Closure R)) := by
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    exact fun g _ ↦ hf g
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp hm
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (R:=R) (A:=FractionRing R) (B:=Closure R)
      (algebraMap (FractionRing R) (Closure R)).injective (x:=b) (hb.symm ▸ hi))
  refine ⟨c,?_⟩
  change algebraMap (FractionRing R) (Closure R) (algebraMap R (FractionRing R) c) = x
  rw [hc,hb]

theorem real_integral (h : RootTrace m (ResidueField R)) (hm : (m : ResidueField R) ≠ 0)
    {x : Closure R} (hx : x^m = 1) :
    ∃ c : R, algebraMap R (Closure R) c = x + x⁻¹ := by
  have hi : IsIntegral R x := IsIntegral.of_pow (NeZero.pos m) (by rw [hx];exact isIntegral_one)
  apply descend_integral
  · rw [← previous_power hx]
    exact hi.add (hi.pow _)
  intro g
  have hh : g x = x ∨ g x = x⁻¹ := conjugate_roots h hm (g.restrictScalars R) hx
  rw [map_add,map_inv₀]
  rcases hh with h₁|h₂
  · rw [h₁]
  rw [h₂,inv_inv,add_comm]

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.UnitOrderForRealProjector
section



/-! # Denominators of the real projector and the split auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

variable [Fact p.Prime]

omit [NeZero m] in
theorem split_trace (k : Type u) [Field k] [CharP k p] (hd : m ∣ p-1) : RootTrace m k := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hz
  have hp : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  obtain ⟨d,hd⟩ := hd
  have hu : IsPrimitiveRoot z (p-1) := hz ▸ IsPrimitiveRoot.orderOf z
  have hx : IsPrimitiveRoot (z ^ d).val m :=
    IsPrimitiveRoot.coe_units_iff.mpr (hu.pow hp (hd.trans (mul_comm m d)))
  let f := ZMod.castHom (n:=p) (dvd_refl p) k
  have he := hx.map_of_injective f.injective
  exact ⟨_,he.map_of_injective (algebraMap k (AlgebraicClosure k)).injective,
    f (z^d).val + (f (z^d).val)⁻¹,by rw [map_add,map_inv₀]⟩

theorem split_ne (hd : m ∣ p-1) : ¬ p ∣ m := by
  have h := (Fact.out : p.Prime).one_lt
  have hh := Nat.le_of_dvd (show 0 < p-1 from by omega) hd
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (by omega)

omit [Fact p.Prime] in
theorem denominator {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)
    (V : Curves.Valuation.{u} p) (hp : 2 < p) (hc : ¬ p ∣ m) :
    IsUnit (2 * (Fintype.card (Mirror.diagonals m K) : V.D)) := by
  have hu (n : ℕ) (h : ¬ p ∣ n) : IsUnit (n : V.D) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast,Ne,CharP.cast_eq_zero_iff _ p]
    exact h
  have ht : IsUnit (2:V.D) := by
    simpa only [Nat.cast_ofNat] using hu 2 (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hd := (Mirror.diagonals m K).card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,
      hω.card_rootsOfUnity] at hd
  exact ht.mul (isUnit_of_dvd_unit (Nat.cast_dvd_cast hd)
    (by rw [Nat.cast_pow];exact (hu m hc).pow _))

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.IntegralWeightsOfRealPencil
section



/-! # Integral coefficients of the real Dwork correspondence at a nonsplit prime -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} {V : Curves.Valuation.{u} p}
    {u : (world V)ˣ} [CharZero V.D] {n : ℕ} {C : Betti m K}

theorem integral_weight (hω : IsPrimitiveRoot ω m) (hu : IsPrimitiveRoot u m)
    (hp : 2 < p) (hc : ¬ p ∣ m) (h : RootTrace m (ResidueField V.D))
    (g : Bool × diagonals m (AlgebraicClosure K)) :
    ∃ a : V.D, toWorld V a = realWeight u (Mirror.power n hω) g := by
  let d := Mirror.power n hω g.2
  have hx : (u^d).val ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val,← pow_mul,mul_comm,pow_mul,hu.pow_eq_one,one_pow,Units.val_one]
  obtain ⟨c,he⟩ := real_integral h (by rw [Ne,CharP.cast_eq_zero_iff _ p];exact hc) hx
  have hs : toWorld V c = symmetric u d := by
    rw [symmetric,Units.val_inv_eq_inv_val]
    exact he
  let D := 2 * (Fintype.card (diagonals m (AlgebraicClosure K)) : V.D)
  have ht : IsUnit D := denominator hω V hp hc
  have hm : toWorld V ht.unit.inv = (toWorld V D)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    exact (congrArg (toWorld V) ht.unit.inv_val).trans (map_one _)
  refine ⟨c * ht.unit.inv,?_⟩
  rw [map_mul,hs,hm,realWeight,div_eq_mul_inv]
  simp only [D,map_mul,map_ofNat,map_natCast]
  rfl

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.IntegralRealCorrespondence
section



/-! # Construction of the real correspondence over the coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} {V : Curves.Valuation.{u} p}
    {u : (world V)ˣ} [CharZero V.D] {n : ℕ} {C : Betti m K}

namespace Betti

def integral_twist (C : Betti m K) (g : Bool × diagonals m (AlgebraicClosure K)) :=
  if g.1 then C.a g.2 else C.J * C.a g.2

theorem twist_map (C : Betti m K) {E : Type u} [Field E]
    (g : Bool × diagonals m (AlgebraicClosure K)) :
    (Int.castRingHom E).mapMatrix (C.integral_twist g) = (C.stalk E).act g := by
  rw [integral_twist,Stalk.act]
  split
  · rfl
  rw [map_mul]
  rfl

theorem integral_projector (C : Betti m K) (hω : IsPrimitiveRoot ω m) (hu : IsPrimitiveRoot u m)
    (hp : 2 < p) (hc : ¬ p ∣ m) (h : RootTrace m (ResidueField V.D)) (n : ℕ) :
    ∃ P : Matrix C.W C.W V.D,
      (toWorld V).mapMatrix P = (C.stalk (world V)).projector hω u n := by
  choose c he using integral_weight (n:=n) hω hu hp hc h
  refine ⟨∑ g, c g • (Int.castRingHom V.D).mapMatrix (C.integral_twist g),?_⟩
  rw [map_sum,Stalk.projector]
  refine Finset.sum_congr rfl (fun g _ ↦ ?_)
  have hm (M : Matrix C.W C.W V.D) :
      (toWorld V).mapMatrix (c g • M) = toWorld V (c g) • (toWorld V).mapMatrix M :=
    Matrix.map_smul' (toWorld V) (c g) M (map_mul (toWorld V))
  rw [hm,he,Etale.restricts,C.twist_map]

end Betti
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.BettiMultiplicityOfRealPencil
section



/-! # Computing the trace of the real correspondence from a single Betti character -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} {V : Curves.Valuation.{u} p}
    {u : (world V)ˣ} [CharZero V.D] {n : ℕ} {C : Betti m K}

open Control.Adeles.Pieces Dwork.DualPair.Integral
namespace Betti

abbrev chosen (hω : IsPrimitiveRoot ω m) := Units.mk0 ω (hω.ne_zero (NeZero.ne m))

theorem chosen_primitive (hω : IsPrimitiveRoot ω m) : IsPrimitiveRoot (chosen hω) m :=
  IsPrimitiveRoot.coe_units_iff.mp hω

def multiplicity (C : Betti m K) (hω : IsPrimitiveRoot ω m) (n : ℕ) : Prop :=
  finrank (AlgebraicClosure K)
    (Diamond.weight (linear (C.stalk (AlgebraicClosure K)).ρ)
      (Mirror.character n hω (chosen_primitive hω))) = n

theorem trace_from_character [CharZero K] {hω : IsPrimitiveRoot ω m}
    (h : C.multiplicity hω n) (dim : n+2 < m) :
    ((C.stalk (AlgebraicClosure K)).projector hω (chosen hω) n).trace = n := by
  let S := Diamond.weight (linear (C.stalk (AlgebraicClosure K)).ρ)
    (Mirror.character n hω (chosen_primitive hω))
  let j : (ULift.{u} (Fin n) → AlgebraicClosure K) ≃ₗ[AlgebraicClosure K] S :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi,Fintype.card_ulift,Fintype.card_fin]
      exact h.symm)
  let R := C.flipData hω (chosen_primitive hω) dim
  have he : (C.stalk (AlgebraicClosure K)).projector hω (chosen hω) n = R.idempotent :=
    R.real_sum (Mirror.evaluation hω (chosen_primitive hω))
  rw [he,← (R.frame j).ul,trace_mul_comm,(R.frame j).lu,trace_one,
    Fintype.card_ulift,Fintype.card_fin]

end Betti
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.ScalarExtensionOfRealProjector
section


/-! # Compatibility of the single Betti correspondence with every coefficient embedding -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} {V : Curves.Valuation.{u} p}
    {u : (world V)ˣ} [CharZero V.D] {n : ℕ} {C : Betti m K}

open Control.Adeles.Pieces Dwork.DualPair.Integral
namespace Betti

variable {E : Type u} [Field E] (j : AlgebraicClosure K →+* E) (hω : IsPrimitiveRoot ω m)
abbrev chosenAt := Units.map j.toMonoidHom (chosen hω)

theorem primitiveAt : IsPrimitiveRoot (chosenAt j hω) m :=
  IsPrimitiveRoot.coe_units_iff.mp (hω.map_of_injective j.injective)

theorem valueAt (d : ℕ) :
    j (symmetric (chosen hω) d) = symmetric (chosenAt j hω) d := by
  simp only [symmetric,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,map_add,map_inv₀,map_pow]
  rfl

theorem projectorAt (C : Betti m K) (n : ℕ) :
    j.mapMatrix ((C.stalk (AlgebraicClosure K)).projector hω (chosen hω) n) =
      (C.stalk E).projector hω (chosenAt j hω) n := by
  rw [Stalk.projector,Stalk.projector,map_sum]
  refine Finset.sum_congr rfl (fun g _ ↦ ?_)
  have ht : j.mapMatrix ((C.stalk (AlgebraicClosure K)).act g) = (C.stalk E).act g := by
    rw [← C.twist_map,← C.twist_map]
    ext i k
    exact map_intCast j (C.integral_twist g i k)
  have hh (r : AlgebraicClosure K) (M : Matrix C.W C.W (AlgebraicClosure K)) :
      j.mapMatrix (r • M) = j r • j.mapMatrix M := Matrix.map_smul' j r M (map_mul j)
  rw [hh,ht,realWeight,realWeight,map_div₀,valueAt,map_mul,map_ofNat,map_natCast]

theorem traceAt [CharZero K] (h : C.multiplicity hω n) (dim : n+2 < m) :
    ((C.stalk E).projector hω (chosenAt j hω) n).trace = n := by
  rw [← C.projectorAt,Bundle.map_trace,trace_from_character h dim,map_natCast]

end Betti
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.RealCyclotomicCoefficientRing
section



/-! # The real coefficient ring and the traces of roots of unity -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)
/-- The real coefficient ring with 2 and the pencil degree inverted. -/
def coeff (m : ℕ) (ω : K) : Subring K :=
  Subring.closure {ω + ω⁻¹,(2*(m:K))⁻¹}

omit [NeZero m] in
theorem generator : ω + ω⁻¹ ∈ coeff m ω :=
  Subring.subset_closure (Set.mem_insert _ _)

omit [NeZero m] in
theorem denominator_mem : (2*(m:K))⁻¹ ∈ coeff m ω :=
  Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

omit [NeZero m] in
theorem traces (u : Kˣ) (i : ℕ) : symmetric u i ∈ coeff m u.val := by
  induction i using Nat.twoStepInduction with
  | zero => simpa only [symmetric,pow_zero,inv_one,Units.val_one] using
      (coeff m u.val).add_mem (coeff m u.val).one_mem (coeff m u.val).one_mem
  | one => simpa only [symmetric,pow_one,Units.val_inv_eq_inv_val] using
      (generator (ω:=u.val) (m:=m))
  | more n h₁ h₂ =>
    have e : symmetric u (n+2) =
        (u.val + u.val⁻¹) * symmetric u (n+1) - symmetric u n := by
      simp only [symmetric,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,
        pow_succ,_root_.mul_inv]
      field_simp [u.ne_zero]
      ring
    rw [e]
    exact (coeff m u.val).sub_mem ((coeff m u.val).mul_mem generator h₂) h₁
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.RealOrderDenominators
section


/-! # Order of the diagonal subgroup in the real coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)
variable [CharZero K]

theorem invert_factor {b : ℕ} (h : b ∣ (2*m) ^ m) :
    (b:K)⁻¹ ∈ coeff m ω := by
  obtain ⟨c,hc⟩ := h
  have hu : ((2:K)*m)^m ≠ 0 := by
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)))
  have hd : ((2:K)*m)^m = (b:K)*c := by exact_mod_cast hc
  have e : (b:K)⁻¹ = (c:K) * ((2:K)*m)⁻¹ ^ m := by
    apply inv_eq_of_mul_eq_one_left
    rw [inv_pow,mul_comm _ (b:K),← mul_assoc,← hd,mul_inv_cancel₀ hu]
  rw [e]
  exact (coeff m ω).mul_mem (natCast_mem _ c) ((coeff m ω).pow_mem denominator_mem m)

include hω in
theorem inverse_order :
    (2*(Fintype.card (diagonals m K):K))⁻¹ ∈ coeff m ω := by
  have hd := (diagonals m K).card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,
      hω.card_rootsOfUnity,Fintype.card_fin] at hd
  rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul]
  apply invert_factor
  rw [mul_pow]
  exact mul_dvd_mul (dvd_pow_self _ (NeZero.ne m)) hd
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.BettiProjectorOverTheOrder
section


/-! # One real Betti projector before the choice of coefficient places -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
open Dwork.DualPair.Integral
variable [CharZero K]

def weight (n : ℕ) (g : Bool × diagonals m (AlgebraicClosure K)) : coeff m ω :=
  ⟨realWeight (Betti.chosen hω) (Mirror.power n hω) g,by
    rw [realWeight,div_eq_mul_inv]
    exact (coeff m ω).mul_mem (traces (Betti.chosen hω) _) (inverse_order hω)⟩

def projector (C : Betti m K) (n : ℕ) : Matrix C.W C.W (coeff m ω) :=
  ∑ g, weight hω n g • (Int.castRingHom (coeff m ω)).mapMatrix (C.integral_twist g)

theorem forget (C : Betti m K) (n : ℕ) :
    (coeff m ω).subtype.mapMatrix (projector hω C n) =
      (C.stalk (AlgebraicClosure K)).projector hω (Betti.chosen hω) n := by
  let f := (coeff m ω).subtype
  rw [projector,Stalk.projector,map_sum]
  refine Finset.sum_congr rfl (fun g _ ↦ ?_)
  have h (c : coeff m ω) (M : Matrix C.W C.W (coeff m ω)) :
      f.mapMatrix (c • M) = f c • f.mapMatrix M := Matrix.map_smul' f c M (map_mul f)
  have e (N : Matrix C.W C.W ℤ) :
      f.mapMatrix ((Int.castRingHom (coeff m ω)).mapMatrix N) =
        (Int.castRingHom (AlgebraicClosure K)).mapMatrix N := by
    ext i j
    exact map_intCast f (N i j)
  rw [h,e,C.twist_map]
  rfl
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.DescentOfRootTrace
section


/-! # Recognizing the trace field in an arbitrary extension -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)
omit [NeZero m] in
theorem descend_trace {k E : Type u} [Field k] [Field E] (i : k →+* E)
    {a : k} {z : E} (hz : IsPrimitiveRoot z m) (he : i a = z + z⁻¹)
    (hm : 0 < m) (hn : (m:k) ≠ 0) : RootTrace m k := by
  letI := i.toAlgebra
  let B := integralClosure k E
  let f : B →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let y : B := ⟨z,IsIntegral.of_pow hm (by rw [hz.pow_eq_one];exact isIntegral_one)⟩
  have hy : IsPrimitiveRoot y m :=
    IsPrimitiveRoot.of_map_of_injective (f:=B.val) hz Subtype.val_injective
  have ht : algebraMap k B a = y + y^(m-1) := by
    apply Subtype.val_injective (p:=fun t ↦ t ∈ B)
    change B.val (algebraMap k B a) = B.val (y + y^(m-1))
    rw [B.val.commutes,map_add,map_pow]
    change i a = z + z^(m-1)
    haveI : NeZero m := ⟨hm.ne'⟩
    rwa [previous_power hz.pow_eq_one]
  haveI : NeZero m := ⟨hm.ne'⟩
  have hp : IsPrimitiveRoot (f y) m := reduce_primitive f.toRingHom (by
    rw [← map_natCast (algebraMap k _)];exact (map_ne_zero _).mpr hn) hy
  refine ⟨_,hp,a,?_⟩
  rw [← f.commutes,ht,map_add,map_pow,previous_power hp.pow_eq_one]
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.TraceAtACoefficientPlace
section


/-! # The real trace survives reduction at every good place -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] {E : Type u} [Field E] [Algebra R E]

theorem residue_trace {x : E} {a : R} (hx : IsPrimitiveRoot x m)
    (ha : algebraMap R E a = x + x⁻¹) (hm : (m : ResidueField R) ≠ 0) :
    RootTrace m (ResidueField R) := by
  let B := integralClosure R E
  letI : IsLocalRing B := PlaceRing.DirectArtin.AlgebraicUnits.integral_local R B
  letI := local_integral R B
  let f := ResidueField.map (algebraMap R B)
  let z : B := ⟨x,IsIntegral.of_pow (NeZero.pos m) (by rw [hx.pow_eq_one];exact isIntegral_one)⟩
  have hz : IsPrimitiveRoot z m :=
    IsPrimitiveRoot.of_map_of_injective (f:=B.val) hx Subtype.val_injective
  have hu := reduce_primitive (residue B) (by
    rw [← map_natCast f];exact (map_ne_zero f).mpr hm) hz
  refine descend_trace f (a:=residue R a) hu ?_ (NeZero.pos m) hm
  have ht : algebraMap R B a = z + z^(m-1) := by
    apply Subtype.ext
    change B.val (algebraMap R B a) = B.val (z + z^(m-1))
    rw [B.val.commutes,map_add,map_pow]
    change algebraMap R E a = x + x^(m-1)
    rwa [previous_power hx.pow_eq_one]
  rw [ResidueField.map_residue,ht,map_add,map_pow,previous_power hu.pow_eq_one]
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.FirstQuotientOfACompletion
section



/-! # First quotient of the completion at a maximal ideal -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 105000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
/-- A presentation of a local coefficient ring as the completion at
a maximal ideal of the original coefficient ring. -/
structure AtIdeal (R k : Type u) [CommRing R] [CommRing k] where
  I : Ideal R
  maximal : I.IsMaximal
  e : PlaceRing.complete I ≃+* k

namespace AtIdeal
variable (V : AtIdeal R k)

def of : R →+* k := V.e.toRingHom.comp (PlaceRing.incl V.I)

def first : k →+* R ⧸ V.I := (PlaceRing.first V.I).comp V.e.symm.toRingHom

theorem first_of (x : R) : V.first (V.of x) = Ideal.Quotient.mk (V.I) x := by
  change PlaceRing.first V.I (V.e.symm (V.e (PlaceRing.incl V.I x))) = _
  rw [V.e.symm_apply_apply,PlaceRing.first_incl]

theorem first_onto : Function.Surjective V.first := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨V.of x,V.first_of x⟩

variable [IsLocalRing k]

theorem maximal_kernel : RingHom.ker V.first = maximalIdeal k := by
  haveI : V.I.IsMaximal := V.maximal
  letI := Ideal.Quotient.field (V.I)
  exact eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective V.first V.first_onto)

end AtIdeal
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.ReductionFromTheOrder
section


/-! # The defining ideal and the residue map of a completed order -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
namespace AtIdeal
variable [IsLocalRing k] (V : AtIdeal R k)

def red := (residue k).comp V.of

theorem surjective : Function.Surjective V.red := by
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (V.first x)
  refine ⟨z,?_⟩
  change residue k (V.of z) = residue k x
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,← V.maximal_kernel,
    RingHom.mem_ker,map_sub,sub_eq_zero,V.first_of,hz]

theorem kernel : RingHom.ker V.red = V.I := by
  ext x
  change residue k (V.of x) = 0 ↔ _
  rw [residue_eq_zero_iff,← V.maximal_kernel,RingHom.mem_ker,
    V.first_of,Ideal.Quotient.eq_zero_iff_mem]

end AtIdeal
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.DistinctResidueCharacteristics
section


/-! # The primes over a product with distinct residue characteristics -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
/-- The finite square-free quotients with pairwise distinct residue
characteristics in BLGHT, Corollary 4.8. -/
structure Good (J : Ideal R) : Prop where
  finite : Finite (R ⧸ J)
  radical : J.IsRadical
  distinct : ∀ P Q : Ideal R, P.IsPrime → Q.IsPrime → J ≤ P → J ≤ Q →
    (∀ n : ℕ, (n : R) ∈ P ↔ (n : R) ∈ Q) → P = Q

theorem over_product {P I J : Ideal R} (hi : I.IsMaximal) (hj : J.IsMaximal)
    (hp : P.IsPrime) (h : I * J ≤ P) : P = I ∨ P = J :=
  (hp.mul_le.mp h).imp (fun e ↦ (hi.eq_of_le hp.ne_top e).symm)
    (fun e ↦ (hj.eq_of_le hp.ne_top e).symm)

namespace AtIdeal
variable [IsLocalRing k] [IsLocalRing F] (V : AtIdeal R k) (W : AtIdeal R F)
    {p q : ℕ} [CharP (ResidueField k) p] [CharP (ResidueField F) q]

theorem char_ideal (n : ℕ) : (n : R) ∈ V.I ↔ p ∣ n := by
  rw [← V.kernel,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff _ p]

theorem primes (hp : p ≠ q) : V.I ≠ W.I := by
  intro h
  apply hp
  have e (n : ℕ) := (V.char_ideal (p:=p) n).symm.trans
    ((iff_of_eq (congrArg (fun I : Ideal R ↦ (n:R) ∈ I) h)).trans (W.char_ideal (p:=q) n))
  exact Nat.dvd_antisymm ((e q).mpr dvd_rfl) ((e p).mp dvd_rfl)

theorem coprime (hp : p ≠ q) : IsCoprime V.I W.I := by
  haveI := V.maximal
  haveI := W.maximal
  exact Ideal.isCoprime_of_isMaximal (V.primes W hp)

end AtIdeal
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.PairedReductionOfTheOrder
section


/-! # Two completed coefficient rings and the Chinese remainder map -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
namespace AtIdeal
variable [IsLocalRing k] [IsLocalRing F] (V : AtIdeal R k) (W : AtIdeal R F)
    {p q : ℕ} [CharP (ResidueField k) p] [CharP (ResidueField F) q]

theorem pair_onto (hp : p ≠ q) : Function.Surjective (V.red.prod W.red) := by
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := V.surjective x
  obtain ⟨b,rfl⟩ := W.surjective y
  obtain ⟨i,hi,j,hj,h⟩ := Ideal.isCoprime_iff_exists.mp (V.coprime W hp)
  rw [← V.kernel,RingHom.mem_ker] at hi
  rw [← W.kernel,RingHom.mem_ker] at hj
  have e := congrArg V.red h
  have f := congrArg W.red h
  rw [map_add,hi,zero_add,map_one] at e
  rw [map_add,hj,add_zero,map_one] at f
  exact ⟨a*j + b*i,by rw [RingHom.prod_apply];simp only [map_add,map_mul,e,f,hi,hj,
    mul_zero,mul_one,add_zero,zero_add]⟩

theorem pair_kernel (hp : p ≠ q) : V.I * W.I = RingHom.ker (V.red.prod W.red) := by
  rw [Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp (V.coprime W hp)),
    ← V.kernel,← W.kernel]
  ext x
  exact (Prod.mk.injEq (V.red x) (W.red x) 0 0).symm.to_iff

def chinese (hp : p ≠ q) : (R ⧸ V.I * W.I) ≃+* ResidueField k × ResidueField F :=
  (Ideal.quotEquivOfEq (V.pair_kernel W hp)).trans
    (RingHom.quotientKerEquivOfSurjective (V.pair_onto W hp))

theorem chinese_mk (hp : p ≠ q) (x : R) :
    V.chinese W hp (Ideal.Quotient.mk (V.I * W.I) x) = (V.red x,W.red x) := by
  rw [chinese,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk]
  rfl

end AtIdeal
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.SquareFreeProductAtTwoPrimes
section


/-! # Verification of the support conditions in Corollary 4.8 of BLGHT -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
namespace RealOrder
variable {R k F : Type u} [CommRing R] [CommRing k] [CommRing F]
namespace AtIdeal
variable [IsLocalRing k] [IsLocalRing F] (V : AtIdeal R k) (W : AtIdeal R F)
    {p q : ℕ} [CharP (ResidueField k) p] [CharP (ResidueField F) q]

theorem good [Finite (ResidueField k)] [Finite (ResidueField F)]
    (hp : p ≠ q) : Good (V.I * W.I) := by
  refine ⟨Finite.of_injective (V.chinese W hp) (V.chinese W hp).injective,?_,?_⟩
  · rw [Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp (V.coprime W hp))]
    exact V.maximal.isPrime.isRadical.inf W.maximal.isPrime.isRadical
  have h : ¬ ∀ n : ℕ, (n : R) ∈ V.I ↔ (n : R) ∈ W.I := by
    intro hn
    apply hp
    have e (n : ℕ) := (V.char_ideal (p:=p) n).symm.trans
      ((hn n).trans (W.char_ideal (p:=q) n))
    exact Nat.dvd_antisymm ((e q).mpr dvd_rfl) ((e p).mp dvd_rfl)
  intro P Q hP hQ h₁ h₂ he
  rcases over_product V.maximal W.maximal hP h₁ with rfl|rfl <;>
    rcases over_product V.maximal W.maximal hQ h₂ with rfl|rfl
  · rfl
  · exact (h he).elim
  · exact (h fun n ↦ (he n).symm).elim
  · rfl

end AtIdeal
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end
