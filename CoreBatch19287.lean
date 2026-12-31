import CoreBatch18159
import CoreBatch19274
import CoreBatch19280
import CoreBatch10277
import PencilSectionDeterminant
import PencilTwistedExact
import CoreBatch10707
import Mathlib.Topology.Algebra.Module.FiniteDimension


-- PencilSectionTrace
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

open Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace Jacobi
variable {J K E F L : Type u} [Fintype J] {m : ℕ} [NeZero m]
    [Field K] [Field E] [Field F] [Fintype F] [Field L]
    {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p] →+* L} (e : F ≃+* ZMod p)
    (j : K →+* L) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
    (r : F →+* E) (d : m ∣ Fintype.card F - 1)

/-- The split reduction of roots of unity uses the specified embedding
of the characteristic-zero field and reduction of p-adic integers. -/
def goodReduction (f : ℤ_[p] →+* L) : Prop :=
  ∀ y : Fˣ, ∃ z : ℤ_[p], j (ρ.symm (tag r d y)).val.val = f z ∧
    PadicInt.toZMod z = e ((y^((Fintype.card F - 1)/m))⁻¹).val

theorem tag_power (x : Fˣ) (k : ℕ) :
    tag r d (x^k : Fˣ) = tag r d x ^ k := _root_.map_pow (tagHom r d) x k

theorem model_power {ζ : K} (hz : IsPrimitiveRoot ζ m)
    {x : Fˣ} (hx : IsPrimitiveRoot x (Fintype.card F - 1))
    {t : Fˣ →* ℤ_[p]ˣ} (ht : Injective t) (hf : Injective f) :
    ∃ σ : rootsOfUnity m K ≃* rootsOfUnity m E,
      j (σ.symm (tag r d x)).val.val = f (t ((x^((Fintype.card F - 1)/m))⁻¹)).val := by
  let y := (x^((Fintype.card F - 1)/m))⁻¹
  have h := (IsPrimitiveRoot.coe_units_iff.mpr ((prime_part hx d).map_of_injective ht)).map_of_injective hf
  obtain ⟨i,_,hi⟩ := (hz.map_of_injective j.injective).eq_pow_of_pow_eq_one h.pow_eq_one
  rw [← _root_.map_pow] at hi
  have hu : IsPrimitiveRoot (ζ^i) m := by
    have h' : IsPrimitiveRoot (j (ζ^i)) m := hi.symm ▸ h
    constructor
    · apply j.injective
      rw [_root_.map_pow,h'.pow_eq_one,_root_.map_one]
    intro k hk
    exact h'.dvd_of_pow_eq_one k (by rw [← _root_.map_pow,hk,_root_.map_one])
  let u := Units.mk0 _ (hu.ne_zero (NeZero.ne m))
  have ht' := IsPrimitiveRoot.coe_units_iff.mpr
    (IsPrimitiveRoot.coe_submonoidClass_iff.mpr (tag_primitive hx r d))
  let k := Orientation.index ht' (tag r d x)
  have hk : (ζ^i)^k = ζ^i := by
    exact ((Orientation.match_pow ht' hu).mp ((Orientation.eval ht' _).trans (pow_one _).symm)).trans (pow_one _)
  refine ⟨(matchRoots ht' (IsPrimitiveRoot.coe_units_iff.mp hu : IsPrimitiveRoot u m)).symm,?_⟩
  change j ((ζ^i)^k) = _
  rw [hk,hi]

include e in
theorem choose_reduction {ζ : K} (hz : IsPrimitiveRoot ζ m) (hf : Injective f) :
    ∃ σ : rootsOfUnity m K ≃* rootsOfUnity m E, goodReduction e j σ r d f := by
  obtain ⟨x,hx,hg⟩ := generator F
  obtain ⟨t,ht,he⟩ := lift_units e
  obtain ⟨σ,hσ⟩ := model_power j r d hz hx ht hf
  refine ⟨σ,fun y ↦ ⟨(t ((y^((Fintype.card F - 1)/m))⁻¹)).val,?_,he _⟩⟩
  obtain ⟨k,rfl⟩ := hg y
  rw [tag_power,_root_.map_pow,Subgroup.coe_pow,Units.val_pow_eq_pow_val,_root_.map_pow,hσ]
  rw [← pow_mul,mul_comm k,pow_mul,← inv_pow _ k,_root_.map_pow,Units.val_pow_eq_pow_val,
    _root_.map_pow]

theorem inverse_value {x : L} (hx : x^m = 1) :
    (x⁻¹) ^ (-1 : ZMod m).val = x := by
  let a := (-1 : ZMod m).val
  have hd : m ∣ a+1 := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
    simp [a]
  have h' : (x⁻¹) ^ (a+1) = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul,inv_pow,hx,inv_one,one_pow]
  have hn : x ≠ 0 := by
    intro e
    rw [e,zero_pow (NeZero.ne m)] at hx
    exact zero_ne_one hx
  rw [pow_succ,← div_eq_mul_inv] at h'
  exact (div_eq_one_iff_eq hn).mp h'

theorem rotate_minus (h : goodReduction e j ρ r d f) :
    rotation f e (orbit r d (kappa j ρ)) (-1) := by
  have hp : Fintype.card F = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  have hd : m ∣ p-1 := hp ▸ d
  have hq : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have hr : 0 < (p-1)/m := Nat.div_pos (Nat.le_of_dvd hq hd) (NeZero.pos _)
  intro k hk hl x
  have h₀ : k*((p-1)/m) < p-1 :=
    (Nat.mul_lt_mul_of_pos_right hl hr).trans_eq (Nat.mul_div_cancel' hd)
  by_cases hx : x = 0
  · exact ⟨0,by rw [hx,MulChar.map_zero,map_zero],by rw [hx,map_zero,map_zero,zero_pow (by omega)]⟩
  let y := Units.mk0 x hx
  obtain ⟨z,hz,he⟩ := h y
  have hm : j (ρ.symm (tag r d y)).val.val ^ m = 1 := by
    rw [← map_pow,← Units.val_pow_eq_pow_val,(ρ.symm (tag r d y)).property,Units.val_one,map_one]
  have hβ : kappa j ρ (tag r d y) = (j (ρ.symm (tag r d y)).val.val)⁻¹ := by
    change j ((ρ.symm (tag r d y))⁻¹).val.val = _
    rw [Subgroup.coe_inv,Units.val_inv_eq_inv_val,map_inv₀]
  refine ⟨z^k,?_,?_⟩
  · change _ = orbit _ _ _ _ y.val
    rw [tag_character,Units.val_neg,Units.val_one,hβ,inverse_value hm,hz,map_pow]
  rw [map_pow,he]
  dsimp only [y]
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,map_inv₀,map_pow,← inv_pow,← pow_mul,
    hp,mul_comm _ k,inv_pow]
  have hx' : e x ≠ 0 := (map_ne_zero e).mpr hx
  change ((e x) ^ (k*((p-1)/m)))⁻¹ = _
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,Nat.sub_add_cancel h₀.le]
  simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (e x) hx'

end Jacobi
end BUFM.PoleProof
end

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

open Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace Jacobi
variable {J K E F L : Type u} [Fintype J] {m : ℕ} [NeZero m]
    [Field K] [Field E] [Field F] [Fintype F] [Field L]
    {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p] →+* L} (e : F ≃+* ZMod p)
    (j : K →+* L) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
    (r : F →+* E) (d : m ∣ Fintype.card F - 1)

theorem sum_neg (hj : Fintype.card J = m) (h₂ : 2 ≤ m) (s : Characters J m) :
    (∑ i, (((-1 : (ZMod m)ˣ)⁻¹).val * s.val i).val) =
      m*((Ground.index s).toNat+1) := by
  have hz : (∑ i, (-s.val i).val) + (∑ i, (s.val i).val) = m*m := by
    rw [← Finset.sum_add_distrib]
    have hu (i : J) : (-s.val i).val + (s.val i).val = m := by
      haveI : NeZero (s.val i) := ⟨s.prop.1 i⟩
      rw [ZMod.val_neg_of_ne_zero]
      exact Nat.sub_add_cancel (ZMod.val_lt _).le
    simp only [hu,Finset.sum_const,Finset.card_univ,hj,smul_eq_mul]
  have hq := Sand.poleDegree_spec hj s
  have he : (Ground.index s).toNat+1+(Sand.poleDegree hj s+1)=m := by omega
  rw [MirrorArithmetic.total_index hj] at hz
  simp only [inv_neg,inv_one,Units.val_neg,Units.val_one,neg_mul,one_mul]
  apply Nat.add_right_cancel (m := m*(Sand.poleDegree hj s+1))
  rw [← mul_add,he,hz]

theorem exact_closed [IsAlgClosed E] [IsAlgClosed L] [CharZero L]
    (h : goodReduction e j ρ r d f)
    (ho : Odd m) (hm : 1 < m) (hj : Fintype.card J = m) (s : Characters J m) :
    ∃ z : ℤ_[p]ˣ, scalar j ρ p s = (p:L)^(Ground.index s).toNat * f z.val := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (hj.symm ▸ NeZero.pos m)
  obtain ⟨ψ,hψ⟩ := exists_primitive F L
  have hβ := faithful j ρ
  have hu := rotate_minus e j ρ r d h
  have hp : Fintype.card F = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  obtain ⟨z,hz⟩ := hu.weight (orbit_distinct r d hβ) (hp ▸ d) hm ho hψ s.prop.1 (sum_neg hj hm s)
  have H := gauss_coeff r d _ hβ s.prop.1 s.prop.2 hψ (kappa_value j ρ s.val) (ambient m p)
  rw [hp,hj,ho.neg_one_pow, hz] at H
  change (p:L) * Fourier.coeff (fun g ↦ (middle p (change J ρ g) : L))
    (Diamond.value (label j s.val)) = _ at H
  have hc : (Fintype.card (J → rootsOfUnity m K) : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hp' : (p:L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨z,?_⟩
  rw [scalar,div_eq_iff hc]
  apply mul_left_cancel₀ hp'
  rw [H]
  ring

theorem scalar_extend {D : Type u} [Field D] (a : L →+* D) (s : Characters J m) (q : ℕ) :
    a (scalar j ρ q s) = scalar (a.comp j) ρ q s := by
  rw [scalar,scalar, map_div₀,map_natCast,Fourier.coeff,Fourier.coeff,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_mul,map_intCast]
  rfl

theorem exact_slope [IsAlgClosed E] [CharZero L]
    (h : goodReduction e j ρ r d f)
    (ho : Odd m) (hm : 1 < m) (hj : Fintype.card J = m) (s : Characters J m) :
    ∃ z : ℤ_[p]ˣ, scalar j ρ p s = (p:L)^(Ground.index s).toNat * f z.val := by
  let a := algebraMap L (AlgebraicClosure L)
  have h' : goodReduction e (a.comp j) ρ r d (a.comp f) := by
    intro y
    obtain ⟨z,hz,he⟩ := h y
    exact ⟨z,congrArg a hz,he⟩
  obtain ⟨z,hz⟩ := exact_closed e _ ρ r d h' ho hm hj s
  refine ⟨z,a.injective ?_⟩
  rw [scalar_extend,hz,map_mul,map_pow,map_natCast]
  rfl


end Jacobi
end BUFM.PoleProof
end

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

open Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
namespace Fourier
variable {G I E : Type u} [CommGroup G] [Fintype G] [Field E] [CharZero E]
    [Fintype I] [DecidableEq I]
    {c : I → G →* E} {A : G →* Matrix I I E}
    (hc : Injective c) (ha : ∀ g, A g = spectrumAt c g)
include hc ha in
theorem simple_diagonal {M : Matrix I I E} (hm : ∀ g, Commute M (A g))
    {t : G → E} (ht : ∀ g, (M * A g).trace = t g) :
    M = diagonal (fun i ↦ coeff t (c i) / Fintype.card G) := by
  have hz : (Fintype.card G : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := diagonal_average hc M
  have he (g : G) : spectrumAt c g * M * spectrumAt c g⁻¹ = M := by
    rw [← ha,← ha,← (hm g).eq,Matrix.mul_assoc,← _root_.map_mul,mul_inv_cancel,
      _root_.map_one,Matrix.mul_one]
  simp only [he,Finset.sum_const,Finset.card_univ] at h
  simp only [← ha,ht] at h
  ext i j
  have h' := congrArg (fun X : Matrix I I E ↦ X i j) h
  simp only [Matrix.sum_apply,Matrix.smul_apply,nsmul_eq_mul,smul_eq_mul,ha,spectrumAt,
    diagonal_apply] at h'
  rw [diagonal_apply]
  split
  · rename_i hij
    subst j
    rw [eq_div_iff hz,mul_comm]
    simpa only [ite_true,coeff] using h'
  rename_i hij
  simp only [if_neg hij,mul_zero,Finset.sum_const_zero] at h'
  exact (mul_eq_zero.mp h').resolve_left hz

end Fourier

end BUFM.PoleProof
end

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
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open AtCoefficient.PrimitiveDescent
open BUFM.PoleProof.Fermat Jacobi
variable {p m : ℕ} [Fact p.Prime] [NeZero m]
    {J K L : Type u} [Fintype J] [Field K] [Field L]
    (b : PrimeField.{u} p →+* L) (j : K →+* L) (hs : m ∣ p-1)
    {ζ : K} (hz : IsPrimitiveRoot ζ m)

abbrev residue (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ULift.{u} (ZMod p))

def viaIntegral (b : PrimeField.{u} p →+* L) :=
  b.comp ((AtCoefficient.PrimitiveDescent.down.{u} p).symm.toRingHom.comp (algebraMap ℤ_[p] ℚ_[p]))

def splitData (j : K →+* L) (b : PrimeField.{u} p →+* L)
    (ρ : rootsOfUnity m K ≃* rootsOfUnity m (residue.{u} p)) : Prop :=
  ∃ d : m ∣ Fintype.card (ULift.{u} (ZMod p))-1,
    goodReduction ULift.ringEquiv j ρ (algebraMap _ _) d (viaIntegral b)

include hz hs in
theorem splitData_exists : ∃ ρ : rootsOfUnity m K ≃* rootsOfUnity m (residue.{u} p),
    splitData j b ρ := by
  have hi : Injective (viaIntegral b) := b.injective.comp
    ((AtCoefficient.PrimitiveDescent.down.{u} p).symm.injective.comp (IsFractionRing.injective _ _))
  have hd : m ∣ Fintype.card (ULift.{u} (ZMod p))-1 := by
    rw [Fintype.card_ulift,ZMod.card]
    exact hs
  obtain ⟨ρ,hρ⟩ := Jacobi.choose_reduction
    (ULift.ringEquiv : ULift.{u} (ZMod p) ≃+* ZMod p) j (algebraMap _ (residue.{u} p)) hd hz hi
  exact ⟨ρ,hd,hρ⟩

def frobeniusAt (X : Matrix (Characters J m) (Characters J m) (PrimeField.{u} p)) : Prop :=
  let C := rep (Section.character b j hs (J:=J))
  (∀ g, Commute X (C g)) ∧
    ∃ ρ : rootsOfUnity m K ≃* rootsOfUnity m (residue.{u} p), splitData j b ρ ∧
      ∀ g, (X * C g).trace = (Fermat.middle p (Fermat.change J ρ g) : PrimeField.{u} p)

theorem characters_mapped (g : J → rootsOfUnity m K) :
    b.mapMatrix (rep (Section.character b j hs) g) =
      Fourier.spectrumAt (fun t : Characters J m ↦ Diamond.value (label j t.val)) g := by
  change (diagonal (fun t : Characters J m ↦ (Section.character b j hs t g).val)).map b = _
  ext i k
  by_cases h : i = k <;> simp [h,Fourier.spectrumAt,character_eq]

include hz in
theorem prescribed
    (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    {X : Matrix (Characters J m) (Characters J m) (PrimeField.{u} p)}
    (h : frobeniusAt b j hs X) :
    ∃ a : Characters J m → ℤ_[p]ˣ,
      X = diagonal (fun i ↦ rationalValue (a i) (Ground.index i)) := by
  haveI : CharZero L := charZero_of_injective_ringHom (b.comp (AtCoefficient.PrimitiveDescent.down.{u} p).symm.toRingHom).injective
  obtain ⟨hc,ρ,⟨d,hρ⟩,hX⟩ := h
  let A := rep (Section.character b j hs (J:=J))
  let C := b.mapMatrix.toMonoidHom.comp A
  have hχ : Injective (fun t : Characters J m ↦ Diamond.value (label j t.val)) := by
    intro s t e
    exact Characters.ext (label_injective j (anchor_primitive hz)
      (MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun e g)))
  have htr (g) : (b.mapMatrix X * C g).trace = (Fermat.middle p (Fermat.change J ρ g) : L) := by
    change (b.mapMatrix X * b.mapMatrix (A g)).trace = _
    rw [← _root_.map_mul,← Fourier.map_trace,hX,map_intCast]
  have hc' (g) : Commute (b.mapMatrix X) (C g) := (hc g).map b.mapMatrix
  have he : b.mapMatrix X = diagonal (fun i ↦ Jacobi.scalar j ρ p i) :=
    Fourier.simple_diagonal hχ (characters_mapped b j hs) hc' htr
  choose a ha using Jacobi.exact_slope ULift.ringEquiv j ρ (algebraMap _ _) d hρ ho hm hj
  refine ⟨a, Matrix.map_injective b.injective ?_⟩
  change b.mapMatrix X = (diagonal _).map b
  rw [he]
  ext i k
  by_cases h : i = k
  · subst k
    simp only [Matrix.diagonal_apply_eq,Matrix.map_apply,ha]
    change _ = b ((AtCoefficient.PrimitiveDescent.down p).symm
      (algebraMap ℤ_[p] ℚ_[p] (a i).val * (p:ℚ_[p])^(Ground.index i).toNat))
    rw [_root_.map_mul,_root_.map_mul,_root_.map_pow,_root_.map_pow,
      _root_.map_natCast,_root_.map_natCast,mul_comm]
    rfl
  simp [h]


end Section
end BUFM.PoleProof
end


end


-- PencilSectionBridge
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
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open TensorProduct
variable {K R D I : Type u} [Field K] [CommRing R] [Field D] [Fintype I] [DecidableEq I]
    {k : Type} [Field k] [Algebra k R] [Algebra K R] [Algebra K D]

variable {W : Type u} [Fintype W] [DecidableEq W]
    (e : I ≃ W) (M : Matrix I I R) (hu : IsUnit M.det)

def rect : Matrix W I R := M.submatrix e.symm id

def bridge (K : Type u) [Field K] [Algebra K R] (k : Type) [Field k] [Algebra k R] :
    (R ⊗[K] (I → K)) ≃ₗ[R] (R ⊗[k] (W → k)) :=
  (coord K R I).trans ((M.toLinearEquiv' (M.invertibleOfIsUnitDet hu)).trans
    ((LinearEquiv.funCongrLeft R R e.symm).trans (coord k R W).symm))

theorem rect_mulVec (x : I → R) :
    rect e M *ᵥ x = (M *ᵥ x) ∘ e.symm :=
  Matrix.submatrix_mulVec_equiv M x e.symm (Equiv.refl _)

theorem bridge_apply (x : R ⊗[K] (I → K)) :
    coord k R W (bridge e M hu K k x) = rect e M *ᵥ coord K R I x := by
  rw [bridge,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,rect_mulVec]
  rfl

theorem coord_unit (x : I → K) :
    coord K R I (1 ⊗ₜ[K] x) = (algebraMap K R) ∘ x := by
  funext i
  rw [coord_tmul,mul_one]
  rfl

theorem bridge_value (x : I → K) :
    coord k R W (value (bridge e M hu K k) x) =
      rect e M *ᵥ ((algebraMap K R) ∘ x) := by
  rw [value,bridge_apply,coord_unit]

theorem apply_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A : Matrix W I S) (x : I → S) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)

theorem coord_operate (σ : R →ₐ[k] R) (A : Matrix W W k) (x : R ⊗[k] (W → k)) :
    coord k R W (operate σ A.mulVecLin x) =
      A.map (algebraMap k R) *ᵥ (σ ∘ coord k R W x) := by
  induction x with
  | zero =>
    have h : σ ∘ (0 : W → R) = 0 := funext fun i ↦ _root_.map_zero _
    rw [map_zero,map_zero,h,mulVec_zero]
  | add x y hx hy =>
    have h : σ ∘ (coord k R W x + coord k R W y) =
        (σ ∘ coord k R W x) + (σ ∘ coord k R W y) := funext fun i ↦ _root_.map_add _ _ _
    rw [map_add,map_add,map_add,h,mulVec_add,hx,hy]
  | tmul a v =>
    have h : σ ∘ coord k R W (a ⊗ₜ[k] v) = σ a • (algebraMap k R ∘ v) := by
      funext i
      rw [Function.comp_apply,coord_tmul,_root_.map_mul,σ.commutes,Pi.smul_apply,smul_eq_mul,
        mul_comm,Function.comp_apply]
    rw [operate_tmul,mulVecLin_apply,h,mulVec_smul,← apply_map]
    funext i
    rw [coord_tmul,Pi.smul_apply,smul_eq_mul,mul_comm,Function.comp_apply]

theorem coord_baseChange (A : Matrix W W k) (x : R ⊗[k] (W → k)) :
    coord k R W (A.mulVecLin.baseChange R x) =
      A.map (algebraMap k R) *ᵥ coord k R W x := by
  have h : A.mulVecLin.baseChange R x = operate (AlgHom.id k R) A.mulVecLin x := by
    induction x with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul a v => rw [operate_tmul,LinearMap.baseChange_tmul];rfl
  rw [h,coord_operate]
  rfl

theorem bridge_fixed (σ : R →ₐ[k] R) (A : Matrix W W k)
    (hs : ∀ z, σ (algebraMap K R z) = algebraMap K R z)
    (ha : A.map (algebraMap k R) * (rect e M).map σ = rect e M) (x : I → K) :
    operate σ A.mulVecLin (value (bridge e M hu K k) x) = value (bridge e M hu K k) x := by
  apply (coord k R W).injective
  rw [coord_operate,bridge_value]
  have h : σ.toRingHom ∘ ((algebraMap K R) ∘ x) = (algebraMap K R) ∘ x :=
    funext fun i ↦ hs _
  rw [show (σ : R → R) = σ.toRingHom from rfl,apply_map,h,mulVec_mulVec]
  change (A.map _ * (rect e M).map σ) *ᵥ _ = _
  rw [ha]

theorem bridge_equivariant [Algebra k K]
    (hk : ∀ z, algebraMap K R (algebraMap k K z) = algebraMap k R z)
    (A : Matrix W W k) (B : Matrix I I k)
    (ha : A.map (algebraMap k R) * rect e M = rect e M * B.map (algebraMap k R))
    (x : I → K) : value (bridge e M hu K k) ((algebraMap k K).mapMatrix B *ᵥ x) =
      A.mulVecLin.baseChange R (value (bridge e M hu K k) x) := by
  apply (coord k R W).injective
  rw [coord_baseChange,bridge_value,bridge_value,apply_map,mulVec_mulVec,mulVec_mulVec,
    ha,RingHom.mapMatrix_apply,Matrix.map_map,show (algebraMap K R) ∘ (algebraMap k K) =
      algebraMap k R from funext hk]

theorem bridge_frobenius [Algebra k K]
    (hk : ∀ z, algebraMap K R (algebraMap k K z) = algebraMap k R z)
    (φ : R →ₐ[k] R) (σ : K → K)
    (hs : ∀ z, φ (algebraMap K R z) = algebraMap K R (σ z))
    (B : Matrix I I k) (hB : M.map φ = M * B.map (algebraMap k R))
    (x : I → K) :
    value (bridge e M hu K k) ((algebraMap k K).mapMatrix B *ᵥ (σ ∘ x)) =
      push φ (value (bridge e M hu K k) x) := by
  apply (coord k R W).injective
  have hc : ∀ y : R ⊗[k] (W → k), coord k R W (push φ y) = φ.toRingHom ∘ coord k R W y :=
    fun y ↦ funext (coord_push φ y)
  have hb : (rect e M).map φ.toRingHom = rect e M * B.map (algebraMap k R) := by
    change rect e (M.map φ) = _
    rw [hB]
    exact (submatrix_mul_equiv M (B.map (algebraMap k R)) e.symm (Equiv.refl I) id).symm
  rw [hc,bridge_value,bridge_value,apply_map,apply_map,hb,RingHom.mapMatrix_apply,
    Matrix.map_map,show (algebraMap K R) ∘ (algebraMap k K) =
      algebraMap k R from funext hk,mulVec_mulVec,
    show φ.toRingHom ∘ ((algebraMap K R) ∘ x) = (algebraMap K R) ∘ (σ ∘ x)
      from funext fun i ↦ hs _]

theorem bridge_over (i : R →ₐ[K] D) (x : D ⊗[K] (I → K)) :
    letI := scalarRing i k
    coord k D W (InvariantBasis.scalarExtension i (bridge e M hu K k) x) =
      (rect e M).map i *ᵥ coord K D I x := by
  letI := scalarRing i k
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,mulVec_add]
  | tmul a x =>
    have h : a ⊗ₜ[K] x = a • push i ((1:R) ⊗ₜ[K] x) := by
      rw [push,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,_root_.map_one,
        LinearMap.id_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    have ht : coord K D I (a ⊗ₜ[K] x) = a • (i.toRingHom ∘ coord K R I (1 ⊗ₜ[K] x)) := by
      funext r
      rw [coord_tmul,Pi.smul_apply,smul_eq_mul,Function.comp_apply,coord_tmul,mul_one,
        mul_comm]
      exact congrArg (a * ·) (i.commutes _).symm
    conv_lhs => rw [h]
    rw [map_smul,InvariantBasis.scalarExtension_push,map_smul,ht,mulVec_smul]
    congr 1
    rw [show (i : R → D) = i.toRingHom from rfl,← apply_map,← bridge_apply (k:=k) e M hu]
    exact funext (coord_push (overGround i k) _)

end Section
end BUFM.PoleProof
end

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
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open TensorProduct
variable {K R D I : Type u} [Field K] [CommRing R] [Field D] [Fintype I] [DecidableEq I]
    {k : Type} [Field k] [Algebra k R] [Algebra K R] [Algebra K D]

variable {L : Type u} [Field L] [Algebra K L] (j : L →ₐ[K] D) (T : Basis I L (I → L))

def grid : Matrix I I L := Matrix.of fun s r ↦ T r s

theorem grid_mulVec (x : I → L) : grid T *ᵥ x = T.equivFun.symm x := by
  funext r
  rw [Basis.equivFun_symm_apply,Finset.sum_apply,mulVec,dotProduct]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  exact mul_comm _ _

theorem grid_unit : IsUnit (grid T).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  rw [grid_mulVec,grid_mulVec] at h
  exact T.equivFun.symm.injective h

def tangent : (D ⊗[K] (I → K)) →ₗ[D] (I → D) :=
  (Matrix.mulVecLin ((grid T)⁻¹.map j)).comp (coord K D I).toLinearMap

theorem grid_tangent (x : D ⊗[K] (I → K)) :
    (grid T).map j *ᵥ tangent j T x = coord K D I x := by
  change (grid T).map j.toRingHom *ᵥ ((grid T)⁻¹.map j.toRingHom *ᵥ coord K D I x) = _
  rw [mulVec_mulVec,← Matrix.map_mul,Matrix.mul_nonsing_inv _ (grid_unit T),
    ← RingHom.mapMatrix_apply,_root_.map_one,one_mulVec]

theorem tangent_injective : Injective (tangent j T) := by
  intro x y h
  apply (coord K D I).injective
  rw [← grid_tangent j T x,← grid_tangent j T y,h]

theorem coord_natural (x : L ⊗[K] (I → K)) :
    coord K D I (push j x) = j ∘ Copies.vectors K L I x := by
  induction x with
  | zero => funext i;simp [push]
  | tmul b v =>
    funext i
    rw [push,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,LinearMap.id_apply,
      coord_tmul,Function.comp_apply,Copies.vectors_tmul,_root_.map_mul,j.commutes]
  | add x y hx hy =>
    unfold push at *
    rw [map_add,map_add,map_add,hx,hy]
    exact funext fun i ↦ (_root_.map_add _ _ _).symm

theorem tangent_push (x : L ⊗[K] (I → K)) :
    tangent j T (push j x) = j ∘ T.equivFun (Copies.vectors K L I x) := by
  change (grid T)⁻¹.map j.toRingHom *ᵥ coord K D I (push j x) = _
  rw [coord_natural]
  have he : (grid T)⁻¹ *ᵥ Copies.vectors K L I x = T.equivFun (Copies.vectors K L I x) := by
    apply T.equivFun.symm.injective
    rw [← grid_mulVec,mulVec_mulVec,Matrix.mul_nonsing_inv _ (grid_unit T),one_mulVec,
      LinearEquiv.symm_apply_apply]
  rw [← he]
  exact (funext (j.toRingHom.map_mulVec _ _)).symm

def gradedSteps (K : Type u) [Field K] [Algebra K L] (w : I → ℤ) (n : ℤ) :=
  Copies.fromCoordinates K ((levels w L n).comap T.equivFun.toLinearMap)

theorem tangent_expansion (x : D ⊗[K] (I → K)) :
    (∑ l, tangent j T x l • push j ((Copies.vectors K L I).symm (T l))) = x := by
  apply tangent_injective j T
  rw [map_sum]
  funext r
  rw [Finset.sum_apply,Finset.sum_eq_single r]
  · rw [map_smul,tangent_push,LinearEquiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul]
    simp [Basis.equivFun_apply]
  · intro i _ h
    rw [map_smul,tangent_push,LinearEquiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul]
    simp [Basis.equivFun_apply,h,Ne.symm h]
  exact fun h ↦ (h (mem_univ _)).elim

variable (O : Subring D) (t : D) (ht : t ≠ 0) (ht' : t ∈ O)
    {Λ : ℤ → Set D} (hΛ : ∀ a, Λ a = {x | t^(-a) * x ∈ O})
    (hL : ∀ z, j z ∈ O)

include ht ht' hΛ hL in
theorem graded_step (w : I → ℤ) (a : ℤ) (x : D ⊗[K] (I → K)) :
    x ∈ periodStep j Λ (gradedSteps T K w) a ↔
      ∀ i, t ^ (-(a - w i)) * tangent j T x i ∈ O := by
  constructor
  · intro hx i
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n,b,hb,v,hv,rfl⟩ := hy
      rw [map_smul,Pi.smul_apply,smul_eq_mul,tangent_push,Function.comp_apply]
      by_cases h : w i < n
      · have he : T.equivFun (Copies.vectors K L I v) i = 0 := hv i h
        rw [he,_root_.map_zero,mul_zero,mul_zero]
        exact O.zero_mem
      have h₀ : (w i - n).toNat = (w i - n : ℤ) := by omega
      have e : t ^ (-(a-w i)) = t ^ (-(a-n)) * t ^ (w i - n).toNat := by
        rw [← zpow_natCast,h₀,← zpow_add₀ ht]
        congr 1
        ring
      rw [e,mul_mul_mul_comm]
      rw [hΛ,Set.mem_setOf_eq] at hb
      exact O.mul_mem hb (O.mul_mem (O.pow_mem ht' _) (hL _))
    | zero => rw [map_zero,Pi.zero_apply,mul_zero];exact O.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add,Pi.add_apply,mul_add]
      exact O.add_mem hx hy
    | smul c x _ hx =>
      rw [← IsScalarTower.algebraMap_smul D c x,map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm,
        ← j.commutes]
      exact O.mul_mem (hL _) hx
  intro h
  rw [← tangent_expansion j T x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ?_
  refine ⟨w i,tangent j T x i,?_,(Copies.vectors K L I).symm (T i),?_,rfl⟩
  · rw [hΛ]
    exact h i
  intro l hl
  change T.equivFun (Copies.vectors K L I _) l = 0
  rw [LinearEquiv.apply_symm_apply]
  have hn : i ≠ l := by intro e; subst i;omega
  simp [Basis.equivFun_apply,hn,Ne.symm hn]

end Section
end BUFM.PoleProof
end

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
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open TensorProduct
variable {K R D I : Type u} [Field K] [CommRing R] [Field D] [Fintype I] [DecidableEq I]
    {k : Type} [Field k] [Algebra k R] [Algebra K R] [Algebra K D]

variable {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [Algebra K L]
    (e : I ≃ W) (M : Matrix I I R) (hu : IsUnit M.det)
    (i : R →ₐ[K] D) (j : L →ₐ[K] D) (T : Basis I L (I → L))
    (O : Subring D) (t : D) (ht : t ≠ 0) (ht' : t ∈ O)
    {Λ : ℤ → Set D} (hΛ : ∀ a, Λ a = {x | t^(-a) * x ∈ O})
    (hk : ∀ z, i (algebraMap k R z) ∈ O) (hL : ∀ z, j z ∈ O)
    (φ : R →+* R) (τ : I → Rˣ) (X : Matrix I I R) (w : I → ℤ)
    (hM : M.map φ = M * X)
    (hτ : (diagonal fun i ↦ (τ i).val).map φ = (diagonal fun i ↦ (τ i).val) * X)
    (hz : ∀ l, ∃ z : D, i (τ l).val = z * t ^ w l ∧ z ∈ O ∧ z⁻¹ ∈ O)
    (hfixed : ∀ a : R, φ a = a → i a ∈ O → (i a)⁻¹ ∈ O)
    (hlow : ∀ l r, (M.map i *ᵥ (j ∘ T l)) r ∈ Λ (w l))

include ht ht' hΛ hk hL hM hτ hz hfixed hlow in
theorem bridge_filtration (a : ℤ) (x : D ⊗[K] (I → K)) :
    letI := scalarRing i k
    x ∈ periodStep j Λ (gradedSteps T K w) a ↔
      Trivialization.step Λ a (InvariantBasis.scalarExtension i (bridge e M hu K k) x) := by
  letI := scalarRing i k
  have hn : integral O (normalized i.toRingHom M t w j.toRingHom (grid T)) := by
    apply normalized_integral
    intro r l
    have h := hlow l r
    rw [hΛ] at h
    exact h
  have hv := fun y ↦ normalized_test (x:=y) i.toRingHom φ τ M X t w j.toRingHom (grid T)
    ht hM hτ hu (grid_unit T).ne_zero hL hz hfixed hn
  rw [graded_step j T O t ht ht' hΛ hL,tensor_step O t (hΛ a) (l:=k) hk,
    bridge_over e M hu i,← normalized_filtration i.toRingHom M t w j.toRingHom (grid T) ht hv,
    hΛ]
  change (∀ l, _ * (M.map i *ᵥ ((grid T).map j *ᵥ tangent j T x)) l ∈ O) ↔
    ∀ l, _ * (rect e (M.map i) *ᵥ coord K D I x) l ∈ O
  rw [grid_tangent,rect_mulVec]
  exact e.symm.surjective.forall (p:=fun l ↦ t ^ (-a) * (M.map i *ᵥ coord K D I x) l ∈ O)

end Section
end BUFM.PoleProof
end


end


-- PencilTwistedImage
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
open MvPolynomial Module Finset 
namespace Sand
variable {J : Type u} [Fintype J] {K : Type v} [Field K] {m : ℕ} (x : K) (hm : Fintype.card J = m)
    (h₂ : 2 ≤ m) (hx : x^m ≠ 1)
set_option maxHeartbeats 640000

variable [NeZero m] [CharZero K] {P Q : MvPolynomial J K} {d q : ℕ}

def rationalize (m : ℕ) (x : K) : MvPolynomial J K →ₗ[K] rationalClasses J m x :=
  Finsupp.lift _ K _ fun a : J →₀ ℕ ↦
    if m ∣ a.degree then cycleMap m (a.degree / m) x (monomial a 1) else 0

theorem rationalize_pure (a : J →₀ ℕ) (c : K) :
    rationalize m x (monomial a c) =
      if m ∣ a.degree then cycleMap m (a.degree / m) x (monomial a c) else 0 := by
  change Finsupp.lift _ K _ _ (Finsupp.single a c) = _
  rw [Finsupp.lift_apply,Finsupp.sum_single_index (by simp)]
  by_cases h : m ∣ a.degree
  · rw [if_pos h,if_pos h,← map_smul,← map_smul,smul_eq_mul,mul_one]
  rw [if_neg h,if_neg h,smul_zero]

theorem rationalize_homogeneous (hp : P.IsHomogeneous d) :
    rationalize m x P = if m ∣ d then cycleMap m (d/m) x P else 0 := by
  rw [P.as_sum,map_sum]
  have he : ∀ a ∈ P.support, a.degree = d :=
    fun a ha ↦ of_not_not fun hn ↦ mem_support_iff.mp ha (hp.coeff_eq_zero hn)
  by_cases h : m ∣ d
  · rw [if_pos h,map_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [rationalize_pure,he a ha,if_pos h]
  rw [if_neg h]
  exact Finset.sum_eq_zero fun a ha ↦ by rw [rationalize_pure,he a ha,if_neg h]

theorem rationalize_degree (hp : P.IsHomogeneous (q*m)) :
    rationalize m x P = cycleMap m q x P := by
  rw [rationalize_homogeneous x hp,if_pos (dvd_mul_left m q),Nat.mul_div_cancel _ (NeZero.pos m)]

include hm h₂ in
theorem rationalize_relation (i : J) (hp : P.IsHomogeneous d) :
    rationalize m x (delta m x i P) = 0 := by
  rw [delta_apply,map_sub,sub_eq_zero]
  cases d with
  | zero =>
    have hd : P = C (coeff 0 P) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous J).mpr hp)
    have hh := (homogeneous_deriv i (homogeneous_dwork x hm)).mul hp
    rw [add_zero] at hh
    rw [rationalize_homogeneous x hh,if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
      hd,pderiv_C,map_zero]
  | succ d =>
    by_cases h : m ∣ d
    · obtain ⟨r,rfl⟩ := h
      rw [mul_comm] at hp
      rw [rationalize_degree x (derivative_numerator x hm i hp),
        rationalize_degree x (show (pderiv i P).IsHomogeneous (r*m) from homogeneous_deriv i hp)]
      exact cycle_relation x i hp
    have hh := (homogeneous_deriv i (homogeneous_dwork x hm)).mul hp
    rw [show (m-1)+d.succ = d+m by omega] at hh
    rw [rationalize_homogeneous x hh,if_neg (Nat.dvd_add_self_right.not.mpr h),
      rationalize_homogeneous x (homogeneous_deriv i hp),Nat.succ_sub_one,if_neg h]

include hm h₂ in
theorem rationalize_boundaries : boundaries J m x ≤ LinearMap.ker (rationalize m x) := by
  refine iSup_le fun i P hP ↦ ?_
  obtain ⟨P,rfl⟩ := hP
  rw [LinearMap.mem_ker]
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | monomial a c => exact rationalize_relation x hm h₂ i (isHomogeneous_monomial c rfl)

def toClass (x : K) (hm : Fintype.card J = m) (h₂ : 2 ≤ m) :
    twisted J m x →ₗ[K] rationalClasses J m x :=
  (boundaries J m x).liftQ (rationalize m x) (rationalize_boundaries x hm h₂)

theorem toClass_twist (hp : P.IsHomogeneous (q*m)) :
    toClass x hm h₂ (toTwist m x P) = cycleMap m q x P :=
  rationalize_degree x hp

include hm h₂ in
theorem projective_records {u : twisted J m x} (hu : u ∈ projective J m x) :
    ∃ a, (a,u) ∈ graph x hm h₂ := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨q,P,hp,rfl⟩ := h
    have h : (poleNumerator m q x P,poleCoefficient m q x P) ∈ graph x hm h₂ :=
      ⟨q,P,hp,rfl,rfl⟩
    have he := (graph x hm h₂).smul_mem (q.factorial:K) h
    have hn : (q.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
    rw [Prod.smul_mk,poleCoefficient,LinearMap.smul_apply,smul_inv_smul₀ hn] at he
    exact ⟨_,he⟩
  | zero => exact ⟨0,(graph x hm h₂).zero_mem⟩
  | add a b _ _ ha hb =>
    obtain ⟨a',ha⟩ := ha
    obtain ⟨b',hb⟩ := hb
    exact ⟨a'+b',(graph x hm h₂).add_mem ha hb⟩
  | smul c a _ ha =>
    obtain ⟨a',ha⟩ := ha
    exact ⟨c • a',(graph x hm h₂).smul_mem c ha⟩

theorem toClass_injective {u : twisted J m x} (hu : u ∈ projective J m x)
    (h : toClass x hm h₂ u = 0) : u = 0 := by
  obtain ⟨a,q,P,hp,_,e⟩ := projective_records x hm h₂ hu
  change poleCoefficient m q x P = u at e
  have hn : (q.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  rw [← e,poleCoefficient,LinearMap.smul_apply,map_smul,toClass_twist x hm h₂ hp,
    smul_eq_zero,or_iff_right (inv_ne_zero hn)] at h
  rw [← e,poleCoefficient,LinearMap.smul_apply,cycle_kernel x hm h₂ hp h,smul_zero]

section

variable [NeZero m] [CharZero K] {P Q : MvPolynomial J K} {d q : ℕ}
open BUFM.Singular.Central.Fourier
open BUFM.Dwork.Fermat BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces

def orderedForms (J : Type u) [Fintype J] (m : ℕ) (x : K) (D : ℕ → Prop) :
    Submodule K (rationalClasses J m x) :=
  Submodule.span K {y | ∃ q, D q ∧ ∃ P : MvPolynomial J K,
    P.IsHomogeneous (q*m) ∧ classMap m q x P = y}

abbrev forms (J : Type u) [Fintype J] (m : ℕ) (x : K) :=
  orderedForms J m x (fun _ ↦ True)

abbrev filteredForms (J : Type u) [Fintype J] (m : ℕ) (x : K) (d : ℕ) :=
  orderedForms J m x (· ≤ d)

theorem comparison_image (D : ℕ → Prop) :
    (Submodule.span K {y | ∃ q, D q ∧ ∃ P : MvPolynomial J K,
      P.IsHomogeneous (q*m) ∧ toTwist m x P = y}).map (toClass x hm h₂) =
      orderedForms J m x D := by
  rw [Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_,⟨q,hq,P,hp,rfl⟩,rfl⟩
    rw [toClass_twist x hm h₂ hp,cycleMap,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q,hq,P,hp,rfl⟩)
  rintro _ ⟨q,hq,P,hp,rfl⟩
  have hn : (q.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  apply Submodule.subset_span
  refine ⟨toTwist m x ((q.factorial:K)⁻¹ • P),⟨q,hq,_,?_,rfl⟩,?_⟩
  · rw [← C_mul']
    exact hp.C_mul _
  rw [map_smul,map_smul,toClass_twist x hm h₂ hp,cycleMap,LinearMap.smul_apply,inv_smul_smul₀ hn]

theorem comparison_all :
    (projective J m x).map (toClass x hm h₂) = forms J m x := by
  simpa only [true_and] using comparison_image x hm h₂ (fun _ ↦ True)

def toForms (x : K) (hm : Fintype.card J = m) (h₂ : 2 ≤ m) :
    projective J m x →ₗ[K] forms J m x :=
  (toClass x hm h₂).restrict (fun a h ↦ by
    rw [← comparison_all x hm h₂]
    exact ⟨a,h,rfl⟩)

def formsEquiv (x : K) (hm : Fintype.card J = m) (h₂ : 2 ≤ m) :
    projective J m x ≃ₗ[K] forms J m x :=
  LinearEquiv.ofBijective (toForms x hm h₂) (by
    constructor
    · intro a b h
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply toClass_injective x hm h₂ ((projective J m x).sub_mem a.prop b.prop)
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val h
    intro y
    have h : y.val ∈ (projective J m x).map (toClass x hm h₂) := by
      rw [comparison_all x hm h₂]
      exact y.prop
    obtain ⟨a,ha,h⟩ := h
    exact ⟨⟨a,ha⟩,Subtype.ext h⟩)

def formsBasis (x : K) (hm : Fintype.card J = m) (h₂ : 2 ≤ m) (hx : x^m ≠ 1) :
    Basis (Characters J m) K (forms J m x) :=
  (projectiveBasis x hm h₂ hx).map (formsEquiv x hm h₂)

theorem formsBasis_apply (z : Characters J m) :
    (formsBasis x hm h₂ hx z).val =
      cycleMap m (poleDegree hm z) x (purePower K (numerator z)) := by
  rw [formsBasis,Basis.map_apply,projectiveBasis_apply]
  exact toClass_twist x hm h₂ ((mem_homogeneousSubmodule _ _).mp
    (monomialClass K (term hm z)).prop)



end

end Sand
end BUFM.PoleProof
end


end


-- PencilRationalResidues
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
open MvPolynomial Module Finset 
namespace Sand
variable {J : Type u} [Fintype J] {K : Type v} [Field K] {m : ℕ} (x : K) (hm : Fintype.card J = m)
    (h₂ : 2 ≤ m) (hx : x^m ≠ 1)
set_option maxHeartbeats 640000

variable [NeZero m] [CharZero K] {q d : ℕ}
open BUFM.Singular.Central.Fourier
open BUFM.Dwork.Fermat BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces

def represent (m q : ℕ) (x : K) :
    homogeneousSubmodule J K (q*m) →ₗ[K] forms J m x :=
  (classMap m q x).restrict fun P hp ↦
    Submodule.subset_span ⟨q,trivial,P,(mem_homogeneousSubmodule _ _).mp hp,rfl⟩

theorem represent_val (P : homogeneousSubmodule J K (q*m)) :
    (represent m q x P).val = classMap m q x P.val := rfl

theorem represent_filtered (P : homogeneousSubmodule J K (q*m)) :
    (represent m q x P).val ∈ filteredForms J m x q :=
  Submodule.subset_span ⟨q,le_rfl,P.val,(mem_homogeneousSubmodule _ _).mp P.prop,rfl⟩

theorem represent_basis (z : Characters J m) : formsBasis x hm h₂ hx z =
    ((poleDegree hm z).factorial:K) • represent m _ x (monomialClass K (term hm z)) := by
  apply Subtype.ext
  rw [formsBasis_apply]
  rfl

theorem monomial_normal (z : Terms J m q) :
    polynomial x hm _ (monomialClass K z) = monomialClass K z := by
  apply Subtype.ext
  change normal m x (purePower K (numerator z.val)) = _
  rw [normal_pure,resolve_stable _ _ (jacobian_bound z.val)]
  rfl

def canonical (x : K) (hm : Fintype.card J = m) (q : ℕ) :
    homogeneousSubmodule J K (q*m) →ₗ[K] forms J m x :=
  (represent m q x).comp (polynomial x hm _)

theorem canonical_member (P : homogeneousSubmodule J K (q*m)) :
    (canonical x hm q P).val ∈ filteredForms J m x q :=
  represent_filtered x _

theorem canonical_basis (z : Characters J m) : formsBasis x hm h₂ hx z =
    ((poleDegree hm z).factorial:K) • canonical x hm _ (monomialClass K (term hm z)) := by
  rw [canonical,LinearMap.comp_apply,monomial_normal,← represent_basis x hm h₂ hx]

include hx in
theorem canonical_vanish {P : homogeneousSubmodule J K (q*m)}
    (hp : P.val ∈ gradient J m x) : canonical x hm q P = 0 := by
  have hc : IsUnit (m:K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hu := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hx))
  rw [canonical,LinearMap.comp_apply,(jacobian_kernel x hm hu hc P).mpr hp,map_zero]

include h₂ hx in
theorem canonical_span (S : Submodule K (forms J m x))
    (h : ∀ q ≤ m-2, ∀ P, canonical x hm q P ∈ S) : S = ⊤ := by
  have he : Submodule.span K (Set.range (formsBasis x hm h₂ hx)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    rw [canonical_basis x hm h₂ hx]
    exact S.smul_mem _ (h _ (poleDegree_spec hm z).1 _)
  exact top_unique ((formsBasis x hm h₂ hx).span_eq.ge.trans he)

end Sand
end BUFM.PoleProof
end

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
open MvPolynomial Module Finset 
namespace Sand
variable {J : Type u} [Fintype J] {K : Type v} [Field K] {m : ℕ} (x : K) (hm : Fintype.card J = m)
    (h₂ : 2 ≤ m) (hx : x^m ≠ 1)
set_option maxHeartbeats 640000

variable [NeZero m] [CharZero K] {q d : ℕ}

abbrev below (J : Type u) [Fintype J] (m : ℕ) (x : K) (q : ℕ) :=
  orderedForms J m x (· < q)

include hm h₂ hx in
theorem twist_lower (S : Submodule K (twisted J m x))
    (hl : ∀ r < q, ∀ P : MvPolynomial J K, P.IsHomogeneous (r*m) → toTwist m x P ∈ S)
    {P : MvPolynomial J K} (hp : P.IsHomogeneous (q*m)) :
    toTwist m x P - toTwist m x (normal m x P) ∈ S := by
  let D := toTwist (J:=J) m x - (toTwist m x).comp (normal m x)
  change P ∈ S.comap D
  refine span_homogeneous x hm hx _ _ ?_ ?_ P hp
  · intro a ha hs
    unfold D; rw [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.comp_apply,
      normal_monomial,resolve_stable _ _ hs,one_smul]
    have he : purePower K a = monomial a 1 := by
      rw [monomial_unit,one_smul]
    rw [he,sub_self]
    exact S.zero_mem
  intro a i ha
  unfold D; rw [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.comp_apply,
    normal_binomial,map_zero,sub_zero]
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul] at ha;omega)
  have he : (q-1)*m+1 = a.degree := by
    have hh : m ≤ q*m := by simpa using Nat.mul_le_mul_right m hq
    rw [Nat.sub_mul,one_mul];omega
  let Q := monomial a (1:K)
  have hd : Q.IsHomogeneous ((q-1)*m+1) := isHomogeneous_monomial _ he.symm
  have hd' : (pderiv i Q).IsHomogeneous ((q-1)*m) := homogeneous_deriv i hd
  have hr := hl (q-1) (by omega) _ hd'
  rw [← integration_by_parts x i,dwork_partial,mul_assoc,C_mul',
    mul_comm (binomial m x i),map_smul] at hr
  have hn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h₁ := S.smul_mem ((m:K)⁻¹) hr
  rw [inv_smul_smul₀ hn] at h₁
  exact h₁

include hm h₂ hx in
theorem polar_lower {P : MvPolynomial J K} (hp : P.IsHomogeneous (q*m)) :
    classMap m q x P - classMap m q x (normal m x P) ∈ below J m x q := by
  let S := below J m x q
  have hl : ∀ r < q, ∀ A : MvPolynomial J K, A.IsHomogeneous (r*m) →
      toTwist m x A ∈ S.comap (toClass x hm h₂) := by
    intro r hr A hA
    rw [Submodule.mem_comap,toClass_twist _ _ _ hA,cycleMap,LinearMap.smul_apply]
    exact S.smul_mem _ (Submodule.subset_span ⟨r,hr,A,hA,rfl⟩)
  have h := twist_lower x hm h₂ hx _ hl hp
  have hh : (normal m x P).IsHomogeneous (q*m) :=
    (mem_homogeneousSubmodule _ _).mp
      (normal_degree x hm ⟨P,(mem_homogeneousSubmodule _ _).mpr hp⟩)
  rw [Submodule.mem_comap,map_sub,toClass_twist x hm h₂ hp,toClass_twist x hm h₂ hh,
    cycleMap,LinearMap.smul_apply,LinearMap.smul_apply,← smul_sub] at h
  have hn : (q.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  have h' := S.smul_mem ((q.factorial:K)⁻¹) h
  rwa [inv_smul_smul₀ hn] at h'

def lowerPart (J : Type u) [Fintype J] (m : ℕ) (x : K) (q : ℕ) :
    Submodule K (filteredForms J m x q) :=
  (below J m x q).comap (filteredForms J m x q).subtype

abbrev gradedForms (J : Type u) [Fintype J] (m : ℕ) (x : K) (q : ℕ) :=
  (filteredForms J m x q) ⧸ lowerPart J m x q

def symbol (m q : ℕ) (x : K) :
    homogeneousSubmodule J K (q*m) →ₗ[K] gradedForms J m x q :=
  (lowerPart J m x q).mkQ.comp
   ((classMap m q x).restrict fun P hp ↦ Submodule.subset_span
     ⟨q,le_rfl,P,(mem_homogeneousSubmodule _ _).mp hp,rfl⟩)

include hm h₂ hx in
theorem symbol_vanish {P : homogeneousSubmodule J K (q*m)}
    (hp : P.val ∈ gradient J m x) : symbol m q x P = 0 := by
  have hc : IsUnit (m:K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hu := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hx))
  have he : normal m x P.val = 0 := congrArg Subtype.val ((jacobian_kernel x hm hu hc P).mpr hp)
  have h := polar_lower x hm h₂ hx ((mem_homogeneousSubmodule _ _).mp P.prop)
  rw [he,map_zero,sub_zero] at h
  rw [symbol,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact h

theorem represent_modulo {y : rationalClasses J m x} (h : y ∈ filteredForms J m x q) :
    ∃ P : homogeneousSubmodule J K (q*m), y - classMap m q x P.val ∈ below J m x q := by
  let S := below J m x q
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨r,hr,P,hP,rfl⟩ := h
    rcases hr.eq_or_lt with he|hl
    · subst r
      refine ⟨⟨P,(mem_homogeneousSubmodule _ _).mpr hP⟩,?_⟩
      rw [sub_self]
      exact S.zero_mem
    refine ⟨0,?_⟩
    rw [Submodule.coe_zero,map_zero,sub_zero]
    exact Submodule.subset_span ⟨r,hl,P,hP,rfl⟩
  | zero =>
    refine ⟨0,?_⟩
    rw [Submodule.coe_zero,map_zero,sub_self]
    exact S.zero_mem
  | add a b _ _ ha hb =>
    obtain ⟨P,hP⟩ := ha
    obtain ⟨Q,hQ⟩ := hb
    refine ⟨P+Q,?_⟩
    rw [Submodule.coe_add,map_add,add_sub_add_comm]
    exact S.add_mem hP hQ
  | smul c a _ ha =>
    obtain ⟨P,hP⟩ := ha
    refine ⟨c • P,?_⟩
    rw [Submodule.coe_smul_of_tower,map_smul,← smul_sub]
    exact S.smul_mem c hP

theorem symbol_onto : Surjective (symbol (J:=J) m q x) := by
  intro y
  obtain ⟨z,rfl⟩ := (lowerPart J m x q).mkQ_surjective y
  obtain ⟨P,hP⟩ := represent_modulo x z.prop
  refine ⟨P,Eq.symm ?_⟩
  rw [symbol,LinearMap.comp_apply,← sub_eq_zero,← map_sub,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact hP

end Sand
end BUFM.PoleProof
end



end


-- PencilRationalMark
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
open MvPolynomial Module Finset 
namespace Sand
variable {J : Type u} [Fintype J] {K : Type u} [Field K] {m : ℕ} (x : K) (hm : Fintype.card J = m)
    (h₂ : 2 ≤ m) (hx : x^m ≠ 1)
set_option maxHeartbeats 1300000

open Matrix BUFM.Singular.Central.Fourier
variable [NeZero m] [CharZero K]
variable {W E : Type u} [Field E] [Algebra K E]
    (T : forms J m x ≃ₗ[K] (W → K))
    (V : ∀ q, gradedForms J m x q →ₗ[K] (W → E))

def direct (q : ℕ) : homogeneousSubmodule J K (q*m) →ₗ[K] (W → K) :=
  T.toLinearMap.comp (canonical x hm q)

def gradedLift (q : ℕ) : homogeneousSubmodule J K (q*m) →ₗ[K] (W → E) :=
  (V q).comp (symbol m q x)

include hx in
theorem direct_descends : Descends x (direct x hm T) := by
  intro q _ P hP
  rw [direct,LinearMap.comp_apply,canonical_vanish x hm hx hP,map_zero]

include h₂ hx in
theorem direct_spans : Spans (direct x hm T) := by
  intro S h
  have he := canonical_span x hm h₂ hx (S.comap T.toLinearMap) h
  apply top_unique
  intro y _
  obtain ⟨z,rfl⟩ := T.surjective y
  exact show z ∈ S.comap T.toLinearMap from by rw [he]; exact Submodule.mem_top

include h₂ hx hm in
theorem graded_descends : Descends x (gradedLift x V) := by
  intro q _ P hP
  rw [gradedLift,LinearMap.comp_apply,symbol_vanish x hm h₂ hx hP,map_zero]

def spansGraded : Prop :=
  ∀ S : Submodule E (W → E), (∀ q ≤ m-2, ∀ y, V q y ∈ S) → S = ⊤

theorem graded_spans (h : spansGraded x V) : Spans (gradedLift x V) := by
  intro S hs
  refine h S (fun q hq y ↦ ?_)
  obtain ⟨P,rfl⟩ := symbol_onto x y
  exact hs q hq P

variable {N : Type u} [Field N] (j : N →+* K)
    (a : J → rootsOfUnity m N) (ha : ∏ i, a i = 1)

include ha in
theorem direct_natural [Fintype W] (M : Matrix W W K)
    (h : ∀ q ≤ m-2, ∀ P Q,
       (Q : homogeneousSubmodule J K (q*m)).val =
         Residue.substitute (scaleAt j a) (P : homogeneousSubmodule J K (q*m)).val →
       M *ᵥ T (represent m q x P) = T (represent m q x Q))
    (q : ℕ) (hq : q ≤ m-2) (P Q : homogeneousSubmodule J K (q*m))
    (he : Q.val = Residue.substitute (scaleAt j a) P.val) :
    M *ᵥ direct x hm T q P = direct x hm T q Q := by
  apply h q hq (polynomial x hm _ P) (polynomial x hm _ Q)
  change normal m x Q.val = Residue.substitute _ (normal m x P.val)
  have ha' (i) : (scaleAt j a i)^m = 1 := by
    rw [scaleAt,← map_pow,show (a i).val.val ^ m = 1 from
      congrArg Units.val ((a i).prop : (a i).val ^ m = 1),map_one]
  rw [scale_normal _ _ ha' (scale_product j a ha),he]

theorem direct_filtration (L : ℕ → (W → K) → Prop)
    (h : ∀ q ≤ m-2, ∀ P, L q (T (represent m q x P)))
    (q : ℕ) (hq : q ≤ m-2) (P : homogeneousSubmodule J K (q*m)) :
    L q (direct x hm T q P) :=
  h q hq (polynomial x hm _ P)

end Sand
end BUFM.PoleProof
end

end


-- PencilTaylorCentral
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

def central (K : Type v) [Field K] [CharZero K] (hc : Fintype.card J = m) (h₂ : 2 ≤ m) :
    MvPolynomial J K →ₗ[K] (Characters J m → K) :=
  scan 0 hc h₂ (by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one)

theorem central_add (a : J →₀ ℕ) (i : J) :
    central K hc h₂ (monomial (a+Finsupp.single i m) 1) =
      (((a i:K)+1)/m) • central K hc h₂ (monomial a 1) := by
  let b := a+Finsupp.single i 1
  let P := monomial b (1:K)
  have hb : b + Finsupp.single i (m-1) = a + Finsupp.single i m := by
    unfold b
    rw [add_assoc,← Finsupp.single_add, Nat.add_sub_of_le (NeZero.pos m)]
  have hd : pderiv i P = ((a i:K)+1) • monomial a 1 := by
    rw [show P = monomial b (1:K) from rfl,pderiv_monomial,one_mul,show b = a+Finsupp.single i 1 from rfl,add_tsub_cancel_right,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one,←map_smul,smul_eq_mul,mul_one]
  have he : pderiv i (dwork J m (0:K)) * P = (m:K) • monomial (a+Finsupp.single i m) 1 := by
    rw [dwork_partial, Sand.binomial,zero_smul,sub_zero,mul_assoc,
      mul_comm _ P, show P = monomial b (1:K) from rfl,monomial_mul,hb,mul_one,C_mul']
  have h := congrArg (scanTwist (0:K) hc h₂ (by rw [zero_pow (NeZero.ne m)];exact zero_ne_one))
    (integration_by_parts (m:=m) 0 i P)
  rw [hd,he] at h
  change central K hc h₂ ((m:K) • _) = central K hc h₂ (((a i:K)+1) • _) at h
  rw [map_smul,map_smul] at h
  have h₀ : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [div_eq_inv_mul,MulAction.mul_smul,← h,inv_smul_smul₀ h₀]

def addAll (s : Finset J) (n : ℕ) : J →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i n

theorem addAll_apply (s : Finset J) (n : ℕ) (i : J) :
    addAll s n i = if i ∈ s then n else 0 := by
  simp [addAll,Finsupp.sum_apply,Finsupp.single_apply]

theorem central_step (a : J →₀ ℕ) (s : Finset J) :
    central K hc h₂ (monomial (a+addAll s m) 1) =
      (∏ i ∈ s, ((a i:K)+1)/m) • central K hc h₂ (monomial a 1) := by
  induction s using Finset.induction_on with
  | empty => simp [addAll]
  | @insert i s hi ih =>
    have e : a+addAll (insert i s) m = (a+addAll s m) + Finsupp.single i m := by
      rw [addAll,sum_insert hi,add_comm (Finsupp.single i m),←add_assoc];rfl
    rw [e,central_add,ih,Finsupp.add_apply,addAll_apply,if_neg hi,add_zero,prod_insert hi,
      MulAction.mul_smul]

def product (J : Type u) [Fintype J] (K : Type v) [Field K] :=
  ∏ j : J, (X j : MvPolynomial J K)

theorem product_power (n : ℕ) : (product J K)^n =
    monomial (addAll univ n) 1 := by
  rw [product,← Finset.prod_pow]
  simp_rw [X_pow_eq_monomial]
  rw [addAll,monomial_sum_index,map_one,one_mul]

theorem central_successor (a : J →₀ ℕ) (r : ℕ) :
    central K hc h₂ (product J K ^ (r+m) * monomial a 1) =
      (∏ i, ((a i:K)+r+1)/m) • central K hc h₂ (product J K ^ r * monomial a 1) := by
  have he : addAll (univ : Finset J) (r+m) = addAll univ r + addAll univ m := by
    ext i
    simp [addAll_apply]
  rw [product_power,product_power,monomial_mul,monomial_mul,mul_one,
    he,add_right_comm (addAll univ r),central_step]
  simp only [Finsupp.add_apply,addAll_apply,Finset.mem_univ,if_true,Nat.cast_add,add_comm (r:K)]

theorem central_product (a : J →₀ ℕ) (k r : ℕ) :
    central K hc h₂ (product J K ^ (m*k+r) * monomial a 1) =
      (∏ i, rising (((a i+r+1 : ℕ):K)/m) k) •
        central K hc h₂ (product J K ^ r * monomial a 1) := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [Nat.mul_succ,add_right_comm (m*k),central_successor,ih,← MulAction.mul_smul,
      ←Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [rising_succ]
    congr 1
    have h₀ : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    push_cast
    field_simp
    ring

def terms (hc : Fintype.card J = m) (h₂ : 2 ≤ m) (x : K)
    (P : MvPolynomial J K) (z : Characters J m) (n : ℕ) : K :=
  ((m*x)^n / (n.factorial:K)) * central K hc h₂ (product J K ^ n * P) z

theorem terms_constant (x : K) (P : MvPolynomial J K) (z : Characters J m) :
    terms hc h₂ x P z 0 = central K hc h₂ P z := by simp [terms]

theorem terms_add (x : K) (P Q : MvPolynomial J K) (z : Characters J m) (n : ℕ) :
    terms hc h₂ x (P+Q) z n = terms hc h₂ x P z n + terms hc h₂ x Q z n := by
  rw [terms,mul_add,map_add,Pi.add_apply,mul_add];rfl

theorem terms_smul (x : K) (c : K) (P : MvPolynomial J K) (z : Characters J m) (n : ℕ) :
    terms hc h₂ x (c • P) z n = c * terms hc h₂ x P z n := by
  rw [terms,mul_smul_comm,map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm];rfl

theorem terms_sub (x : K) (P Q : MvPolynomial J K) (z : Characters J m) (n : ℕ) :
    terms hc h₂ x (P-Q) z n = terms hc h₂ x P z n - terms hc h₂ x Q z n := by
  rw [terms,mul_sub,map_sub,Pi.sub_apply,mul_sub];rfl

theorem terms_translate {K : Type w} [NormedField K] [CharZero K] (x : K) (P : MvPolynomial J K) (z : Characters J m) (j k : ℕ) :
    binomial (terms hc h₂ x P z) (j,k) =
      ((-(m*x))^j / (j.factorial:K)) * terms hc h₂ x (product J K ^ j * P) z k := by
  have he : (((j+k).choose j):K) * (j.factorial:K) * (k.factorial:K) = ((j+k).factorial:K) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hj : (j.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hk : (k.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hjk : ((j+k).factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [binomial,terms]
  rw [pow_add,pow_add,mul_assoc (product J K ^ j),mul_left_comm (product J K ^ j)
    (product J K ^ k),neg_eq_neg_one_mul,mul_pow]
  field_simp
  rw [←he]
  ring

variable {p : ℕ} [Fact p.Prime] {E : Type v} [NormedField E] [CharZero E]
    [hn : NormedAlgebra ℚ_[p] E]
    (hp : ¬p ∣ m)
include hn hp in
theorem center_bound (a : J →₀ ℕ) (r k : ℕ) (z : Characters J m) :
    ‖central E hc h₂ (product J E ^ (m*k+r) * monomial a 1) z‖ ≤
      ‖(k.factorial:E)‖ ^ m * ‖central E hc h₂ (product J E ^ r * monomial a 1) z‖ := by
  rw [central_product,Pi.smul_apply,smul_eq_mul,norm_mul,norm_prod]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h := Finset.prod_le_prod (s:=univ)
    (fun i _ ↦ norm_nonneg _) (fun i _ ↦ norm_rising (E:=E) hp (a i+r+1) k)
  simpa only [Finset.prod_const,card_univ,hc] using h

include hn hp in
theorem term_bound (x : E) (a : J →₀ ℕ) (z : Characters J m) (n : ℕ) :
    ‖terms hc h₂ x (monomial a 1) z n‖ ≤
      (∑ r ∈ range m, ‖central E hc h₂ (product J E ^ r * monomial a 1) z‖) * major m ‖x‖ n := by
  let d := n / m
  let r := n % m
  have hr : r < m := Nat.mod_lt n (NeZero.pos _)
  have he : m*d+r = n := Nat.div_add_mod n m
  have h := center_bound hc h₂ hp a r d z (E:=E)
  have hn' := norm_ratio (p:=p) (E:=E) (NeZero.pos m) hr d
  rw [he] at h hn'
  let C := ∑ r ∈ range m, ‖central E hc h₂ (product J E ^ r * monomial a 1) z‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have h' : ‖central E hc h₂ (product J E ^ n * monomial a 1) z‖ ≤ ‖(d.factorial:E)‖ ^ m * C :=
    h.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ ↦ norm_nonneg (central E hc h₂ (product J E ^ i * monomial a 1) z)) (Finset.mem_range.mpr hr)) (by positivity))
  rw [terms,norm_mul,norm_div,norm_pow,major]
  have h₀ : ‖(m:E) * x‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_number (p:=p) _)
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₀ n)
    (norm_nonneg _)) h' (norm_nonneg _) (by positivity)) ?_
  have h'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn' (pow_nonneg (norm_nonneg x) n)) hC
  exact le_trans (le_of_eq (by ring)) h''

include hn hp in
theorem geometric_bound (x : E) (P : MvPolynomial J E) (z : Characters J m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n, ‖terms hc h₂ x P z n‖ ≤ c * major m ‖x‖ n := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    refine ⟨‖c‖ * ∑ r ∈ range m, ‖central E hc h₂ (product J E ^ r * monomial a 1) z‖,
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)),fun n ↦ ?_⟩
    rw [show monomial a c = c • monomial a 1 by rw [←map_smul,smul_eq_mul,mul_one],
      terms_smul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (term_bound hc h₂ hp x a z n) (norm_nonneg _)
  | add P Q hp hq =>
    obtain ⟨c,hc',hP⟩ := hp
    obtain ⟨d,hd,hQ⟩ := hq
    refine ⟨c+d,add_nonneg hc' hd,fun n ↦ ?_⟩
    rw [terms_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hP n) (hQ n))

variable [CompleteSpace E] {x : E} (hx : ‖x‖ < 1)

include hn hp hx in
theorem converges (P : MvPolynomial J E) (z : Characters J m) :
    Summable (terms hc h₂ x P z) := by
  obtain ⟨c,_,hP⟩ := geometric_bound hc h₂ hp x P z
  exact Summable.of_norm_bounded _ ((major_summable m (norm_nonneg x) hx).mul_left c) hP

include hn hp hx in
theorem inverse_series (P : MvPolynomial J E) (z : Characters J m) :
    HasSum (fun j : ℕ ↦ ((-(m*x))^j / (j.factorial:E)) *
      (∑' k, terms hc h₂ x (product J E ^ j * P) z k)) (central E hc h₂ P z) := by
  obtain ⟨c,hc',hP⟩ := geometric_bound hc h₂ hp x P z
  have hd := double_summable (p:=p) m (norm_nonneg x) hx hc' hP
  have he := double_cancel (p:=p) m (norm_nonneg x) hx hc' hP
  rw [terms_constant] at he
  have h := hd.prod.hasSum
  rw [he] at h
  simp_rw [terms_translate,tsum_mul_left] at h
  exact h

include hn in
def transfer (hp : ¬p ∣ m) (hx : ‖x‖ < 1)
    (hc : Fintype.card J = m) (h₂ : 2 ≤ m) :
    MvPolynomial J E →ₗ[E] (Characters J m → E) where
  toFun P z := ∑' k, terms hc h₂ x P z k
  map_add' P Q := by
    funext z
    simp only [terms_add,Pi.add_apply]
    exact (converges hc h₂ hp hx P z).tsum_add (converges hc h₂ hp hx Q z)
  map_smul' c P := by
    funext z
    simp only [terms_smul,Pi.smul_apply,tsum_mul_left,RingHom.id_apply,smul_eq_mul]



theorem central_delta (i : J) (P : MvPolynomial J K) :
    central K hc h₂ (delta m 0 i P) = 0 := by
  apply scan_boundaries
  exact (le_iSup (fun j : J ↦ LinearMap.range (delta m (0:K) j)) i :
    _ ≤ boundaries J m (0:K)) ⟨P,rfl⟩

theorem delta_family (x : K) (i : J) (P : MvPolynomial J K) :
    delta m x i P = delta m 0 i P - (m*x) • (pderiv i (product J K) * P) := by
  rw [delta_apply,delta_apply,dwork,dwork,mul_zero,map_zero,zero_mul,sub_zero,
    map_sub,pderiv_C_mul,←C_mul',product]
  ring

theorem delta_step (n : ℕ) (i : J) (P : MvPolynomial J K) :
    central K hc h₂ (product J K ^ (n+1) * delta m 0 i P) =
      ((n+1:ℕ):K) • central K hc h₂ (product J K ^ n * (pderiv i (product J K) * P)) := by
  have he : product J K ^ (n+1) * delta m 0 i P =
      delta m 0 i (product J K ^ (n+1) * P) +
        ((n+1:ℕ):K) • (product J K ^ n * (pderiv i (product J K) * P)) := by
    rw [delta_apply,delta_apply,pderiv_mul,pderiv_pow,Nat.add_sub_cancel,
      ← C_mul',map_natCast]
    ring
  rw [he,map_add,central_delta,zero_add,map_smul]

theorem terms_step (x : K) (z : Characters J m) (n : ℕ) (i : J) (P : MvPolynomial J K) :
    terms hc h₂ x (delta m 0 i P) z (n+1) =
      (m*x) * terms hc h₂ x (pderiv i (product J K) * P) z n := by
  rw [terms,terms,delta_step,Pi.smul_apply,smul_eq_mul,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  have h₀ : ((n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.cast_add,Nat.cast_one] at h₀
  have hf : (n.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp
  ring

theorem transfer_delta (i : J) (P : MvPolynomial J E) :
    transfer hp hx hc h₂ (delta m x i P) = 0 := by
  rw [delta_family,map_sub,map_smul,sub_eq_zero]
  funext z
  change (∑' n, terms hc h₂ x (delta m 0 i P) z n) =
    (m*x) * ∑' n, terms hc h₂ x (pderiv i (product J E) * P) z n
  rw [(converges hc h₂ hp hx _ _).tsum_eq_zero_add,terms_constant,central_delta,Pi.zero_apply,zero_add]
  simp_rw [terms_step,tsum_mul_left]

theorem transfer_boundaries :
    boundaries J m x ≤ LinearMap.ker (transfer hp hx hc h₂) := by
  refine iSup_le fun i P hP ↦ ?_
  obtain ⟨P,rfl⟩ := hP
  exact transfer_delta hc h₂ hp hx i P

def transport (hp : ¬p ∣ m) (hx : ‖x‖ < 1)
    (hc : Fintype.card J = m) (h₂ : 2 ≤ m) :
    twisted J m x →ₗ[E] (Characters J m → E) :=
  (boundaries J m x).liftQ (transfer hp hx hc h₂) (transfer_boundaries hc h₂ hp hx)

theorem transport_apply (P : MvPolynomial J E) :
    transport hp hx hc h₂ (toTwist m x P) = transfer hp hx hc h₂ P := rfl


section Onto
variable {F : Type v} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    [hnF : NormedAlgebra ℚ_[p] F] {u : F} (hu : ‖u‖ < 1)

include hc in
theorem product_homogeneous : (product J K).IsHomogeneous m := by
  simpa only [Finset.sum_const,card_univ,hc,smul_eq_mul,mul_one] using
    IsHomogeneous.prod (univ : Finset J) (fun j ↦ X j : J → MvPolynomial J K)
      (fun _ ↦ 1) (fun i _ ↦ isHomogeneous_X K i)

theorem centered_mem (P : MvPolynomial J F) {q : ℕ} (hP : P.IsHomogeneous (q*m))
    (S : Submodule F (Characters J m → F))
    (hS : ∀ v ∈ projective J m u, transport hp hu hc h₂ v ∈ S) :
    central F hc h₂ P ∈ S := by
  let f (n : ℕ) := ((-(m*u))^n / (n.factorial:F)) • transfer hp hu hc h₂ (product J F ^ n * P)
  have hf : HasSum f (central F hc h₂ P) := by
    rw [HasSum,tendsto_pi_nhds]
    intro z
    simp only [sum_apply,f,Pi.smul_apply,smul_eq_mul]
    exact inverse_series hc h₂ hp hu P z
  refine S.closed_of_finiteDimensional.mem_of_tendsto hf (Filter.Eventually.of_forall ?_)
  intro s
  refine S.sum_mem fun n _ ↦ S.smul_mem _ ?_
  apply hS (toTwist m u (product J F ^ n * P))
  apply Submodule.subset_span
  refine ⟨n+q,_,?_,rfl⟩
  rw [add_mul,mul_comm n m]
  exact ((product_homogeneous hc).pow n).mul hP

def motion (hp : ¬p ∣ m) (hu : ‖u‖ < 1) (hc : Fintype.card J = m) (h₂ : 2 ≤ m) :
    projective J m u →ₗ[F] (Characters J m → F) :=
  (transport hp hu hc h₂).comp (projective J m u).subtype

theorem onto : Surjective (motion hp hu hc h₂) := by
  let S := LinearMap.range (motion hp hu hc h₂)
  rw [← LinearMap.range_eq_top]
  apply top_unique
  have hs (v) (hv : v ∈ projective J m u) : transport hp hu hc h₂ v ∈ S :=
    ⟨⟨v,hv⟩,rfl⟩
  have hh (z : Characters J m) : Pi.single z (1:F) ∈ S := by
    have he : central F hc h₂ (purePower F (numerator z)) = Pi.single z 1 :=
      scan_monomial (0:F) hc h₂ (by rw [zero_pow (NeZero.ne m)];exact zero_ne_one) z
    rw [← he]
    exact centered_mem hc h₂ hp hu _ (q:=poleDegree hc z)
      ((mem_homogeneousSubmodule _ _).mp (monomialClass F (Sand.term hc z)).prop) S hs
  intro y _
  rw [← (Pi.basisFun F _).sum_repr y]
  exact S.sum_mem fun z _ ↦ S.smul_mem _ (by rw [Pi.basisFun_apply]; exact hh z)

include hu in
theorem smooth : u^m ≠ 1 := by
  intro h
  have H := pow_lt_one₀ (norm_nonneg u) hu (NeZero.ne m)
  rw [←norm_pow,h,norm_one] at H
  exact lt_irrefl _ H

def isom (hp : ¬p ∣ m) (hu : ‖u‖ < 1) (hc : Fintype.card J = m) (h₂ : 2 ≤ m) :
    forms J m u ≃ₗ[F] (Characters J m → F) :=
  (formsEquiv u hc h₂).symm.trans (LinearEquiv.ofBijective (motion hp hu hc h₂) (by
    let b := projectiveBasis u hc h₂ (smooth hu)
    haveI : FiniteDimensional F (projective J m u) := Module.Finite.of_basis b
    have hd : finrank F (projective J m u) = finrank F (Characters J m → F) := by
      rw [finrank_eq_card_basis b,finrank_pi]
    have h := onto hc h₂ hp hu
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr h, h⟩))

theorem isom_apply {q : ℕ} (P : homogeneousSubmodule J F (q*m)) :
    isom hp hu hc h₂ (represent m q u P) =
      (q.factorial:F)⁻¹ • transfer hp hu hc h₂ P.val := by
  have hP := (mem_homogeneousSubmodule _ _).mp P.prop
  let Q : projective J m u := ⟨toTwist m u P.val,Submodule.subset_span ⟨q,_,hP,rfl⟩⟩
  have he : formsEquiv u hc h₂ Q = (q.factorial:F) • represent m q u P := by
    exact Subtype.ext (toClass_twist u hc h₂ hP)
  have hz : (q.factorial:F) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  rw [← inv_smul_smul₀ hz (represent m q u P), ← he, map_smul]
  rw [isom,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl



end Onto

end Taylor
end BUFM.PoleProof
end


end
