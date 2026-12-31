import BUFM.HenselBasis
import BUFM.Principal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.LocallyConstant.Basic
import CoreBatch00191
import CoreBatch00101
import BUFM.RankTwists
import BUFM.IntegralFlag
import BUFM.OrdinaryCharacters
import BUFM.FirstLayer
import BUFM.PrincipalDepth
import BUFM.PolarPower
import BUFM.WordAlignment
import BUFM.AbelianTorsion
import BUFM.AbsoluteCyclotomy


-- BUFM.PrincipalSquare
section



/-! # The principal square root and its uniqueness modulo every ideal -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Isobaric
open IsLocalRing Polynomial
universe u v
variable {G : Type u} [Group G] {O : Type v} [CommRing O] [IsLocalRing O]
    {x y : Oˣ} {χ : G →* Oˣ}

theorem square_mod (h : (2 : ResidueField O) ≠ 0) (hx : residue O x.val = 1)
    (hy : residue O y.val = 1) (J : Ideal O) (he : x.val^2-y.val^2 ∈ J) :
    x.val-y.val ∈ J := by
  have hu : IsUnit (x.val+y.val) := (residue_ne_zero_iff_isUnit _).mp (by
    rw [map_add,hx,hy,one_add_one_eq_two]
    exact h)
  rw [sq_sub_sq] at he
  obtain ⟨a,ha⟩ := hu
  rw [← ha] at he
  simpa only [← mul_assoc,a.inv_val,one_mul] using J.mul_mem_left a.inv he

theorem square_eq (h : (2 : ResidueField O) ≠ 0) (hx : residue O x.val = 1)
    (hy : residue O y.val = 1) (he : x^2 = y^2) : x = y := by
  apply Units.ext
  apply sub_eq_zero.mp
  apply square_mod h hx hy (⊥ : Ideal O)
  rw [Ideal.mem_bot,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,he,sub_self]

theorem square_root [IsAdicComplete (maximalIdeal O) O] (h : (2 : ResidueField O) ≠ 0)
    (hx : residue O x.val = 1) : ∃ y : Oˣ, residue O y.val = 1 ∧ y^2 = x := by
  let f : O[X] := X^2-C x.val
  have hf : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : f.eval 1 ∈ maximalIdeal O := by
    unfold f
    rw [← residue_eq_zero_iff,eval_sub,eval_pow,eval_X,eval_C,one_pow,map_sub,map_one,hx,sub_self]
  have hd : IsUnit (residue O (f.derivative.eval 1)) := by
    unfold f
    rw [isUnit_iff_ne_zero,derivative_sub,derivative_X_sq,derivative_C,sub_zero,eval_mul,
      eval_C,eval_X,mul_one,map_ofNat]
    exact h
  obtain ⟨a,ha,he'⟩ := HenselianRing.is_henselian (I := maximalIdeal O) f hf 1 he hd
  have hr : residue O a = 1 := by
    rwa [← map_one (residue O),← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  have hu := (residue_ne_zero_iff_isUnit _).mp (hr ▸ one_ne_zero : residue O a ≠ 0)
  refine ⟨hu.unit,hr,Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val,hu.unit_spec]
  simpa only [IsRoot,f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using ha

end BUFM.Isobaric

end
end


-- Positive.TameUnits
section


/-! # Lifting units of order prime to the residue characteristic -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

open Polynomial
variable {R : Type u} [CommRing R] [IsLocalRing R] {m : ℕ}
    {x y : Rˣ} (hm : (m : ResidueField R) ≠ 0)

include hm in
theorem tame_identity (h : x ^ m = 1) (h₀ : residue R x.val = 1) : x = 1 := by
  have hs : IsUnit (∑ i ∈ Finset.range m, x.val^i) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_sum,map_pow,h₀,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one] using hm
  apply Units.ext
  apply sub_eq_zero.mp
  apply hs.mul_right_eq_zero.mp
  rw [Units.val_one,geom_sum_mul,← Units.val_pow_eq_pow_val,h,Units.val_one,sub_self]

include hm in
theorem tame_same (hx : x^m = 1) (hy : y^m = 1) (h : residue R x.val = residue R y.val) :
    x = y := by
  apply div_eq_one.mp
  apply tame_identity hm (by rw [div_pow,hx,hy,div_self'])
  change (Units.map (residue R).toMonoidHom (x / y)).val = 1
  have he : Units.map (residue R).toMonoidHom x = Units.map (residue R).toMonoidHom y :=
    Units.ext h
  rw [_root_.map_div,he,div_self',Units.val_one]

variable [IsAdicComplete (maximalIdeal R) R]

include hm in
theorem tame_unit (u : (ResidueField R)ˣ) (hu : u^m = 1) :
    ∃ a : Rˣ, a^m = 1 ∧ residue R a.val = u.val := by
  have hp : 0 < m := Nat.pos_of_ne_zero (by intro h; exact hm (by rw [h,Nat.cast_zero]))
  obtain ⟨b,hb⟩ := residue_surjective u.val
  let f : R[X] := X^m-C 1
  have hf : f.Monic := monic_X_pow_sub_C _ hp.ne'
  have he : f.eval b ∈ maximalIdeal R := by
    unfold f
    rw [← residue_eq_zero_iff,eval_sub,eval_pow,eval_X,eval_C,map_sub,map_pow,hb,
      ← Units.val_pow_eq_pow_val,hu,Units.val_one,map_one,sub_self]
  have hd : IsUnit (residue R (f.derivative.eval b)) := by
    unfold f
    rw [isUnit_iff_ne_zero,derivative_sub,derivative_X_pow,derivative_C,sub_zero,eval_mul,
      eval_C,eval_pow,eval_X,map_mul,map_natCast,map_pow,hb]
    exact mul_ne_zero hm (pow_ne_zero _ u.ne_zero)
  obtain ⟨a,ha,he'⟩ := HenselianRing.is_henselian (I := maximalIdeal R) f hf b he hd
  have hr : residue R a = u.val := by
    rwa [← hb,← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  have hv := (residue_ne_zero_iff_isUnit _).mp (hr.trans_ne u.ne_zero)
  refine ⟨hv.unit,Units.ext ?_,hr⟩
  rw [Units.val_pow_eq_pow_val,hv.unit_spec,Units.val_one]
  simpa only [IsRoot,f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using ha

end BUFM.PositiveBG

end
end


-- Positive.TeichMultiplier
section



/-! # The canonical tame multiplier over a complete local coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R k Z : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] [Finite k] [Group Z] (f : k →+* ResidueField R) (ν : Z →* kˣ)

omit [IsAdicComplete (maximalIdeal R) R] in
theorem unit_number (f : k →+* ResidueField R) : (Nat.card kˣ : ResidueField R) ≠ 0 := by
  letI := Fintype.ofFinite k
  have he : (Nat.card k : ResidueField R) = 0 := by
    rw [Nat.card_eq_fintype_card,← map_natCast f,FiniteField.cast_card_eq_zero,map_zero]
  rw [Nat.card_units,Nat.cast_sub (Nat.card_pos (α := k)),he,Nat.cast_one,zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

theorem lift_tame : ∃ χ : Z →* Rˣ, (∀ z, χ z ^ Nat.card kˣ = 1) ∧
    ∀ z, f (ν z).val = residue R (χ z).val := by
  let w := (Units.map f.toMonoidHom).comp ν
  have hu (z) : w z ^ Nat.card kˣ = 1 := by
    rw [MonoidHom.comp_apply,← map_pow,pow_card_eq_one',map_one]
  choose a ha he using fun z ↦ tame_unit (unit_number f) (w z) (hu z)
  let χ : Z →* Rˣ :=
    { toFun := a
      map_one' := tame_same (unit_number f) (ha _) (one_pow _) (by simp only [he,map_one,Units.val_one])
      map_mul' := fun x y ↦ tame_same (unit_number f) (ha _) (by
          rw [mul_pow,ha,ha,mul_one])
        (by simp only [he,Units.val_mul,map_mul]) }
  exact ⟨χ,ha,fun z ↦ (he z).symm⟩

def tameCharacter := (lift_tame f ν).choose

theorem tameCharacter.scalar (z : Z) :
    f (ν z).val = residue R (tameCharacter f ν z).val :=
  (lift_tame f ν).choose_spec.2 z

theorem tameCharacter.trivial {z : Z} (hz : ν z = 1) : tameCharacter f ν z = 1 :=
  tame_identity (unit_number f) ((lift_tame f ν).choose_spec.1 z)
    (by rw [← tameCharacter.scalar,hz,Units.val_one,map_one])

end BUFM.PositiveBG

end
end


-- BUFM.SquareCharacter
section



/-! # Principal square roots of characters, with congruence control -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Isobaric
open IsLocalRing Polynomial
universe u v
variable {G : Type u} [Group G] {O : Type v} [CommRing O] [IsLocalRing O]
    {x y : Oˣ} {χ : G →* Oˣ}

structure PrincipalRoot (χ : G →* Oˣ) where
  r : G →* Oˣ
  red : ∀ g, residue O (r g).val = 1
  square : ∀ g, r g ^ 2 = χ g

theorem principal_root [IsAdicComplete (maximalIdeal O) O] (h : (2 : ResidueField O) ≠ 0)
    (hχ : ∀ g, residue O (χ g).val = 1) : Nonempty (PrincipalRoot χ) := by
  choose s hs he using fun g ↦ square_root h (hχ g)
  refine ⟨⟨⟨⟨s,?_⟩,?_⟩,hs,he⟩⟩
  · exact square_eq h (hs 1) (by rw [Units.val_one,map_one]) (by rw [he,map_one,one_pow])
  intro x y
  apply square_eq h (hs _)
  · rw [Units.val_mul,map_mul,hs,hs,one_mul]
  rw [he,map_mul,mul_pow,he,he]

namespace PrincipalRoot
variable (S : PrincipalRoot χ) (h : (2 : ResidueField O) ≠ 0)

include h
theorem congruence (J : Ideal O) {g t : G}
    (he : Ideal.Quotient.mk J (χ g).val = Ideal.Quotient.mk J (χ t).val) :
    Ideal.Quotient.mk J (S.r g).val = Ideal.Quotient.mk J (S.r t).val := by
  apply Ideal.Quotient.eq.mpr
  apply square_mod h (S.red g) (S.red t)
  rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,S.square,S.square]
  exact Ideal.Quotient.eq.mp he

theorem kernel {g : G} (he : χ g = 1) : S.r g = 1 :=
  square_eq h (S.red g) (by rw [Units.val_one,map_one]) (by rw [S.square,he,one_pow])

theorem locally [TopologicalSpace G] (J : Ideal O)
    (hc : IsLocallyConstant (fun g ↦ Ideal.Quotient.mk J (χ g).val)) :
    IsLocallyConstant (fun g ↦ Ideal.Quotient.mk J (S.r g).val) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hc g] with t ht
  exact S.congruence h J ht

end PrincipalRoot
end BUFM.Isobaric

end
end


-- Positive.OriginLattice
section




/-! # An exact polarized lattice before final base change -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Polar PairedModel HalfAction Pattern Dwork.Correction
variable {G C : Type u} [Group G] [Group C]
    {ι ω D R : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [CommRing D] [IsLocalRing D] [Finite (ResidueField D)] [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {τ : G ≃* G} {Λ : G →* Matrix ι ι D}
    {η : G →* Dˣ} {f : ResidueField D →+* ResidueField R}
    {j : C →* G} {σ : C → C} {r : C →* GL (Rows ι ω) R} {q : GL (Rows ι ω) R}

abbrev reducedFactor (η : G →* Dˣ) (j : C →* G) :=
  (Units.map (residue D).toMonoidHom).comp (η.comp j)

abbrev seedFactor (f : ResidueField D →+* ResidueField R) (η : G →* Dˣ) (j : C →* G) :=
  tameCharacter f (reducedFactor η j)

structure OriginLattice (Λ : G →* Matrix ι ι D) (τ : G ≃* G) (η : G →* Dˣ)
    (f : ResidueField D →+* ResidueField R) (j : C →* G) (σ : C → C)
    (r : C →* GL (Rows ι ω) R) (q : GL (Rows ι ω) R) : Prop where
  pairing : Equation σ r q (seedFactor f η j)
  symmetric : q.valᵀ = q.val
  form : (residue R).mapMatrix q.val =
    f.mapMatrix (perm PairedModel.flip : Matrix (Rows ι ω) (Rows ι ω) (ResidueField D))
  pass : ∀ g, (residue R).mapMatrix (r g).val =
    f.mapMatrix (reductionOf (matrix ω Λ τ η) (j g))

theorem seedFactor.trivial (f : ResidueField D →+* ResidueField R) (j : C →* G) :
    seedFactor f (1 : G →* Dˣ) j = 1 :=
  MonoidHom.ext fun x ↦ tameCharacter.trivial f (reducedFactor 1 j)
    (z := x) (map_one (Units.map _))


end BUFM.PositiveBG

end
end


-- Positive.TameCorrection
section



/-! # Eliminating the residual projective character by a finite twist -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

open PositiveBG
open scoped Pointwise
variable [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    {μ : G →* Oˣ} {τ : G →* (ResidueField O)ˣ} {ν : G →* Oˣ}

def teich (O : Type u) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] : (ResidueField O)ˣ →* Oˣ :=
  tameCharacter (RingHom.id _) (MonoidHom.id _)

def corrector (τ : G →* (ResidueField O)ˣ) (μ : G →* Oˣ) : G →* Oˣ :=
  (teich O).comp (τ * (Units.map (residue O).toMonoidHom).comp μ)

theorem corrector_finite (τ : G →* (ResidueField O)ˣ) (μ : G →* Oˣ) :
    (Set.range (corrector τ μ)).Finite :=
  (Set.finite_range (teich O)).subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)

theorem corrector_lc [TopologicalSpace G] (ht : IsLocallyConstant τ)
    (hm : IsLocallyConstant ((Units.map (residue O).toMonoidHom).comp μ)) :
    IsLocallyConstant (corrector τ μ) :=
  (ht.mul hm).comp (teich O)

theorem corrector_residue (τ : G →* (ResidueField O)ˣ) (μ : G →* Oˣ) (g : G) :
    residue O ((μ / corrector τ μ) g).val * (τ g).val = 1 := by
  have he : Units.map (residue O).toMonoidHom (corrector τ μ g) =
      τ g * Units.map (residue O).toMonoidHom (μ g) :=
    Units.ext (tameCharacter.scalar (RingHom.id (ResidueField O)) (MonoidHom.id _)
      (τ g * Units.map (residue O).toMonoidHom (μ g))).symm
  suffices Units.map (residue O).toMonoidHom ((μ / corrector τ μ) g) * τ g = 1 from
    congrArg Units.val this
  rw [MonoidHom.div_apply,_root_.map_div,he]
  rw [div_mul_eq_mul_div,mul_comm (τ g),div_self']

end BUFM.Dwork.Correction

end
end


-- Positive.PrincipalCorrection
section




/-! # The canonical square-root correction without a choice of logarithm -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Polar PairedModel HalfAction Pattern Dwork.Correction
variable {G C : Type u} [Group G] [Group C]
    {ι ω D R : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [CommRing D] [IsLocalRing D] [Finite (ResidueField D)] [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {τ : G ≃* G} {Λ : G →* Matrix ι ι D}
    {η : G →* Dˣ} {f : ResidueField D →+* ResidueField R}
    {j : C →* G} {σ : C → C} {r : C →* GL (Rows ι ω) R} {q : GL (Rows ι ω) R}

open Isobaric

theorem principal_correction {θ : C →* Rˣ}
    (h₂ : (2 : ResidueField R) ≠ 0)
    (hθ : ∀ y, residue R (θ y).val = f (residue D (η (j y)).val)) :
    Nonempty (PrincipalRoot (seedFactor f η j / θ)) := by
  apply principal_root h₂
  intro g
  have he : Units.map (residue R).toMonoidHom (seedFactor f η j g) =
      Units.map (residue R).toMonoidHom (θ g) :=
    Units.ext ((tameCharacter.scalar f (reducedFactor η j) g).symm.trans (hθ g).symm)
  have hh : Units.map (residue R).toMonoidHom ((seedFactor f η j / θ) g) = 1 := by
    rw [MonoidHom.div_apply,_root_.map_div,he,div_self']
  exact congrArg Units.val hh

omit [Finite (ResidueField D)] [IsAdicComplete (maximalIdeal R) R] in
theorem principal_mat {θ : C →* Rˣ} (s : PrincipalRoot θ)
    (W : C →* GL ι R) (g : C) :
    (residue R).mapMatrix (Dwork.Correction.twist W s.r g).val = (residue R).mapMatrix (W g).val := by
  change (residue R).mapMatrix (scale (s.r g) (W g)).val = _
  rw [reduce_scale,s.red,one_smul]

omit [IsAdicComplete (maximalIdeal R) R] in
theorem principal_equation {θ δ : C →* Rˣ} (s : PrincipalRoot (δ / θ))
    {W : C →* GL ι R} {A : GL ι R} (h : Equation σ W A θ)
    (hs : ∀ g, s.r (σ g) = s.r g) :
    Equation σ (Dwork.Correction.twist W s.r) A δ := by
  have hs' : ∀ g, s.r (σ g) * s.r g * θ g = δ g := by
    intro g
    rw [hs,← pow_two,s.square,MonoidHom.div_apply,div_mul_cancel]
  have he : scale 1 A = A := Units.ext (show (1 : R) • A.val = A.val from one_smul _ _)
  simpa only [he] using h.twist hs' 1

theorem seedFactor_comp {T : Type u} [Group T] (a : T →* G) (s : C →* T)
    (η : G →* Dˣ) (f : ResidueField D →+* ResidueField R) :
    (seedFactor f η a).comp s = seedFactor f η (a.comp s) := by
  apply MonoidHom.ext
  intro g
  exact tame_same (unit_number f) ((lift_tame f (reducedFactor η a)).choose_spec.1 (s g))
    ((lift_tame f (reducedFactor η (a.comp s))).choose_spec.1 g)
    ((tameCharacter.scalar f (reducedFactor η a) (s g)).symm.trans
      (tameCharacter.scalar f (reducedFactor η (a.comp s)) g))

end BUFM.PositiveBG

end
end


-- Positive.CorrectedFiniteness
section


/-! # Finiteness of the multiplier and determinant after eliminating the scalar error -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

open PositiveBG
open scoped Pointwise
variable [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    {μ : G →* Oˣ} {τ : G →* (ResidueField O)ˣ} {ν : G →* Oˣ}

omit [IsAdicComplete (maximalIdeal O) O] [IsLocalRing O] [Finite (ResidueField O)] in
theorem new_determinant (W : G →* GL ι O) (μ γ : G →* Oˣ) (g : G) :
    GeneralLinearGroup.det (twist W (μ / γ) g) =
    GeneralLinearGroup.det (twist W μ g) / γ g ^ Fintype.card ι := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply,div_eq_mul_inv,Units.val_mul,
    GeneralLinearGroup.val_det_apply]
  change ((μ g * (γ g)⁻¹).val • (W g).val).det = ((μ g).val • (W g).val).det * _
  rw [det_smul,det_smul,Units.val_mul,mul_pow,← inv_pow (γ g),Units.val_pow_eq_pow_val,mul_right_comm]

theorem det_finite (τ : G →* (ResidueField O)ˣ)
    (h : (Set.range (GeneralLinearGroup.det.comp (twist W μ))).Finite) :
    (Set.range (GeneralLinearGroup.det.comp (twist W (μ / corrector τ μ)))).Finite := by
  apply (h.div ((corrector_finite τ μ).image (fun v ↦ v ^ Fintype.card ι))).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨_,⟨g,rfl⟩,_,⟨_,⟨g,rfl⟩,rfl⟩,(new_determinant W μ (corrector τ μ) g).symm⟩

theorem multiplier_finite (τ : G →* (ResidueField O)ˣ)
    (hs : ∀ g, μ (σ g) * μ g * ν g = θ g) (h : (Set.range θ).Finite)
    (e : G →* G) (he : ∀ g, e g = σ g) :
    ∃ θ' : G →* Oˣ, (Set.range θ').Finite ∧ ∀ g,
      (μ / corrector τ μ) (σ g) * (μ / corrector τ μ) g * ν g = θ' g := by
  let γ := corrector τ μ
  have hf := corrector_finite τ μ
  refine ⟨θ / (γ.comp e * γ),?_,?_⟩
  · apply (h.div (hf.mul hf)).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,_,⟨_,⟨e g,rfl⟩,_,⟨g,rfl⟩,rfl⟩,rfl⟩
  intro g
  simp only [MonoidHom.div_apply,MonoidHom.mul_apply,MonoidHom.comp_apply,he,← hs,γ]
  rw [div_mul_div_comm,div_mul_eq_mul_div]

end BUFM.Dwork.Correction

end
end


-- Positive.HenselPrincipalUnits
section


/-! # Divisibility of principal units of a henselian local ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Polynomial IsLocalRing
namespace SinglePlace.Induction

variable {R : Type u} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    {m : ℕ}

theorem principal_power (hm : (m : ResidueField R) ≠ 0)
    (x : Rˣ) (hx : residue R x.val = 1) : ∃ y : Rˣ, y ^ m = x := by
  have hp : m ≠ 0 := fun e ↦ hm (by rw [e,Nat.cast_zero])
  let f : R[X] := X ^ m - C x.val
  have hf : f.Monic := monic_X_pow_sub_C _ hp
  have he : f.eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f,hx]
  have hd : IsUnit (residue R (f.derivative.eval 1)) := by
    rw [isUnit_iff_ne_zero]
    simpa only [f,derivative_sub,derivative_X_pow,derivative_C,sub_zero,eval_mul,
      eval_C,eval_natCast,eval_pow,eval_X,one_pow,mul_one,map_natCast] using hm
  obtain ⟨a,ha,he'⟩ := HenselianRing.is_henselian (I := maximalIdeal R) f hf 1 he hd
  have hr : residue R a = 1 := by
    rw [← sub_eq_zero,← map_one (residue R),← map_sub,residue_eq_zero_iff]
    exact he'
  have hv := (residue_ne_zero_iff_isUnit _).mp (hr.trans_ne one_ne_zero)
  refine ⟨hv.unit,Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val,hv.unit_spec]
  simpa only [IsRoot,f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using ha

theorem unit_after_residue_power (hm : (m : ResidueField R) ≠ 0)
    (x : Rˣ) : ∃ y : Rˣ, y ^ m = x ^ (Nat.card (ResidueField R) - 1) := by
  apply principal_power hm
  have h := pow_card_eq_one' (x := Units.map (residue R).toMonoidHom x)
  rw [Nat.card_units,← map_pow] at h
  exact congrArg Units.val h

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- BUFM.OddCharacter
section



/-! # The half-integral rank twist in odd residue characteristic -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Isobaric
open IsLocalRing Polynomial
universe u v
variable {G : Type u} [Group G] {O : Type v} [CommRing O] [IsLocalRing O]
    {x y : Oˣ} {χ : G →* Oˣ}

variable {ε ω : G →* Oˣ} {N : ℕ} {F : Type*} [Field F]

def scalarPower (ε : G →* Oˣ) (a : ℤ) : G →* Oˣ where
  toFun g := ε g ^ a
  map_one' := by rw [map_one,one_zpow]
  map_mul' g k := by rw [map_mul,mul_zpow]

abbrev correction (ε ω : G →* Oˣ) (N : ℕ) :=
  scalarPower (ε / ω) ((N : ℤ)-1)

omit [IsLocalRing O] in
theorem correction_mod (f : O →+* F) (g : G) :
    Units.map f.toMonoidHom (correction ε ω N g) =
      (Units.map f.toMonoidHom (ε g) / Units.map f.toMonoidHom (ω g)) ^ ((N : ℤ)-1) := by
  change Units.map f.toMonoidHom ((ε g / ω g)^((N : ℤ)-1)) = _
  rw [map_zpow,_root_.map_div]

theorem odd_root [IsAdicComplete (maximalIdeal O) O] (h : (2 : ResidueField O) ≠ 0)
    (hw : ∀ g, residue O (ε g).val = residue O (ω g).val) (N : ℕ) :
    Nonempty (PrincipalRoot (correction ε ω N)) := by
  apply principal_root h
  intro g
  have he : Units.map (residue O).toMonoidHom (ε g) = Units.map (residue O).toMonoidHom (ω g) :=
    Units.ext (hw g)
  have hz := correction_mod (ε := ε) (ω := ω) (N := N) (residue O) g
  rw [he,div_self',one_zpow] at hz
  exact congrArg Units.val hz

theorem PrincipalRoot.multiplier (S : PrincipalRoot (correction ε ω N)) (f : O →+* F)
    (c g : G) :
    (Units.map f.toMonoidHom (ω g) ^ ((1 : ℤ)-N)).val =
      (Units.map f.toMonoidHom (S.r (c*g*c⁻¹)) * Units.map f.toMonoidHom (S.r g) *
       Units.map f.toMonoidHom (ε g) ^ ((1 : ℤ)-N)).val := by
  have he : S.r (c*g*c⁻¹) = S.r g := by
    rw [map_mul,map_mul,map_inv,mul_comm (S.r c),mul_assoc,mul_inv_cancel,mul_one]
  rw [he,← pow_two,← map_pow,S.square,correction_mod,← neg_sub (N : ℤ) 1,twist_identity]

end BUFM.Isobaric

end
end


-- Positive.IwasawaOrder
section



/-! # Iwasawa decomposition for a specified ordering of the basis -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Pattern
namespace OrderedFlag
variable {ι R G : Type u} [Fintype ι] [DecidableEq ι] [CommRing R] [Group G]
    {p : ℕ} {V : Curves.Valuation.{u} p} (o : Index ι)

def indices (R : Type u) [CommRing R] :
    GL ι R ≃* GLn (Fintype.card ι) R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R o).toRingEquiv.toMulEquiv

theorem factor (H : IwasawaGL.{u} p) (A : GL ι (FractionRing V.D)) :
    ∃ (S : GL ι V.D) (B : GL ι (FractionRing V.D)),
      On (upper (rankOf o)) B.val ∧
      A = GeneralLinearGroup.map (algebraMap V.D (FractionRing V.D)) S * B := by
  obtain ⟨S,B,hb,he⟩ := H V (indices o _ A)
  refine ⟨(indices o _).symm S,(indices o _).symm B,?_,?_⟩
  · intro i j h
    exact hb (o i) (o j) (fun h' ↦ h h')
  apply (indices o _).injective
  rw [he,map_mul,MulEquiv.apply_symm_apply]
  congr 1
  let f := algebraMap V.D (FractionRing V.D)
  apply Units.ext
  ext i j
  change f (S.val i j) = f (S.val (o (o.symm i)) (o (o.symm j)))
  rw [o.apply_symm_apply,o.apply_symm_apply]

end OrderedFlag

end BUFM.PositiveBG

end
end


-- Positive.IwasawaGrades
section


/-! # Replacing an adapted basis without changing any ordered character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Pattern
namespace OrderedFlag
variable {ι R G : Type u} [Fintype ι] [DecidableEq ι] [CommRing R] [Group G]
    {p : ℕ} {V : Curves.Valuation.{u} p} (o : Index ι)

variable {o} {A B S : GL ι R} {M : Matrix ι ι R}

theorem replace [IsNoetherianRing R] (h : On (upper (rankOf o)) (A.inv * M * A.val))
    (hb : On (upper (rankOf o)) B.val) (he : A = S * B) :
    On (upper (rankOf o)) (S.inv * M * S.val) ∧
      ∀ i, (S.inv * M * S.val) i i = (A.inv * M * A.val) i i := by
  have hp : Pattern.Order (upper (rankOf o)) := ⟨fun _ ↦ le_rfl,fun hi hj ↦ le_trans hi hj⟩
  have hi := Pattern.inverse hp hb B.val_inv
  have heq : S.inv * M * S.val = B.val * (A.inv * M * A.val) * B.inv := by
    subst A
    change _ = B.val * (B.inv * S.inv * M * (S.val * B.val)) * B.inv
    rw [← mul_assoc B.val,← mul_assoc B.val,← mul_assoc B.val,B.val_inv,one_mul,
      mul_assoc _ (S.val * B.val),mul_assoc S.val,B.val_inv,mul_one]
  rw [heq]
  refine ⟨Pattern.multiply hp (Pattern.multiply hp hb h) hi,fun i ↦ ?_⟩
  rw [AtP.coordinate_mul (Pattern.multiply hp hb h) hi,AtP.coordinate_mul hb h,
    mul_comm (B.val i i),mul_assoc,← AtP.coordinate_mul hb hi,B.val_inv,one_apply_eq,mul_one]

end OrderedFlag

end BUFM.PositiveBG

end
end


-- Positive.IwasawaStable
section


/-! # An integral flag with prescribed diagonal entries in the fraction field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Pattern
namespace OrderedFlag
variable {ι R G : Type u} [Fintype ι] [DecidableEq ι] [CommRing R] [Group G]
    {p : ℕ} {V : Curves.Valuation.{u} p} (o : Index ι)

variable {o}
abbrev inc (V : Curves.Valuation p) := algebraMap V.D (FractionRing V.D)

def conjugate (r : G →* GL ι V.D) (A : GL ι (FractionRing V.D)) (g : G) :=
  A.inv * (inc V).mapMatrix (r g).val * A.val

theorem integral (H : IwasawaGL.{u} p) {r : G →* GL ι V.D} {A : GL ι (FractionRing V.D)}
    (h : ∀ g, On (upper (rankOf o)) (conjugate r A g)) :
    ∃ S : GL ι V.D, (∀ g, On (upper (rankOf o)) (transport S⁻¹ r g).val) ∧
      ∀ g i, inc V ((transport S⁻¹ r g).val i i) = conjugate r A g i i := by
  obtain ⟨S,B,hb,he⟩ := factor (V := V) o H A
  have hS (g : G) : (inc V).mapMatrix (transport S⁻¹ r g).val =
      conjugate r (GeneralLinearGroup.map (inc V) S) g := by
    change (inc V).mapMatrix (S.inv * (r g).val * ((S⁻¹)⁻¹).val) = _
    rw [inv_inv,map_mul,map_mul]
    rfl
  have ht (g : G) := replace (h g) hb he
  refine ⟨S,fun g i j hij ↦ IsFractionRing.injective V.D (FractionRing V.D) ?_,fun g i ↦ ?_⟩
  · change ((inc V).mapMatrix (transport S⁻¹ r g).val) i j = inc V 0
    rw [hS,map_zero]
    exact (ht g).1 _ _ hij
  change ((inc V).mapMatrix (transport S⁻¹ r g).val) i i = _
  rw [hS]
  exact (ht g).2 i

end OrderedFlag

end BUFM.PositiveBG

end
end


-- Positive.PrincipalUnitsFree
section







/-! # Torsion freeness and finite group tests of the principal cyclotomic character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Induction PadicInt CyclicUnits
namespace PrincipalWeight
variable {p : ℕ} [Fact p.Prime] {G I D E : Type u} [Group G] [TopologicalSpace G]
    [Group I] [CommGroup D] [CommGroup E] {σ : I →* G}
    {f : G →* ℤ_[p]ˣ} {x y : G}

def Normalized (f : G →* ℤ_[p]ˣ) := ∀ x, toZModPow 2 (f x).val = 1

omit [TopologicalSpace G] in
theorem no_torsion (h : Normalized f) (k : ℕ) (hx : f x ^ (p^k) = 1) : f x = 1 := by
  apply Units.ext
  change (f x).val = 1
  by_contra hn
  have he := (dvd_valuation (sub_ne_zero.mpr hn)).mp (one_iff.mp (h x))
  have hd : RegularDepth p ((f x).val - 1).valuation := ⟨le_trans (by decide : 1 ≤ 2) he,fun _ ↦ he⟩
  have hu := layer_exact (e := (Units.coeHom _).comp f) (z := x) (first_valuation hn) k hd
  apply hu
  rw [show ((Units.coeHom _).comp f) (x^(p^k)) = 1 from
    (congrArg (Units.coeHom _) ((map_pow f x _).trans hx)).trans (map_one _),sub_self]
  exact dvd_zero _

omit [TopologicalSpace G] in
theorem normalized_first (h : Normalized f) (x : G) : toZMod (f x).val = 1 :=
  zero_iff.mpr ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (one_iff.mp (h x)))

end PrincipalWeight

end BUFM.PositiveBG

end
end


-- Positive.EquivalentCyclotomic
section


/-! # Factorization through the full pro-p abelianization at every precision -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Induction PadicInt CyclicUnits
namespace PrincipalWeight
variable {p : ℕ} [Fact p.Prime] {G I D E : Type u} [Group G] [TopologicalSpace G]
    [Group I] [CommGroup D] [CommGroup E] {σ : I →* G}
    {f : G →* ℤ_[p]ˣ} {x y : G}

theorem equivalent (h : Normalized f) (hc : Continuous f) (e : EquivalentAt p x y) :
    f x = f y := by
  apply Units.ext
  apply ext_of_toZModPow.mp
  intro b
  let a := red ((Units.coeHom _).comp f) b
  have ha : IsLocallyConstant a := Primes.finite_levels
    (show Continuous ((Units.coeHom _).comp f) from Units.continuous_val.comp hc) b
  let r : G →* ULift.{u} (ZMod (p^b))ˣ := {
    toFun z := ⟨a.toHomUnits z⟩
    map_one' := by rw [map_one]; rfl
    map_mul' z w := by rw [map_mul]; rfl }
  have hp : IsPGroup p r.range := by
    rintro ⟨_,z,rfl⟩
    refine ⟨2*b,Subtype.ext (ULift.ext _ _ (Units.ext ?_))⟩
    change ((a.toHomUnits z) ^ (p^(2*b))).val = 1
    rw [Units.val_pow_eq_pow_val]
    exact cyclo_exponent (normalized_first h z)
  have hr : IsLocallyConstant r.rangeRestrict := by
    have hl : IsLocallyConstant r := (units_constant a ha).comp ULift.up
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hl z] with g hg
    exact Subtype.ext hg
  exact congrArg (fun z : r.range ↦ z.val.down.val) (e hp r.rangeRestrict hr)

end PrincipalWeight

end BUFM.PositiveBG

end
end


-- Positive.FreeCyclotomic
section


/-! # The full cyclotomic character factors through the torsion-free summand -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Induction PadicInt CyclicUnits
namespace PrincipalWeight
variable {p : ℕ} [Fact p.Prime] {G I D E : Type u} [Group G] [TopologicalSpace G]
    [Group I] [CommGroup D] [CommGroup E] {σ : I →* G}
    {f : G →* ℤ_[p]ˣ} {x y : G}

theorem free_factor (a : Reciprocity p σ D E)
    (hs : Function.Surjective a.ab) (hd : IsPGroup p D)
    (h : Normalized f) (hc : Continuous f) :
    ∃ u : E →* ℤ_[p]ˣ, (∀ g, u (a.ab g).2 = f g) ∧
      ∀ y, toZModPow 2 (u y).val = 1 := by
  have ha : a.ab.ker ≤ f.ker := by
    intro g hg
    exact (equivalent h hc (a.universal g 1
      ((MonoidHom.mem_ker.mp hg).trans (map_one _).symm))).trans (map_one _)
  let b := MonoidHom.liftOfSurjective a.ab hs ⟨f,ha⟩
  have hb : b.comp a.ab = f := congrArg Subtype.val
    ((MonoidHom.liftOfSurjective a.ab hs).symm_apply_apply ⟨f,ha⟩)
  have he (g : G) : b (a.ab g) = f g := DFunLike.congr_fun hb g
  have hk (d : D) : b (d,1) = 1 := by
    obtain ⟨k,hk⟩ := hd d
    obtain ⟨z,hz⟩ := hs (d,1)
    rw [← hz,he]
    apply no_torsion h k
    rw [← he,← map_pow,hz,show (d,(1 : E))^(p^k) = 1 from
      Prod.ext ((map_pow (MonoidHom.fst D E) (d,1) _).trans hk)
        ((map_pow (MonoidHom.snd D E) (d,1) _).trans (one_pow _))]
    exact map_one b
  let u := b.comp (MonoidHom.inr D E)
  have hu (g : G) : u (a.ab g).2 = f g := by
    change b (1,(a.ab g).2) = f g
    rw [← one_mul (b _),← hk (a.ab g).1,← map_mul]
    simpa only [Prod.mk_mul_mk,mul_one,one_mul] using he g
  refine ⟨u,hu,fun y ↦ ?_⟩
  obtain ⟨z,hz⟩ := hs (1,y)
  have hey := hu z
  rw [hz] at hey
  rw [show u y = f z from hey]
  exact h _

end PrincipalWeight

end BUFM.PositiveBG

end
end
