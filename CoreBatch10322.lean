import CoreBatch10320
import BUFM.RootsUnchanged
import CoreBatch10272
import CoreBatch10315
import CoreBatch10317
import CoreBatch00751
import CoreBatch00243
import CoreBatch10307
import CoreBatch10304
import CoreBatch10311
import CoreBatch00364


-- Positive.ResidueOfRealCoefficient
section



/-! # Arithmetic invariance of the real cyclotomic trace after reduction -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A]
    [Algebra R A] [Algebra.IsIntegral R A]

theorem local_integral (R A : Type u) [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A]
    [Algebra R A] [Algebra.IsIntegral R A] : IsLocalHom (algebraMap R A) := by
  refine ⟨fun x h ↦ ?_⟩
  by_contra hn
  have h' : x ∈ maximalIdeal R := hn
  have he : (maximalIdeal A).comap (algebraMap R A) = maximalIdeal R :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  rw [← he] at h'
  exact h' h

theorem previous_power {L : Type u} [Field L] {x : L} (h : x^m = 1) :
    x^(m-1) = x⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos m),h])

theorem fixed_residue (h : RootTrace m (ResidueField R))
    (σ : A →ₐ[R] A) (hs : Function.Surjective σ) {x : A} (hx : x^m = 1) :
    residue A (σ x) + (residue A (σ x))⁻¹ = residue A x + (residue A x)⁻¹ := by
  letI := local_integral R A
  letI := IsLocalHom.of_surjective σ.toRingHom hs
  let i := ResidueField.map (algebraMap R A)
  have hp : (residue A x)^m = 1 := by rw [← map_pow,hx,map_one]
  have hq : (residue A (σ x))^m = 1 := by rw [← map_pow,← map_pow,hx,map_one,map_one]
  obtain ⟨b,hb⟩ := descent_root h i hp
  obtain ⟨y,hy⟩ := residue_surjective b
  have he : residue A (algebraMap R A y) = residue A (x + x^(m-1)) := by
    rw [← ResidueField.map_residue,hy,map_add,map_pow,previous_power hp]
    exact hb
  have e := congrArg (ResidueField.map σ.toRingHom) he
  rw [ResidueField.map_residue,ResidueField.map_residue] at e
  change residue A (σ (algebraMap R A y)) = residue A (σ (x + x^(m-1))) at e
  rw [σ.commutes,map_add,map_pow,map_add,map_pow,previous_power hq] at e
  rw [map_add,map_pow,previous_power hp] at he
  exact e.symm.trans he

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.LiftRealCyclotomicOrbit
section


/-! # A prime-to-p inverse pair remains a single orbit upstairs -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A]
    [Algebra R A] [Algebra.IsIntegral R A]

theorem pair_upstairs [IsDomain A] (h : RootTrace m (ResidueField R))
    (hm : (m : ResidueField R) ≠ 0) (σ : A →ₐ[R] A) (hs : Function.Surjective σ)
    {x : A} (hx : x^m = 1) : σ x = x ∨ σ x * x = 1 := by
  letI := local_integral R A
  have hn : (m : ResidueField A) ≠ 0 := by
    rw [← map_natCast (ResidueField.map (algebraMap R A))]
    exact (map_ne_zero _).mpr hm
  have ha : σ x ^ m = 1 := by rw [← map_pow,hx,map_one]
  have hp : (residue A x)^m = 1 := by rw [← map_pow,hx,map_one]
  have hq : (residue A (σ x))^m = 1 := by rw [← map_pow,ha,map_one]
  have hz {y : ResidueField A} (hy : y^m = 1) : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hy
    exact zero_ne_one hy
  rcases two_roots (hz hp) (hz hq) (fixed_residue h σ hs hx) with he|he
  · left
    have ht := root_one (residue A) hn (x:=σ x * x^(m-1))
      (by rw [mul_pow,ha,one_mul,← pow_mul,mul_comm,pow_mul,hx,one_pow])
      (by rw [map_mul,map_pow,previous_power hp,he,mul_inv_cancel₀ (hz hp)])
    have hi : x^(m-1) * x = 1 := by rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos m),hx]
    have eq := congrArg (· * x) ht
    dsimp only at eq
    rwa [mul_assoc,hi,mul_one,one_mul] at eq
  right
  exact root_one (residue A) hn (by rw [mul_pow,ha,hx,one_mul])
    (by rw [map_mul,he,inv_mul_cancel₀ (hz hp)])

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.PairOverCompleteBase
section



/-! # A real cyclotomic orbit over a complete local domain -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    {L : Type u} [Field L] [Algebra R L]

theorem conjugate_roots (h : RootTrace m (ResidueField R))
    (hm : (m : ResidueField R) ≠ 0) (σ : L ≃ₐ[R] L) {x : L} (hx : x^m = 1) :
    σ x = x ∨ σ x = x⁻¹ := by
  let B := integralClosure R L
  letI : IsLocalRing B := PlaceRing.DirectArtin.AlgebraicUnits.integral_local R B
  let f : B →ₐ[R] B := (σ.toAlgHom.comp B.val).codRestrict B
    (fun z ↦ IsIntegral.map σ (show IsIntegral R z.val from z.property))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨⟨σ.symm y.val,IsIntegral.map σ.symm (show IsIntegral R y.val from y.property)⟩,?_⟩
    exact Subtype.ext (σ.apply_symm_apply _)
  let z : B := ⟨x,IsIntegral.of_pow (NeZero.pos m) (by rw [hx]; exact isIntegral_one)⟩
  have hz : z^m = 1 := by
    apply Subtype.ext
    change B.val (z ^ m) = B.val 1
    rw [map_pow,map_one]
    exact hx
  rcases pair_upstairs h hm f hf hz with e|e
  · exact Or.inl (congrArg B.val e)
  exact Or.inr (eq_inv_of_mul_eq_one_left (show σ x * x = 1 from congrArg B.val e))

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.SlotsAtSplitPrimes
section





/-! # The two local inclusions into the finite ideles at a split place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

open PlaceRing.Split
open SinglePlace.BaseChange.Conjugation
variable {W : FieldView F L} {S : Set (Place F)} {T : Type u} {M : Catalogue S T}
    {v : Place F} {w : RootIdeal F} (hw : Above w v)

open PlaceRing Marking.Ambient.Projection
variable {C : Coordinates F L} {E : Type u} [Field E]

/-- Extensions by one outside the indicated prime. Only split
places enter the normalization or the conjugation rule. -/
structure Slots (W : FieldView F L) (C : Coordinates F L) where
  put : ∀ v : Place F, Place L → (panel v).Fˣ →* Ideles L
  equiv : ∀ v, SplitAt W v → ∀ P, Reduction.below F P = v → ∀ x,
    put v (moved C.c.toRingEquiv P) x = C.fieldData.action (put v P x)
  size : ∀ v, SplitAt W v → ∀ P, Reduction.below F P = v →
    (C.fieldData.upstairs (put v P (panel v).uniformizer)).val =
      (Primes.norm v : ℚ)⁻¹
  atUnit : ∀ v, SplitAt W v → ∀ P, Reduction.below F P = v →
    ∀ x, (panelVal v).order x = 0 → put v P x ∈ C.U v

namespace Slots

variable (R : Slots W C)

def uniform (hw : Above w v) := R.put v (overRoot hw W) (panel v).uniformizer

theorem conjugate (M : Catalogue S T) (hs : SplitAt W v) :
    R.uniform (moved_above hw (arch M)⁻¹) = C.fieldData.action (R.uniform hw) := by
  rw [uniform,swap hw W M C.real.conjugate]
  exact R.equiv v hs _ (is_over hw W) _

theorem size_at (hs : SplitAt W v) :
    (C.fieldData.upstairs (R.uniform hw)).val = (Primes.norm v : ℚ)⁻¹ :=
  R.size v hs _ (is_over hw W)

theorem at_root (j : ℂ →+* E) (hs : SplitAt W v) :
    Units.map j.toMonoidHom (invHalf C.fieldData (R.uniform hw)) = ComplexRoots.root j v := by
  let n := C.fieldData.upstairs (R.uniform hw)
  have he : n.val = (Primes.norm v : ℚ)⁻¹ := R.size_at hw hs
  apply Units.ext
  change j ((positiveRoot (rationalUnits ℂ n))⁻¹).val =
    j ((Real.sqrt (Primes.norm v) : ℝ) : ℂ)
  rw [Units.val_inv_eq_inv_val]
  change j ((↑(Real.sqrt ‖algebraMap ℚ ℂ n.val‖))⁻¹) = _
  rw [he,map_inv₀ (algebraMap ℚ ℂ),map_natCast, norm_inv,Complex.norm_natCast,Real.sqrt_inv,
    Complex.ofReal_inv, inv_inv]

end Slots

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.LocalUnitExtraction
section


/-! # Removing the local valuation component in an unramified character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

open PlaceRing.Split
open SinglePlace.BaseChange.Conjugation
variable {W : FieldView F L} {S : Set (Place F)} {T : Type u} {M : Catalogue S T}
    {v : Place F} {w : RootIdeal F} (hw : Above w v)

open PlaceRing Marking.Ambient.Projection
variable {C : Coordinates F L} {E : Type u} [Field E]

namespace Slots
variable (R : Slots W C) {q : ℕ} (ha : Orientation C.c a) (f : (C.model ha).Choice q)

theorem uniform_zpow (v : Place F) (m : ℤ) :
    (panelVal v).order ((panel v).uniformizer ^ m) = m := by
  let d := panelVal v
  have hn (n : ℕ) : d.order ((panel v).uniformizer ^ n) = n := by
    induction n with
    | zero => rw [pow_zero,d.toDiscrete.one,Nat.cast_zero]
    | succ n ih => rw [pow_succ,d.mul,ih,d.uniformizer,Nat.cast_succ]
  change d.order _ = m
  cases m with
  | ofNat n => exact (congrArg d.order (zpow_natCast (panel v).uniformizer n)).trans (hn n)
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg,d.inverse,← Nat.cast_succ,zpow_natCast,hn]

theorem extract (hs : SplitAt W v) (χ : Ideles L →* ℂˣ)
    (hχ : ∀ u ∈ C.U v, χ u = 1) (x : (panel v).Fˣ) :
    χ (R.put v (overRoot hw W) x) = χ (R.uniform hw) ^ (panelVal v).order x := by
  let d := panelVal v
  let t := (panel v).uniformizer
  have hz : d.order (x / t ^ d.order x) = 0 := by
    rw [div_eq_mul_inv,d.mul,d.inverse]
    change d.order x + -(panelVal v).order ((panel v).uniformizer ^ d.order x) = _
    rw [uniform_zpow,add_neg_cancel]
  have e := hχ _ (R.atUnit v hs _ (is_over hw W) _ hz)
  rw [map_div,map_div,map_zpow,map_zpow] at e
  exact div_eq_one.mp e

theorem local_twist (hs : SplitAt W v) (hv : Primes.below v ≠ q)
    (j : ℂ →+* E) (d : ℤ) (x : (panel v).Fˣ) :
    Units.map j.toMonoidHom (C.twist ha f d (R.put v (overRoot hw W) x)) =
      LocalWeil.half (panelVal v) (Units.map j.toMonoidHom (C.twist ha f d
        (R.uniform hw))) x := by
  rw [R.extract hw hs _ (C.trivial_twist ha f d v hv),map_zpow]
  rfl

end Slots

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.LocalCMCorrection
section



/-! # The correcting character on arbitrary elements of a split completion -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

open PlaceRing.Split
open SinglePlace.BaseChange.Conjugation
variable {W : FieldView F L} {S : Set (Place F)} {T : Type u} {M : Catalogue S T}
    {v : Place F} {w : RootIdeal F} (hw : Above w v)

open PlaceRing Marking.Ambient.Projection
variable {C : Coordinates F L} {E : Type u} [Field E]

namespace Slots
variable (R : Slots W C) {q : ℕ} (ha : Orientation C.c a) (f : (C.model ha).Choice q)

open Isobaric

theorem uniform_value (hs : SplitAt W v) (j : ℂ →+* E) (r b n : ℕ) :
    Units.map j.toMonoidHom (C.correction ha f (twiceShift r b n) (R.uniform hw)) =
      correcting r b n (ComplexRoots.root j v)
        (Units.map j.toMonoidHom (C.twist ha f (twiceShift r b n) (R.uniform hw))) := by
  rw [C.corrected_value, map_mul, map_inv, map_inv,map_zpow,R.at_root hw j hs]
  rfl

theorem correction_at (hp : q.Prime) (hs : SplitAt W v) (hv : Primes.below v ≠ q)
    (j : ℂ →+* E) (r b n : ℕ) (x : (panel v).Fˣ) :
    Units.map j.toMonoidHom (C.correction ha f (twiceShift r b n)
      (R.put v (overRoot hw W) x)) =
      correcting r b n (LocalWeil.half (panelVal v) (ComplexRoots.root j v) x)
        (LocalWeil.half (panelVal v) (Units.map j.toMonoidHom
          (C.twist ha f (twiceShift r b n) (R.uniform hw))) x) := by
  rw [R.extract hw hs _ (C.trivial_correction ha f hp _ v hv),map_zpow,
    R.uniform_value hw ha f hs,correcting,mul_zpow,inv_zpow,inv_zpow,
    ← zpow_mul,mul_comm (twiceShift r b n), zpow_mul]
  rfl

theorem correction_unit (hp : q.Prime) (hs : SplitAt W v) (hv : Primes.below v ≠ q)
    (j : ℂ →+* E) (d : ℤ) (x : (panel v).Fˣ) (h₀ : (panelVal v).order x = 0) :
    Units.map j.toMonoidHom (C.correction ha f d (R.put v (overRoot hw W) x)) =
      (LocalWeil.half (panelVal v) (Units.map j.toMonoidHom
          (C.twist ha f d (R.uniform hw))) x)⁻¹ := by
  rw [C.trivial_correction ha f hp d v hv _ (R.atUnit v hs _ (is_over hw W) x h₀),
    map_one]
  change (1 : Eˣ) = ((_ : Eˣ) ^ (panelVal v).order x)⁻¹
  rw [h₀,zpow_zero,inv_one]

end Slots

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CyclotomicActionOnDiagonals
section




/-! # Arithmetic action on the symmetries of the pencil over the real cyclotomic base -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil

def Coordinates (g : GK K) (d b : diagonals m (AlgebraicClosure K)) : Prop :=
  ∀ i, actOn g (d.val i).val.val = (b.val i).val.val

theorem coordinates (h : RootTrace m K) (g : GK K) :
    (∀ d : diagonals m (AlgebraicClosure K), Coordinates g d d) ∨
      (∀ d : diagonals m (AlgebraicClosure K), Coordinates g d d⁻¹) := by
  obtain ⟨z,hz,b,hb⟩ := h
  have hn := hz.ne_zero (NeZero.ne _)
  have hs : actOn g z + (actOn g z)⁻¹ = z + z⁻¹ := by
    rw [← map_inv₀,← map_add,← hb,(actOn g).commutes]
  have he (x : rootsOfUnity m (AlgebraicClosure K)) : ∃ j : ℕ, z ^ j = x.val.val := by
    have hx : x.val.val ^ m = 1 := by rw [← Units.val_pow_eq_pow_val,x.property,Units.val_one]
    obtain ⟨j,_,e⟩ := hz.eq_pow_of_pow_eq_one hx
    exact ⟨j,e⟩
  rcases two_roots hn ((map_ne_zero _).mpr hn) hs with eg|eg
  · left
    intro d i
    obtain ⟨j,ej⟩ := he (d.val i)
    rw [← ej,map_pow,eg]
  right
  intro d i
  obtain ⟨j,ej⟩ := he (d.val i)
  change actOn g (d.val i).val.val = ((d.val i).val⁻¹).val
  rw [Units.val_inv_eq_inv_val,← ej,map_pow,eg,inv_pow]

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.RealIntegralBettiStalk
section




/-! # A single integral middle Betti group for both prime realizations -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil

/-- Integral cup product, diagonal symmetries and the reversal of coordinates
on the same smooth fibre. The two coefficient primes are still unspecified. -/
structure Betti (m : ℕ) [NeZero m] (K : Type u) [Field K] where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  Q : GL W ℤ
  skew : Q.valᵀ = -Q.val
  a : diagonals m (AlgebraicClosure K) →* Matrix W W ℤ
  J : Matrix W W ℤ
  flip : ∀ d, a d * J = J * a (rev d)
  inv : J * J = 1
  cup : ∀ d, (a d)ᵀ * Q.val * a d = Q.val
  perm : Jᵀ * Q.val * J = Q.val

attribute [instance] Betti.fin Betti.dec

namespace Betti
variable (C : Betti m K) (E : Type u) [Field E]

abbrev stalk : Mirror.Stalk m (AlgebraicClosure K) E where
  W := C.W
  ρ := bettiAt E C.a
  J := (Int.castRingHom E).mapMatrix C.J
  flip d := by
    have h := congrArg (Int.castRingHom E).mapMatrix (C.flip d)
    rw [map_mul,map_mul] at h
    exact h
  inv := by rw [← map_mul,C.inv,map_one]

theorem diagonal_cup (d : diagonals m (AlgebraicClosure K)) :
    ((C.stalk E).ρ d)ᵀ * (formAt E C.Q).val * (C.stalk E).ρ d = (formAt E C.Q).val := by
  have h := congrArg (Int.castRingHom E).mapMatrix (C.cup d)
  rw [map_mul,map_mul] at h
  exact h

theorem reversal_cup :
    (C.stalk E).Jᵀ * (formAt E C.Q).val * (C.stalk E).J = (formAt E C.Q).val := by
  have h := congrArg (Int.castRingHom E).mapMatrix C.perm
  rw [map_mul,map_mul] at h
  exact h

end Betti

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.RealPencilBeforeCut
section


/-! # Arithmetic action on the full integral stalk of the real pencil -/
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

/-- Étale cohomology in the integral Betti basis. The covariance is for
the full diagonal action, before selecting either character. -/
structure Etale (C : Betti m K) (π : Γ →* GK K) (V : Curves.Valuation.{u} p) where
  κ : ℤ_[p] →+* V.D
  r : Γ →* Matrix C.W C.W V.D
  commutes : ∀ g, r g * (Int.castRingHom V.D).mapMatrix C.J =
    (Int.castRingHom V.D).mapMatrix C.J * r g
  natural : ∀ g d b, Coordinates (π g) d b → r g * bettiAt V.D C.a d = bettiAt V.D C.a b * r g
  sim : ∀ g, (r g)ᵀ * (formAt V.D C.Q).val * r g =
    (cyclicPower K κ ((m:ℤ)-2) (π g)).val • (formAt V.D C.Q).val
  continuous : ∀ n : ℕ, IsLocallyConstant fun g ↦
    (Polar.πn (maximalIdeal V.D) n).mapMatrix (r g)

variable {C : Betti m K} {ω : AlgebraicClosure K} {u : (world V)ˣ}
    {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}

namespace Etale
variable (T : Etale C π V)

abbrev action := (toWorld V).mapMatrix.toMonoidHom.comp T.r

omit [Fact p.Prime] in
theorem faithful (V : Curves.Valuation.{u} p) : Function.Injective (toWorld V) :=
  (base V).injective.comp (IsFractionRing.injective V.D (FractionRing V.D))

omit [Fact p.Prime] in
theorem restricts {I : Type u} [Fintype I] [DecidableEq I] (M : Matrix I I ℤ) :
    (toWorld V).mapMatrix ((Int.castRingHom V.D).mapMatrix M) =
      (Int.castRingHom (world V)).mapMatrix M := by
  ext i j
  exact map_intCast (toWorld V) (M i j)

theorem permutes (g : Γ) : T.action g * (C.stalk (world V)).J =
    (C.stalk (world V)).J * T.action g := by
  have h := congrArg (toWorld V).mapMatrix (T.commutes g)
  rw [map_mul,map_mul,restricts] at h
  exact h

theorem covariant (ht : RootTrace m K) (g : Γ) :
    ∃ δ : ℤ, ∀ d, T.action g * (C.stalk (world V)).ρ d =
      (C.stalk (world V)).ρ (if δ = 1 then d else d⁻¹) * T.action g := by
  have h (d b : diagonals m (AlgebraicClosure K)) (e : Coordinates (π g) d b) :
      T.action g * (C.stalk (world V)).ρ d = (C.stalk (world V)).ρ b * T.action g := by
    have eq := congrArg (toWorld V).mapMatrix (T.natural g d b e)
    rw [map_mul,map_mul] at eq
    change _ * (toWorld V).mapMatrix ((Int.castRingHom V.D).mapMatrix (C.a d)) =
      (toWorld V).mapMatrix ((Int.castRingHom V.D).mapMatrix (C.a b)) * _ at eq
    rw [restricts,restricts] at eq
    exact eq
  rcases coordinates ht (π g) with h₀|h₁
  · exact ⟨1,fun d ↦ by rw [if_pos rfl]; exact h _ _ (h₀ d)⟩
  exact ⟨-1,fun d ↦ by rw [if_neg (by decide)]; exact h _ _ (h₁ d)⟩

end Etale
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.IntegralRealIdempotent
section


/-! # Descent of idempotence, cup adjoints and Galois stability to the original DVR -/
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
variable {C : Betti m K} {ω : AlgebraicClosure K} {u : (world V)ˣ}
    {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}

namespace Betti

def flipData (C : Betti m K) (hω : IsPrimitiveRoot ω m) {E : Type u} [Field E]
    {a : Eˣ} (ha : IsPrimitiveRoot a m) {n : ℕ} (dim : n+2 < m) :
    Reversal (C.stalk E).ρ (Mirror.character n hω ha) where
  J := (C.stalk E).J
  square := (C.stalk E).inv
  flip d := ⟨_,(C.stalk E).flip d,character_rev hω ha d⟩
  distinct := Mirror.distinct dim hω ha

variable [CharZero V.D] {n : ℕ} (dim : n+2 < m)
    (P : Matrix C.W C.W V.D)
    (eqn : (toWorld V).mapMatrix P = (C.stalk (world V)).projector hω u n)

omit [Fact p.Prime] [CharZero V.D] in
include eqn dim hu in
theorem identify : (toWorld V).mapMatrix P = (C.flipData hω hu dim).idempotent :=
  eqn.trans ((C.flipData hω hu dim).real_sum (Mirror.evaluation hω hu))

omit [Fact p.Prime] in
include eqn dim hu in
theorem is_idempotent : P * P = P := by
  have inj : Function.Injective (fun M : Matrix C.W C.W V.D ↦ (toWorld V).mapMatrix M) :=
    Matrix.map_injective (Etale.faithful V)
  apply inj
  dsimp only
  rw [map_mul,C.identify (hu:=hu) dim P eqn,Reversal.idem]

omit [Fact p.Prime] [CharZero V.D] in
include eqn dim hu in
theorem self_adjoint : Pᵀ * (formAt V.D C.Q).val = (formAt V.D C.Q).val * P := by
  have inj : Function.Injective (fun M : Matrix C.W C.W V.D ↦ (toWorld V).mapMatrix M) :=
    Matrix.map_injective (Etale.faithful V)
  apply inj
  dsimp only
  have hc : (toWorld V).mapMatrix (formAt V.D C.Q).val = (formAt (world V) C.Q).val :=
    Etale.restricts C.Q.val
  have ht : (toWorld V).mapMatrix Pᵀ = ((toWorld V).mapMatrix P)ᵀ := rfl
  rw [map_mul,map_mul,hc,ht,C.identify (hu:=hu) dim P eqn]
  exact (C.flipData hω hu dim).self_adjoint _ (C.diagonal_cup _) (C.reversal_cup _)
    ⟨rev,rev,rev_rev,rev_rev⟩ (C.stalk _).flip (character_rev hω hu)

omit [CharZero V.D] in
include eqn dim hu in
theorem stable (T : Etale C π V) (ht : RootTrace m K) (g : Γ) :
    T.r g * P = P * T.r g := by
  have inj : Function.Injective (fun M : Matrix C.W C.W V.D ↦ (toWorld V).mapMatrix M) :=
    Matrix.map_injective (Etale.faithful V)
  apply inj
  dsimp only
  rw [map_mul,map_mul,C.identify (hu:=hu) dim P eqn]
  obtain ⟨d,h⟩ := T.covariant ht g
  exact (C.flipData hω hu dim).stable (T.action g) (T.permutes g) h

end Betti
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.UntwistedFromRealCohomology
section



/-! # The alternating sheaf from an integral projector of the specified rank -/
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
variable {C : Betti m K} {ω : AlgebraicClosure K} {u : (world V)ˣ}
    {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}

/-- The rank statement of BLGHT, §4, on the image of its correspondence.
No basis, perfect form on that image, or group action on it is chosen. -/
structure Projected (C : Betti m K) (V : Curves.Valuation.{u} p)
    {u : (world V)ˣ} (hω : IsPrimitiveRoot ω m) (hu : IsPrimitiveRoot u m)
    (ι : Type u) [Fintype ι] where
  dim : Fintype.card ι + 2 < m
  P : Matrix C.W C.W V.D
  eqn : (toWorld V).mapMatrix P = (C.stalk (world V)).projector hω u (Fintype.card ι)
  rank : finrank V.D (LinearMap.range P.toLin') = Fintype.card ι

namespace Projected
variable [CharZero V.D] (U : Projected C V hω hu ι)
    (T : Etale C π V) (ht : RootTrace m K)

def basis : Frame U.P ι :=
  Classical.choice (frame_of_rank (C.is_idempotent (hu:=hu) U.dim U.P U.eqn) U.rank)

include ht in
omit [LinearOrder ι] [CharZero V.D] in
theorem commutes (g : Γ) : T.r g * U.P = U.P * T.r g :=
  C.stable (hu:=hu) U.dim U.P U.eqn T ht g

omit [LinearOrder ι] [CharZero V.D] [Fact p.Prime] in
theorem cup : U.Pᵀ * (formAt V.D C.Q).val = (formAt V.D C.Q).val * U.P :=
  C.self_adjoint (hu:=hu) U.dim U.P U.eqn

theorem continuous (n : ℕ) : IsLocallyConstant fun g ↦
    (Polar.πn (maximalIdeal V.D) n).mapMatrix (U.basis.cut T.r (U.commutes T ht) g).val := by
  let f := Polar.πn (maximalIdeal V.D) n
  have he : (fun g ↦ f.mapMatrix (U.basis.cut T.r (U.commutes T ht) g).val) =
      fun g ↦ U.basis.L.map f * f.mapMatrix (T.r g) * U.basis.U.map f := by
    funext g
    rw [Frame.cut_apply,RingHom.mapMatrix_apply,Matrix.map_mul,Matrix.map_mul]
    rfl
  rw [he]
  exact (T.continuous n).comp (fun M ↦ U.basis.L.map f * M * U.basis.U.map f)

def original : Untwisted π ι V m where
  κ := T.κ
  r := U.basis.cut T.r (U.commutes T ht)
  J := U.basis.perfect _ U.cup
  skew := U.basis.skew _ U.cup (skewAt V.D C.skew)
  form g := U.basis.similitude _ U.cup T.r (U.commutes T ht) g _ (T.sim g)
  continuous := U.continuous T ht

end Projected
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.ProjectedCharacterAtEitherPrime
section



/-! # A character basis from integral Betti cohomology and the arithmetic action -/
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
variable {C : Betti m K} {ω : AlgebraicClosure K} {u : (world V)ˣ}
    {hω : IsPrimitiveRoot ω m} {hu : IsPrimitiveRoot u m}
namespace Projected
variable [CharZero V.D] (U : Projected C V hω hu ι)
    (T : Etale C π V) (ht : RootTrace m K)

abbrev R := C.flipData hω hu U.dim

def extended : Frame U.R.idempotent ι where
  U := U.basis.U.map (toWorld V)
  L := U.basis.L.map (toWorld V)
  ul := by
    rw [← Matrix.map_mul,U.basis.ul]
    exact C.identify (hu:=hu) U.dim U.P U.eqn
  lu := by
    rw [← Matrix.map_mul,U.basis.lu]
    exact map_one (toWorld V).mapMatrix

theorem columns (g : Γ) :
    T.action g * U.extended.U =
      U.extended.U * (toWorld V).mapMatrix ((U.original T ht).r g).val := by
  have h := congrArg (fun M ↦ M.map (toWorld V)) (U.basis.cut_columns T.r (U.commutes T ht) g)
  dsimp only at h
  rw [Matrix.map_mul,Matrix.map_mul] at h
  exact h

include ht in
omit [CharZero V.D] in
theorem side (g : Γ) :
    (∀ d, (C.stalk (world V)).ρ d * T.action g = T.action g * (C.stalk (world V)).ρ d) ∨
    (∀ d, (C.stalk (world V)).ρ d * T.action g = T.action g * (C.stalk (world V)).ρ d⁻¹) := by
  obtain ⟨δ,h⟩ := T.covariant ht g
  by_cases hd : δ = 1
  · left
    intro d
    rw [h,if_pos hd]
  right
  intro d
  rw [h,if_neg hd,inv_inv]

variable [NumberField K]

def component : (U.original T ht).CharacterSpace hω hu where
  C := C.stalk (world V)
  r := T.action
  j := U.R.diagonalBasis U.extended
  commutes := T.permutes
  transport g := U.R.diagonal_transport U.extended _ _
    (T.permutes g) (U.columns T ht g) (side T ht g)

end Projected
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.IsometriesOnProjectedBetti
section


/-! # Isometries of the Betti image without a choice of basis -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 390000
variable {W ι k k' Δ : Type u} [Fintype W] [Fintype ι] [DecidableEq ι]
    [CommRing k] [CommRing k'] [Group Δ]

/-- An isometry of the image, precomposed with the projector and
postcomposed with the inclusion in the full cohomology group. -/
def OnImage (Q P H : Matrix W W k) : Prop :=
  P * H = H ∧ H * P = H ∧ Hᵀ * Q * H = Pᵀ * Q * P

theorem from_coordinates {P : Matrix W W k} (F : Frame P ι) (Q : Matrix W W k)
    (a : Matrix ι ι k) (ha : aᵀ * (F.Uᵀ * Q * F.U) * a = F.Uᵀ * Q * F.U) :
    OnImage Q P (F.U * a * F.L) := by
  refine ⟨?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Parts.fix_left]
  · rw [Matrix.mul_assoc,Parts.fix_right]
  rw [transpose_mul,transpose_mul]
  conv_rhs => rw [← F.ul,transpose_mul]
  have h := congrArg (fun T ↦ F.Lᵀ * T * F.L) ha
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

theorem back_to_coordinates {P : Matrix W W k} (F : Frame P ι) {a : Matrix ι ι k}
    {A : Matrix W W k} (h : A * P = F.U * a * F.L) :
    F.L * A * F.U = a := by
  have e := congrArg (fun T ↦ F.L * T * F.U) h
  dsimp only at e
  rw [← Matrix.mul_assoc F.L A,Matrix.mul_assoc _ P,Parts.fix_left,
    ← Matrix.mul_assoc F.L,← Matrix.mul_assoc F.L,F.lu,Matrix.one_mul,
    Matrix.mul_assoc a F.L,F.lu,Matrix.mul_one] at e
  exact e

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.ProductOfProjectedBetti
section


/-! # Two isometries over the square-free coefficient quotient -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 390000
variable {W ι k k' Δ : Type u} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
    [CommRing k] [CommRing k'] [Group Δ]

def both (M : Matrix W W k) (N : Matrix W W k') :=
  Matrix.of (fun i j ↦ (M i j,N i j))

theorem prod_ext {A B : Matrix W W (k × k')}
    (h : (RingHom.fst k k').mapMatrix A = (RingHom.fst k k').mapMatrix B)
    (e : (RingHom.snd k k').mapMatrix A = (RingHom.snd k k').mapMatrix B) : A = B :=
  Matrix.ext (fun i j ↦ Prod.ext (congrFun (congrFun h i) j) (congrFun (congrFun e i) j))

theorem both_mul (A B : Matrix W W k) (C D : Matrix W W k') :
    both A C * both B D = both (A * B) (C * D) := by
  apply prod_ext <;> rw [map_mul] <;> rfl

omit [Fintype W] [DecidableEq W] [CommRing k] [CommRing k'] in
theorem both_t (A : Matrix W W k) (C : Matrix W W k') :
    (both A C)ᵀ = both Aᵀ Cᵀ := rfl

theorem both_cast (A : Matrix W W ℤ) :
    (Int.castRingHom (k × k')).mapMatrix A =
    both ((Int.castRingHom k).mapMatrix A) ((Int.castRingHom k').mapMatrix A) := by
  apply prod_ext
  · ext i j
    exact map_intCast (RingHom.fst k k') (A i j)
  · ext i j
    exact map_intCast (RingHom.snd k k') (A i j)

omit [DecidableEq W] in
theorem OnImage.combine {P H Q : Matrix W W k} {P' H' Q' : Matrix W W k'}
    (h : OnImage Q P H) (h' : OnImage Q' P' H') :
    OnImage (both Q Q') (both P P') (both H H') := by
  letI : DecidableEq W := Classical.decEq _
  exact ⟨by rw [both_mul,h.1,h'.1],by rw [both_mul,h.2.1,h'.2.1],by
    rw [both_t,both_t,both_mul,both_mul,both_mul,both_mul,h.2.2,h'.2.2]⟩

/-- BLGHT, Corollary 4.8, in terms of endomorphisms of the image
of the real projector over one square-free quotient. -/
def BettiSurjective (Q : GL W ℤ) (P : Matrix W W k) (r : Δ →* Matrix W W ℤ) : Prop :=
  ∀ H, OnImage (formAt k Q).val P H → ∃ g, bettiAt k r g * P = H

theorem BettiSurjective.separate {Q : GL W ℤ} {P H : Matrix W W k} {P' H' : Matrix W W k'}
    {r : Δ →* Matrix W W ℤ} (s : BettiSurjective Q (both P P') r)
    (h : OnImage (formAt k Q).val P H) (h' : OnImage (formAt k' Q).val P' H') :
    ∃ g, bettiAt k r g * P = H ∧ bettiAt k' r g * P' = H' := by
  have q : (formAt (k × k') Q).val = both (formAt k Q).val (formAt k' Q).val :=
    both_cast Q.val
  obtain ⟨g,hg⟩ := s (both H H') (by rw [q];exact h.combine h')
  have ha : bettiAt (k × k') r g = both (bettiAt k r g) (bettiAt k' r g) :=
    both_cast (r g)
  rw [ha,both_mul] at hg
  exact ⟨g,congrArg (RingHom.fst k k').mapMatrix hg,congrArg (RingHom.snd k k').mapMatrix hg⟩

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end
