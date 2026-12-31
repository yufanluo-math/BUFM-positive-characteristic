import EvenFermat



/-! # Period matrices compatible with the real projector -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

theorem weight_unique {a b : ℤ_[p]ˣ} {n m : ℕ}
    (h : Ordinary.eigenvalue a n = Ordinary.eigenvalue b m) : n = m ∧ a = b := by
  have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have ht : n = m := by
    apply (pow_right_strictAnti₀ (norm_pos_iff.mpr hp) padicNormE.norm_p_lt_one).injective
    have ha (u : ℤ_[p]ˣ) : ‖algebraMap ℤ_[p] ℚ_[p] u.val‖ = 1 := PadicInt.norm_units u
    simpa only [Ordinary.eigenvalue,norm_mul,norm_pow,ha,one_mul] using congrArg Norm.norm h
  subst m
  refine ⟨rfl,Units.ext ?_⟩
  exact (IsFractionRing.injective ℤ_[p] ℚ_[p]) (mul_right_cancel₀ (pow_ne_zero n hp) h)

theorem unram_unique {z : Primes.Frobenius K} {ψ ψ' : decomp z.w →* ℤ_[p]ˣ} {a : ℤ_[p]ˣ}
    (h : characterAt ψ a) (h' : characterAt ψ' a) : ψ = ψ' := by
  have ee : group z ≤ (ψ.eqLocus ψ').map (decomp z.w).subtype := by
    refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
    · intro g hg
      let u : decomp z.w := ⟨g,inside z (contains z hg)⟩
      exact ⟨u,(h.2.1 u hg).trans (h'.2.1 u hg).symm,rfl⟩
    · exact ⟨⟨z.φ,frob_decomp z.frob⟩,h.2.2.trans h'.2.2.symm,rfl⟩
  apply MonoidHom.ext
  intro g
  apply Units.ext
  by_contra he
  obtain ⟨j,hj,hne⟩ := approximate_weil z (isOpen_ne_fun h.1 h'.1) g he
  obtain ⟨k,hk,hkj⟩ := ee hj
  have hh : k = j := Subtype.ext hkj
  exact hne (congrArg Units.val (show ψ j = ψ' j from hh ▸ hk))

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

variable {J M : Type u} [Fintype J] [Field M] {m : ℕ} [NeZero m]
    (Y : Lattice M J m)
    (ρ : rootsOfUnity m M ≃* rootsOfUnity m (Section.residue.{u} p))
    (hd : m ∣ p-1)
include hd in
theorem permutation_frob (s : Equiv.Perm J) (P : Matrix Y.W Y.W ℤ)
    (hs : ∀ g, pull Y.action g * P = P * pull Y.action (g ∘ s)) :
    Commute (Fermat.fermatEnd Y (unit_card p _) ρ p) ((Int.castRingHom ℚ_[p]).mapMatrix P) := by
  let t := fun g => Fermat.middle p (Fermat.change J ρ g)
  have hq : Fintype.card (ULift.{u} (ZMod p)) = p := by rw [Fintype.card_ulift,ZMod.card]
  have he (g : J → rootsOfUnity m M) : t (g ∘ s) = t g := by
    have h := Fermat.permutation_lines
      (algebraMap (ULift.{u} (ZMod p)) (Section.residue.{u} p)) (by rw [hq];exact hd)
      s (Fermat.change J ρ g)
    rw [hq] at h
    exact congrArg (fun x : ℕ => Fermat.ambient m p - (x:ℤ)) h
  have hc : Fourier.recover (pull Y.action) t * P = P * Fourier.recover (pull Y.action) t := by
    rw [Fourier.recover,Matrix.sum_mul,Matrix.mul_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr s.symm (Equiv.refl _)) _ _ fun g ↦ ?_
    change t g • pull Y.action g⁻¹ * P = P * (t (g ∘ s) • pull Y.action (g ∘ s)⁻¹)
    rw [Matrix.smul_mul,Matrix.mul_smul,hs,he]
    rfl
  have h := congrArg (Int.castRingHom ℚ_[p]).mapMatrix hc
  rw [map_mul,map_mul] at h
  exact Commute.smul_left (show Commute _ _ from h) _

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open MirrorArithmetic
variable {m : ℕ} [NeZero m] (Y : Reversal m K)
    (ρ : rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m (Section.residue.{u} p))
    (hd : m ∣ p-1)

include hd in
theorem flip_action :
    Commute (actionAt Y ρ p) ((Int.castRingHom ℚ_[p]).mapMatrix Y.J) := by
  let s : Equiv.Perm (ULift.{u} (Fin m)) :=
    Equiv.ulift.trans (Fin.revPerm.trans Equiv.ulift.symm)
  exact permutation_frob Y.L ρ hd s Y.J (fun g => Y.flip (g ∘ ULift.up))

include hd in
theorem symmetry_action (g : Bool × Mirror.diagonals m (AlgebraicClosure K)) :
    Commute (actionAt Y ρ p) ((Int.castRingHom ℚ_[p]).mapMatrix (Y.betti.symmetryMatrix g)) := by
  have h : Commute (actionAt Y ρ p) ((Int.castRingHom ℚ_[p]).mapMatrix (Y.betti.a g.2)) :=
    Fermat.fermatEnd_commutes Y.L _ ρ p (liftedAction g.2)
  rw [RealCohomology.IntegralPencil.Betti.symmetryMatrix]
  split
  · exact h
  · rw [map_mul]
    exact (flip_action Y ρ hd).mul_right h

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open MirrorArithmetic
variable {m : ℕ} [NeZero m] (Y : Reversal m K)
    (ρ : rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m (Section.residue.{u} p))
    (hd : m ∣ p-1)

variable {F : Type u} [Field F] (j : ℚ_[p] →+* F) {ω : AlgebraicClosure K}
  (hω : IsPrimitiveRoot ω m) {a : Fˣ} (ha : IsPrimitiveRoot a m) (n : ℕ)
  (C : RealCohomology.IntegralPencil.Betti m K)

theorem commutes_cut {P : Matrix C.W C.W ℚ_[p]}
    (hc : ∀ g, Commute P ((Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix g))) :
    Commute P (rational_cut C j hd hω ha n) := by
  show _ * _ = _ * _
  apply Matrix.map_injective j.injective
  simp only [Matrix.map_mul,rational_cut_map,Mirror.Stalk.projector]
  apply (Commute.sum_right _ _ _ _).eq
  intro g _
  apply Commute.smul_right
  have e : (C.stalk F).act g =
      ((Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix g)).map j := by
    have h (A : Matrix C.W C.W ℤ) :
        ((Int.castRingHom ℚ_[p]).mapMatrix A).map j = (Int.castRingHom F).mapMatrix A := by
      ext i k
      exact map_intCast j (A i k)
    rw [h,Mirror.Stalk.act,RealCohomology.IntegralPencil.Betti.symmetryMatrix]
    split
    · rfl
    · rw [map_mul]; rfl
  rw [e]
  exact (hc g).map j.mapMatrix

theorem commutes_frob :
    Commute (actionAt Y ρ p) (rational_cut Y.betti j hd hω ha n) :=
  commutes_cut hd j hω ha n Y.betti (symmetry_action Y ρ hd)

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

namespace CrystalMatrix
variable {I W R : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [CommRing R] [Algebra ℚ_[p] R]
    (U : Matrix W I ℚ_[p]) (V : Matrix I W ℚ_[p])
    (hu : U * V = 1) (hv : V * U = 1) (b : I → Rˣ)
local notation "j" => algebraMap ℚ_[p] R

def period : Matrix W W R := U.map j * Matrix.diagonal (fun i => (b i).val) * V.map j

include hv in
theorem along :
    period U V b * U.map j = U.map j * Matrix.diagonal (fun i => (b i).val) := by
  rw [period,Matrix.mul_assoc,← Matrix.map_mul,hv,Matrix.map_one j (map_zero j) (map_one j),
    Matrix.mul_one]

include hu in
theorem cancel_basis (X Y : Matrix W W R) (h : X * U.map j = Y * U.map j) : X = Y := by
  have he := congrArg (· * V.map j) h
  simpa only [Matrix.mul_assoc,← Matrix.map_mul,hu,Matrix.map_one _ (map_zero j) (map_one j),
    Matrix.mul_one] using he

include hu hv in
theorem is_unit : IsUnit (period U V b) := by
  have commute (b : I → Rˣ) : period U V b * period U V (fun i => (b i)⁻¹) = 1 := by
    apply cancel_basis U V hu
    rw [Matrix.mul_assoc,along U V hv,← Matrix.mul_assoc,along U V hv,Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal,Matrix.one_mul]
    simp
  exact ⟨⟨_,period U V (fun i => (b i)⁻¹),commute b,by
    have h := commute (fun i => (b i)⁻¹)
    simpa only [inv_inv] using h⟩,rfl⟩
end CrystalMatrix

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

namespace CrystalMatrix
variable {I W R : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [CommRing R] [Algebra ℚ_[p] R]
    (U : Matrix W I ℚ_[p]) (V : Matrix I W ℚ_[p])
    (hu : U * V = 1) (hv : V * U = 1) (b : I → Rˣ)


variable (x : I → ℚ_[p]) (F P : Matrix W W ℚ_[p])
  (e : F * U = U * Matrix.diagonal x) (h : Commute P F)
include e h hu hv in
theorem spectral (i k : I) (hi : (V * P * U) i k ≠ 0) : x i = x k := by
  have hV : V * F = Matrix.diagonal x * V := by
    calc
      V * F = V * F * (U * V) := by rw [hu,Matrix.mul_one]
      _ = Matrix.diagonal x * V := by
        rw [← Matrix.mul_assoc,Matrix.mul_assoc V F,e,←Matrix.mul_assoc V,hv,Matrix.one_mul]
  have hh : Matrix.diagonal x * (V * P * U) = V * P * U * Matrix.diagonal x := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hV,Matrix.mul_assoc V F,← h.eq]
    simp only [Matrix.mul_assoc,e]
  have he := congrArg (fun M => M i k) hh
  dsimp only at he
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (x i)] at he
  exact mul_left_cancel₀ hi he

include e h hu hv in
theorem commuting (hb : ∀ i k, x i = x k → b i = b k) :
    Commute (P.map (algebraMap ℚ_[p] R)) (period U V b) := by
  have hg : (V * P * U).map (algebraMap ℚ_[p] R) * Matrix.diagonal (fun i => (b i).val) =
      Matrix.diagonal (fun i => (b i).val) * (V * P * U).map (algebraMap ℚ_[p] R) := by
    apply Matrix.ext
    intro i k
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.map_apply]
    by_cases he : (V * P * U) i k = 0
    · rw [he,map_zero,zero_mul,mul_zero]
    rw [hb i k (spectral U V hu hv x F P e h i k he),mul_comm]
  have t := congrArg (fun Z => U.map (algebraMap ℚ_[p] R) * Z * V.map (algebraMap ℚ_[p] R)) hg
  have eq : U.map (algebraMap ℚ_[p] R) * V.map (algebraMap ℚ_[p] R) = 1 := by
    rw [← Matrix.map_mul,hu,Matrix.map_one (algebraMap ℚ_[p] R) (map_zero (algebraMap ℚ_[p] R)) (map_one (algebraMap ℚ_[p] R))]
  simp only [Matrix.map_mul,Matrix.mul_assoc] at t
  rw [←Matrix.mul_assoc (U.map (algebraMap ℚ_[p] R)) (V.map (algebraMap ℚ_[p] R)),eq,Matrix.one_mul,Matrix.mul_one] at t
  unfold Commute SemiconjBy period
  simp only [Matrix.mul_assoc]
  exact t
end CrystalMatrix

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

namespace CrystalMatrix
variable {I W R : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [CommRing R] [Algebra ℚ_[p] R]
    (U : Matrix W I ℚ_[p]) (V : Matrix I W ℚ_[p])
    (hu : U * V = 1) (hv : V * U = 1) (b : I → Rˣ)

variable (φ : R →+* R) (hφ : ∀ a : ℚ_[p], φ ((algebraMap ℚ_[p] R) a) = (algebraMap ℚ_[p] R) a)
  (x : I → ℚ_[p]) (F : Matrix W W ℚ_[p])
  (h : ∀ i, φ (b i).val = (algebraMap ℚ_[p] R) (x i) * (b i).val)

include hφ in
theorem invariant :
    (U.map (algebraMap ℚ_[p] R)).map φ = U.map (algebraMap ℚ_[p] R) := Matrix.ext (fun i k => hφ (U i k))

include hφ hv in
theorem action_along :
    (period U V b).map φ * U.map (algebraMap ℚ_[p] R) =
      U.map (algebraMap ℚ_[p] R) * Matrix.diagonal (fun i => φ (b i).val) := by
  have t := congrArg (fun M => M.map φ) (along U V hv b)
  simpa only [Matrix.map_mul,Matrix.diagonal_map (map_zero φ),invariant U φ hφ] using t

include hφ h hu hv in
theorem phi_matrix (e : F * U = U * Matrix.diagonal x) :
    (period U V b).map φ = period U V b * F.map (algebraMap ℚ_[p] R) := by
  apply cancel_basis U V hu
  rw [action_along U V hv b φ hφ,Matrix.mul_assoc,←Matrix.map_mul,e,Matrix.map_mul,
    ←Matrix.mul_assoc,along U V hv,Matrix.mul_assoc,Matrix.diagonal_map (map_zero (algebraMap ℚ_[p] R)),
    Matrix.diagonal_mul_diagonal]
  congr 2
  apply congrArg Matrix.diagonal
  funext i
  exact (h i).trans (mul_comm _ _)

include hφ h hu hv in
theorem galois_matrix (e : ∀ l i, (F * U) l i * x i = U l i) :
    F.map (algebraMap ℚ_[p] R) * (period U V b).map φ = period U V b := by
  apply cancel_basis U V hu
  rw [Matrix.mul_assoc,action_along U V hv b φ hφ,along U V hv,← Matrix.mul_assoc,←Matrix.map_mul]
  apply Matrix.ext
  intro l i
  rw [Matrix.mul_diagonal,Matrix.mul_diagonal,Matrix.map_apply,Matrix.map_apply,h,
    ←mul_assoc,←map_mul,e]
end CrystalMatrix

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open Logarithm.Change
open LocalModel LocalModel.PeriodField
open LocalModel.ScalarPeriods.FieldData
attribute [local instance] Ground.LogField.base
attribute [local instance] PeriodField.fieldBase
variable {z : Primes.Frobenius K} {hv : Primes.below z.v = p}
    (y : Position (localPoint z hv))
    (T : Ground.Rings.{u}) (ht : T.base.rings.TateFormula p)
    (he : eigenLines y T)

include ht he in
theorem common_period {I : Type u} (x : I → ℚ_[p]) (n : I → ℕ)
    (a : I → ℤ_[p]ˣ) (ψ : I → decomp z.w →* ℤ_[p]ˣ)
    (hψ : ∀ i, characterAt (ψ i) (a i)) (hx : ∀ i, x i = Ordinary.eigenvalue (a i) (n i)) :
    let Z := T.base.rings
    let H := T.atPrime p
    ∃ b : I → (Z.cris p).Rˣ,
      (∀ i k, x i = x k → b i = b k) ∧
      (∀ i, Z.φ p (b i).val = algebraMap ℚ_[p] _ (x i) * (b i).val) ∧
      (∀ i g, (Z.cris p).σ (y.lift g) (b i).val =
        algebraMap ℚ_[p] _ (multiplier y (ψ i) (n i) g) * (b i).val) ∧
      ∀ i, H.V.ι (b i).val ∈ Ordinary.depth H.O.toSubring (H.V.ι (Z.t p).val) (n i) := by
  intro Z H
  let f := fun (m : ℕ) (u : ℤ_[p]ˣ) (χ : decomp z.w →* ℤ_[p]ˣ) (hu : characterAt χ u) =>
    (twisted_line y χ T ht he u m hu).choose
  let b := fun i => f (n i) (a i) (ψ i) (hψ i)
  have hb (i : I) := (twisted_line y (ψ i) T ht he (a i) (n i) (hψ i)).choose_spec
  refine ⟨b,?_,fun i => by rw [hx];exact (hb i).1,fun i => (hb i).2.1,?_⟩
  · intro i k h
    rw [hx,hx] at h
    obtain ⟨hn,ha⟩ := weight_unique h
    have hχ := unram_unique (hψ i) (show characterAt (ψ k) (a i) from ha.symm ▸ hψ k)
    unfold b
    congr 1
    exact hψ i
  intro i
  obtain ⟨u,hu,h₁,_⟩ := (hb i).2.2
  change H.V.ι (b i).val / H.V.ι (Z.t p).val ^ n i ∈ H.O
  change b i = u * Z.t p ^ n i at hu
  rw [hu,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow]
  erw [mul_div_cancel_right₀ _ (pow_ne_zero _ ((Z.t p).isUnit.map H.V.ι).ne_zero)]
  exact h₁

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open Logarithm.Change
open LocalModel LocalModel.PeriodField
open LocalModel.ScalarPeriods.FieldData
attribute [local instance] Ground.LogField.base
attribute [local instance] PeriodField.fieldBase
variable {z : Primes.Frobenius K} {hv : Primes.below z.v = p}
    (y : Position (localPoint z hv))
    (T : Ground.Rings.{u}) (ht : T.base.rings.TateFormula p)
    (he : eigenLines y T)

open CrystalMatrix
variable {I W : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (U : Matrix W I ℚ_[p]) (V : Matrix I W ℚ_[p])
    (hu : U * V = 1) (hw : V * U = 1)
    (x : I → ℚ_[p]) (F P : Matrix W W ℚ_[p]) (S : GL W ℚ_[p])
    (e : F * U = U * Matrix.diagonal x) (h : Commute P F) (hS : Commute P S.val)
    (r s : decomp z.w → Matrix W W ℚ_[p])
    (hs : ∀ g, s g * S.val = S.val * r g)
    (n : I → ℕ) (χ : I → decomp z.w →* ℤ_[p]ˣ)
    (hr : ∀ i g l, (r g * U) l i * multiplier y (χ i) (n i) g = U l i)
    (b : I → (T.base.rings.cris p).Rˣ)

include hu hw e h hS hr hs in
theorem make_matrix
    (hb : ∀ i k, x i = x k → b i = b k)
    (hφ : ∀ i, T.base.rings.φ p (b i).val = algebraMap ℚ_[p] _ (x i) * (b i).val)
    (hg : ∀ i g, (T.base.rings.cris p).σ (y.lift g) (b i).val =
        algebraMap ℚ_[p] _ (multiplier y (χ i) (n i) g) * (b i).val) :
    let Z := T.base.rings
    let B := Z.cris p
    let i := algebraMap ℚ_[p] B.R
    ∃ M : GL W B.R,
      M.val.map (Z.periods.log p).φ.toRingHom = M.val * F.map i ∧
      (∀ g, (s g).map i * M.val.map (B.σ (y.lift g)).toRingEquiv.toRingHom = M.val) ∧
      Commute (P.map i) M.val ∧
      M.val * U.map i = (S.val * U).map i * Matrix.diagonal (fun a => (b a).val) := by
  intro Z B i
  let M := S.val.map i * period U V b
  have hM : IsUnit M := (S.isUnit.map i.mapMatrix).mul (is_unit U V hu hw b)
  let φ : B.R →ₐ[ℚ_[p]] B.R := Z.φ p
  refine ⟨hM.unit,?_,?_,?_,?_⟩
  · change (S.val.map i * period U V b).map φ.toRingHom = M * F.map i
    rw [Matrix.map_mul,CrystalMatrix.invariant S.val φ.toRingHom φ.commutes,
      phi_matrix U V hu hw b φ.toRingHom φ.commutes x F hφ e,← Matrix.mul_assoc]
  · intro g
    let τ := B.σ (y.lift g)
    have ht := galois_matrix U V hu hw b τ.toRingEquiv.toRingHom τ.commutes
      (fun a => multiplier y (χ a) (n a) g) (r g) (fun a => hg a g) (fun l a => hr a g l)
    change (s g).map i * (S.val.map i * period U V b).map τ.toRingEquiv.toRingHom = M
    rw [Matrix.map_mul,CrystalMatrix.invariant S.val τ.toRingEquiv.toRingHom τ.commutes,←Matrix.mul_assoc,← Matrix.map_mul,hs,
      Matrix.map_mul,Matrix.mul_assoc,ht]
  · exact (hS.map i.mapMatrix).mul_right (commuting U V hu hw b x F P e h hb)
  · change (S.val.map i * period U V b) * U.map i = _
    rw [Matrix.mul_assoc,along U V hw,Matrix.map_mul,Matrix.mul_assoc]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
open BUFM.Singular.Central BUFM.Singular BUFM.Singular.Integral
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open General RealCohomology.IntegralPencil PositiveBG.CharacterPair
open PositiveBG.Hypersurface GoodPencil
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 1000000

open Logarithm.Change
open LocalModel LocalModel.PeriodField
open LocalModel.ScalarPeriods.FieldData
attribute [local instance] Ground.LogField.base
attribute [local instance] PeriodField.fieldBase
variable {z : Primes.Frobenius K} {hv : Primes.below z.v = p}
    (y : Position (localPoint z hv))
    (T : Ground.Rings.{u}) (ht : T.base.rings.TateFormula p)
    (he : eigenLines y T)

open CrystalMatrix
variable {I W : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (U : Matrix W I ℚ_[p]) (V : Matrix I W ℚ_[p])

variable (S : GL W ℚ_[p]) (b : I → (T.base.rings.cris p).Rˣ)
    (M : Matrix W W (T.base.rings.cris p).R)
    {L : Type u} [Field L] (β : ℚ_[p] →+* L)
    (j : L →+* (T.atPrime p).V.Y)
    (hj : ∀ x, j (β x) = (T.atPrime p).V.ι (algebraMap ℚ_[p] _ x))
    (hm : M * U.map (algebraMap ℚ_[p] _) =
      (S.val * U).map (algebraMap ℚ_[p] _) * Matrix.diagonal (fun a => (b a).val))

include hm hj in
theorem filtered {i : I} (n : ℕ) (l : W)
    (hb : (T.atPrime p).V.ι (b i).val ∈
      depth (T.atPrime p).O.toSubring ((T.atPrime p).V.ι (T.base.rings.t p).val) n) :
    let H := T.atPrime p
    (M.map H.V.ι *ᵥ (j ∘ (U.map β)ᵀ i)) l ∈
      depth H.O.toSubring (H.V.ι (T.base.rings.t p).val) n := by
  intro H
  let Z := T.base.rings
  have e : (M.map H.V.ι *ᵥ (j ∘ (U.map β)ᵀ i)) l =
      H.V.ι ((M * U.map (algebraMap ℚ_[p] (T.base.rings.cris p).R)) l i) := by
    simp only [Matrix.mulVec,dotProduct,Matrix.mul_apply,Function.comp_apply,Matrix.transpose_apply,
      Matrix.map_apply,hj,map_sum,map_mul]
    rfl
  rw [e,hm,Matrix.mul_diagonal,Matrix.map_apply]
  change H.V.ι (algebraMap ℚ_[p] (T.base.rings.cris p).R ((S.val * U) l i) * (b i).val) / H.V.ι (Z.t p).val ^ n ∈ H.O
  erw [map_mul,← Ordinary.ground_scalar H ((S.val * U) l i),mul_div_assoc]
  exact H.O.mul_mem (H.O.algebraMap_mem _) hb

end Local
end Jacobi
end BUFM.PoleProof
end



