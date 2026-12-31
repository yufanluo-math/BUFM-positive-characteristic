import TowerSpecialization
import CoreBatch10308
import CoreBatch00300

/-! # Transport of equal-weight minors by inertial conjugation, with tests only at the central fibre -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

open AbovePrime Label
variable (c : T.Tower) {I : Type v} [Fintype I] [DecidableEq I]
  {z : Primes.Frobenius k}
  (M : Spectrum P.identify P.paths.zero (rational P c) I z)

theorem separate (hz : Primes.below z.v = ℓ) {i j : ℕ}
    (h : ∀ g : GK k, g ∈ inertia z.w → (↑(epsilon k ℓ g).val : ℚ_[ℓ]) ^ i =
      (↑(epsilon k ℓ g).val : ℚ_[ℓ]) ^ j) : i = j := by
  have hv : (ℓ : OK k) ∈ z.v.val := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast,← hz]
    exact ringChar.Nat.cast_ringChar
  let μ : GK k →* ℤ_[ℓ]ˣ := (epsilon k ℓ)⁻¹ ^ i
  refine SinglePlace.Induction.exponent_unique (μ:=μ) hv z.frob.1 (fun _ _ ↦ rfl) ?_
  intro g hg
  change (epsilon k ℓ g)⁻¹ ^ i = (epsilon k ℓ g)⁻¹ ^ j
  rw [inv_pow,inv_pow]
  refine congrArg Inv.inv (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  apply IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]
  rw [map_pow,map_pow]
  exact h g hg

theorem conjugated_inertia (s g : GK k) (hg : g ∈ inertia z.w) :
    s⁻¹ * g * s ∈ inertia (z.moved s⁻¹).w := by
  change InertiaAt (z.w.comap (ringAt (s⁻¹)⁻¹)) _
  rw [inv_inv]
  exact move_inertia (s:=s) (fun _ ↦ Iff.rfl) hg

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

open AbovePrime Label
variable (c : T.Tower) {I : Type v} [Fintype I] [DecidableEq I]
  {z : Primes.Frobenius k}
  (M : Spectrum P.identify P.paths.zero (rational P c) I z)

def sigma := Paths.via P.identify P.paths.zero

theorem diagonal_inertia {g : GK k} (hg : g ∈ inertia z.w) :
    M.representation (sigma P g) =
      Matrix.diagonal (fun i ↦ ((↑(epsilon k ℓ g).val : ℚ_[ℓ]) ^ M.weight i)⁻¹) := by
  ext i j
  obtain ⟨d,hd,he,ht⟩ := M.entry ⟨g,inertia_le _ hg⟩ j
  have eq : d = (↑(epsilon k ℓ g).val : ℚ_[ℓ]) ^ M.weight j := he hg
  apply mul_right_cancel₀ hd
  rw [show M.representation (sigma P g) i j * d = _ from ht i]
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq,Matrix.diagonal_apply_eq,← eq,inv_mul_cancel₀ hd]
  rw [Matrix.one_apply_ne h,Matrix.diagonal_apply_ne _ h,zero_mul]

variable (s : GK k)
  (N : Spectrum P.identify P.paths.zero (rational P c) I (z.moved s⁻¹))

def transitionMatrix := M.Y * rational P c (sigma P s) * N.X

theorem commute_inertia (g : GK k) :
    M.representation (sigma P g) * transitionMatrix P c M s N =
      transitionMatrix P c M s N * N.representation (sigma P (s⁻¹ * g * s)) := by
  change (M.Y * rational P c (sigma P g) * M.X) * _ =
    _ * (N.Y * rational P c (sigma P (s⁻¹ * g * s)) * N.X)
  unfold transitionMatrix
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M.X,M.XY,Matrix.one_mul,← Matrix.mul_assoc N.X,N.XY,Matrix.one_mul]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc M.Y _ (rational P c (sigma P s)),← map_mul,← map_mul]
  rw [Matrix.mul_assoc M.Y _ (rational P c (sigma P (s⁻¹ * g * s))),← map_mul,← map_mul]
  rw [← mul_assoc s, mul_inv_cancel_left]

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

open AbovePrime Label
variable (c : T.Tower) {I : Type v} [Fintype I] [DecidableEq I]
  {z : Primes.Frobenius k}
  (M : Spectrum P.identify P.paths.zero (rational P c) I z)

variable (s : GK k)
  (N : Spectrum P.identify P.paths.zero (rational P c) I (z.moved s⁻¹))

theorem weight_preserved (hz : Primes.below z.v = ℓ) (i j : I)
    (h : transitionMatrix P c M s N i j ≠ 0) : M.weight i = N.weight j := by
  apply separate hz
  intro g hg
  have e := commute_inertia P c M s N g
  rw [diagonal_inertia P c M hg,diagonal_inertia P c N (conjugated_inertia s g hg)] at e
  have eh : epsilon k ℓ (s⁻¹ * g * s) = epsilon k ℓ g := by
    rw [map_mul,map_mul,map_inv,mul_comm _ (epsilon k ℓ g),mul_assoc,inv_mul_cancel,mul_one]
  rw [eh] at e
  have ee := congrArg (fun B ↦ B i j) e
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at ee
  exact inv_injective (mul_right_cancel₀ h (ee.trans (mul_comm _ _)))

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

open Label
section
variable {I J D : Type v} [Fintype I] [Fintype J] {R : Type w} [Field R]
    {n : I → ℕ} {m : J → ℕ} {A : Matrix I J R} {B : Matrix J D R}

theorem block_minors (hA : ∀ i j, A i j ≠ 0 → n i = m j) (hB : minors m B) :
    minors n (A * B) := by
  intro i j hij k l
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases ha : A i a = 0
  · rw [ha,zero_mul,zero_mul,zero_mul,mul_zero]
  by_cases hb : A j b = 0
  · rw [hb,zero_mul,mul_zero,zero_mul,zero_mul]
  have he := (hA i a ha).symm.trans (hij.trans (hA j b hb))
  rw [mul_mul_mul_comm, hB a b he k l,mul_comm (A i a) (A j b), mul_mul_mul_comm]
end

theorem row_minors {I : Type v} [Fintype I] {n : I → ℕ} {R : Type w} [Field R]
    {A : Matrix I I R} (h : minors n A) (B : Matrix I I R) : minors n (A * B) := by
  intro i j hij k l
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_mul_mul_comm, h i j hij b a,mul_mul_mul_comm]

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

open AbovePrime Label
variable (c : T.Tower) {I : Type v} [Fintype I] [DecidableEq I]
  {z : Primes.Frobenius k}
  (M : Spectrum P.identify P.paths.zero (rational P c) I z)

variable (s : GK k)
  (N : Spectrum P.identify P.paths.zero (rational P c) I (z.moved s⁻¹))

theorem conjugate_minors (hz : Primes.below z.v = ℓ) (R : Matrix W W ℚ_[ℓ])
    (h : minors N.weight (N.Y * R * N.X)) :
    minors M.weight (M.Y *
      (rational P c (sigma P s) * R * rational P c (sigma P s⁻¹)) * M.X) := by
  let B := N.Y * rational P c (sigma P s⁻¹) * M.X
  have h₁ := block_minors (weight_preserved P c M s N hz) h
  have h₂ := row_minors h₁ B
  unfold transitionMatrix at h₂
  dsimp [B] at h₂
  simp only [Matrix.mul_assoc] at h₂ ⊢
  rw [← Matrix.mul_assoc N.X,N.XY,Matrix.one_mul,← Matrix.mul_assoc N.X,N.XY,
    Matrix.one_mul] at h₂
  exact h₂

def geometric (R : Matrix W W ℚ_[ℓ]) : Prop :=
  ∀ g : P.Γ, P.pr g = 1 → Commute R (rational P c g)

theorem conjugate_projector {R : Matrix W W ℚ_[ℓ]} (h : geometric P c R) (g : P.Γ) :
    (rational P c (sigma P (P.pr g)) * R * rational P c (sigma P (P.pr g)⁻¹)) *
      rational P c g = rational P c g * R := by
  let x := P.pr g
  have hx : P.pr (sigma P x⁻¹ * g) = 1 := by
    rw [map_mul,show P.pr (sigma P x⁻¹) = x⁻¹ from P.sections.proj _,inv_mul_cancel]
  have h₀ := (h _ hx).eq
  rw [map_mul,Matrix.mul_assoc] at h₀
  rw [Matrix.mul_assoc,Matrix.mul_assoc,h₀,← Matrix.mul_assoc,← map_mul,
    ← Matrix.mul_assoc,← map_mul,← map_mul,mul_inv_cancel,map_one,one_mul]

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

open AbovePrime Label
variable (c : T.Tower) {I : Type v} [Fintype I] [DecidableEq I]
  {z : Primes.Frobenius k}
  (M : Spectrum P.identify P.paths.zero (rational P c) I z)

def at_origin (R : Matrix W W ℚ_[ℓ]) (I : Type v) [Fintype I] [DecidableEq I] : Prop :=
  ∀ z : Primes.Frobenius k, Primes.below z.v = ℓ →
    ∃ M : Spectrum P.identify P.paths.zero (rational P c) I z,
      minors M.weight (M.Y * R * M.X)

theorem all_ranks {R : Matrix W W ℚ_[ℓ]} (hg : geometric P c R)
    (h : at_origin P c R I) : condition P.identify P.paths.zero (rational P c) R I := by
  intro z hz
  obtain ⟨M,_⟩ := h z hz
  refine ⟨M, fun g ↦ ?_⟩
  obtain ⟨N,hN⟩ := h (z.moved (P.pr g)⁻¹) hz
  exact ⟨_,conjugate_projector P c hg g,conjugate_minors P c M (P.pr g) N hz R hN⟩

def spectrum_zero (r : GK k →* Matrix W W ℤ_[ℓ]) (R : Matrix W W ℚ_[ℓ]) (I : Type v)
    [Fintype I] [DecidableEq I] : Prop :=
  ∀ z : Primes.Frobenius k, Primes.below z.v = ℓ →
    ∃ (X : Matrix W I ℚ_[ℓ]) (Y : Matrix I W ℚ_[ℓ]) (n : I → ℕ),
      X * Y = 1 ∧ Y * X = 1 ∧ minors n (Y * R * X) ∧
      ∀ (g : decomp z.w) (i : I), ∃ d : ℚ_[ℓ], d ≠ 0 ∧
        (g.val ∈ Primes.inertia z.w → d = (↑(epsilon k ℓ g.val).val : ℚ_[ℓ]) ^ n i) ∧
        ∀ j, ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (r g.val) * X) j i * d = X j i

theorem from_zero {R : Matrix W W ℚ_[ℓ]} {r : GK k →* Matrix W W ℤ_[ℓ]}
    (hr : ∀ g, T.atOrigin g (r g)) (h : spectrum_zero r R I) : at_origin P c R I := by
  have he (g : GK k) : integral P c (sigma P g) = r g := by
    refine positive_ext fun a ha ↦ Matrix.ext_of_mulVec_single fun i ↦ ?_
    exact (origin P c g a ha _).symm.trans (hr g a ha _)
  intro z hz
  obtain ⟨A,B,n,hA,hB,hC,hD⟩ := h z hz
  refine ⟨⟨A,B,hA,hB,n,?_⟩,hC⟩
  intro g i
  specialize hD g i
  rw [← he] at hD
  exact hD

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

variable (c : T.Tower) (s : Compass.AnalyticAt β m) (hm : 2 < m)
  {B : ZMod m → Matrix W W ℤ} (hx : X.Acts B)

theorem smul_source (g : P.Γ) (a : ℕ) (ha : 0 < a) (v) :
    P.identify g • source P (T a ha) v =
      source P (T a ha) (((toZModPow a).mapMatrix (integral P c g)) *ᵥ v) := by
  apply (P.paths.zero.atPoint (object (T a ha))).injective
  rw [source, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact realize P c g a ha v

include hx in
theorem along_circles (i : ZMod m) :
    integral P c (((Compass.standard P s hm).realize.circles P i).val) =
      (Int.castRingHom ℤ_[ℓ]).mapMatrix (B i) := by
  refine positive_ext fun a ha ↦ ?_
  have he : (toZModPow a).mapMatrix ((Int.castRingHom ℤ_[ℓ]).mapMatrix (B i)) =
      (Int.castRingHom (ZMod (ℓ^a))).mapMatrix (B i) := by
    ext u v
    exact map_intCast (toZModPow a) (B i u v)
  rw [he]
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  let Y := (T a ha).over P s hm
  apply Y.generic.injective
  exact (smul_source P c _ a ha _).symm.trans (Y.reduction.circles hx i _)

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

variable (c : T.Tower) (s : Compass.AnalyticAt β m) (hm : 2 < m)
  {B : ZMod m → Matrix W W ℤ} (hx : X.Acts B)

theorem dense_centralizer {L : Type v} (t : L → P.pr.ker) (ht : generates t)
    {R : Matrix W W ℚ_[ℓ]} (hr : ∀ i, Commute R (rational P c (t i).val)) :
    geometric P c R := by
  intro g hg
  let r := rational P c
  have hl : Continuous fun x : P.pr.ker ↦ r x.val :=
    (continuous_matrix (rational_continuous P c)).comp continuous_subtype_val
  apply DenseRange.induction_on (p:=fun x : P.pr.ker ↦ Commute R (r x.val)) ht ⟨g,hg⟩
  · exact isClosed_eq (continuous_const.matrix_mul hl) (hl.matrix_mul continuous_const)
  rintro ⟨t,e⟩
  change R * r t.val = r t.val * R
  induction e using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact hr i
  | one => simp
  | mul x y _ _ hx hy =>
    rw [Subgroup.coe_mul,map_mul,← Matrix.mul_assoc,hx,Matrix.mul_assoc,hy,← Matrix.mul_assoc]
  | inv x _ hx =>
    have e := congrArg (fun z ↦ r x.val⁻¹ * z * r x.val⁻¹) hx
    dsimp only at e
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.mul_one,
      ← Matrix.mul_assoc _ _ R,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul] at e
    exact e.symm

include hx s hm in
theorem from_loops {R : Matrix W W ℚ_[ℓ]}
    (h : ∀ i, Commute R ((Int.castRingHom ℚ_[ℓ]).mapMatrix (B i))) :
    geometric P c R := by
  apply dense_centralizer P c _ ((Compass.standard P s hm).realize.dense P)
  intro i
  change Commute R ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (integral P c _))
  rw [along_circles P c s hm hx]
  have he : (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix ((Int.castRingHom ℤ_[ℓ]).mapMatrix (B i)) =
      (Int.castRingHom ℚ_[ℓ]).mapMatrix (B i) := by
    ext u v
    exact map_intCast (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (B i u v)
  rw [he]
  exact h i

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.Based Matrix IntegralLine IntegralLine.SeparateLevels ResidueColumns PadicInt
open Specialization.RadicalCover.Generic.Splitting
open Meridians.ComplexPoints BUFM.PositiveBG
namespace TowerAction
variable {W : Type u} [Fintype W] [DecidableEq W] {ℓ a b : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure k →+* ℂ} {X : Compass.Integral m W} {T : Levels β X ℓ}
  (P : PointedLine k m) (D : Level β X ℓ a)

variable (c : T.Tower) (s : Compass.AnalyticAt β m) (hm : 2 < m)
  {B : ZMod m → Matrix W W ℤ} (hx : X.Acts B)

open SinglePlace SinglePlace.OrdinaryGrading SinglePlace.Potential Label AbovePrime
variable {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ : ℤ_[ℓ] →+* V.D)
  (R : Matrix W W ℚ_[ℓ])

variable {I : Type v} [Fintype I] [DecidableEq I]
  (hR : ∀ i, Commute R ((Int.castRingHom ℚ_[ℓ]).mapMatrix (B i)))
  {r₀ : GK k →* Matrix W W ℤ_[ℓ]} (hr₀ : ∀ g, T.atOrigin g (r₀ g))
  (hs : spectrum_zero r₀ R I)
include hx s hm hR hr₀ hs in

theorem specialize :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1} {u₀ : FieldView k H}, Close ℓ N t →
      ∀ (η : Between u₀ t ht) (r : GK H →* GL J V.D),
        on_stalk κ R (c.stalk η) r → local_result κ r :=
  let P := (generic_gives_all GenericSets.affine_sites).line k m
  specialization P c κ R (all_ranks P c (from_loops P c s hm hx hR) (from_zero P c hr₀ hs))

include hx s hm hR hr₀ hs in
theorem specialize_over :
    ∃ N : ℕ, ∀ {H F : Type u} [Field H] [NumberField H] [Algebra k H]
      [Field F] [NumberField F] [Algebra H F] [Algebra k F] [IsScalarTower k H F]
      {t : H} {ht : t^m ≠ 1} {u₀ : FieldView k H}, Close ℓ N t →
      ∀ (η : Between u₀ t ht) (Z : FieldView H F) (r : GK F →* GL J V.D),
        on_stalk κ R ((c.stalk η).comp Z.emb) r → local_result κ r :=
  let P := (generic_gives_all GenericSets.affine_sites).line k m
  specialization_over P c κ R (all_ranks P c (from_loops P c s hm hx hR) (from_zero P c hr₀ hs))

end TowerAction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.TowerAction.weight_preserved

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.TowerAction.from_loops

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.TowerAction.specialize

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.TowerAction.specialize_over

