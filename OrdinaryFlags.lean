import LocalSpecialization
import CoreBatch10392

/-! # An invariant full flag for every subrepresentation of a specialized system -/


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

open Matrix Module
universe u₁ u₂
variable {I : Type u₁} [Fintype I] {J : Type u} [Fintype J]
  {E : Type u} [Field E] {G : Type u₂} [Group G]
  (n : I → ℕ) (X : (J → E) →ₗ[E] (I → E))
namespace Slices

def key (i : I) := n i * Fintype.card I + (Fintype.equivFin I i).val

theorem key_lt {i j : I} (h : n i < n j) : key n i < key n j := by
  unfold key
  apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
  have g := Nat.mul_le_mul_right (Fintype.card I) (show n i + 1 ≤ n j from h)
  rw [Nat.add_mul,one_mul] at g
  exact (Nat.add_lt_add_left (Fintype.equivFin I i).isLt _).trans_le g

theorem key_reflect {i j : I} (h : key n i ≤ key n j) : n i ≤ n j :=
  le_of_not_gt fun hn ↦ not_lt.mpr h (key_lt n hn)

theorem key_inj : Function.Injective (key n) := by
  intro i j h
  have hs := (key_reflect n h.le).antisymm (key_reflect n h.ge)
  unfold key at h
  rw [hs] at h
  exact (Fintype.equivFin I).injective (Fin.ext (Nat.add_left_cancel h))

def cut (d : ℕ) : Submodule E (J → E) where
  carrier := {v | ∀ i, d ≤ key n i → X v i = 0}
  zero_mem' := by intro i _;rw [map_zero];rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add,Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [map_smul,Pi.smul_apply,hx i hi,smul_zero]

theorem cut_mono : Monotone (cut n X) :=
  fun _ _ h _ hx i hi ↦ hx i (h.trans hi)

theorem cut_zero (hx : Function.Injective X) : cut n X 0 = ⊥ := by
  refine eq_bot_iff.mpr (fun v hv ↦ ?_)
  change v = 0
  apply hx
  rw [map_zero]
  exact funext fun i ↦ hv i (Nat.zero_le _)

end Slices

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

open Matrix Module
universe u₁ u₂
variable {I : Type u₁} [Fintype I] {J : Type u} [Fintype J]
  {E : Type u} [Field E] {G : Type u₂} [Group G]
  (n : I → ℕ) (X : (J → E) →ₗ[E] (I → E))
namespace Slices

theorem cut_step (d : ℕ) :
    finrank E (cut n X (d+1)) ≤ finrank E (cut n X d) + 1 := by
  by_cases h : ∃ i, key n i = d
  · obtain ⟨i,hi⟩ := h
    let f : (cut n X (d+1)) →ₗ[E] E := ((LinearMap.proj i).comp X).domRestrict _
    have hk : LinearMap.ker f ≤ (cut n X d).submoduleOf (cut n X (d+1)) := by
      intro x hx j hj
      rcases hj.eq_or_lt with he|he
      · have ij := key_inj n (hi.trans he)
        subst j
        exact show f x = 0 from hx
      · exact x.property _ he
    have hb := Submodule.finrank_mono hk
    rw [(Submodule.submoduleOfEquivOfLe (cut_mono n X (Nat.le_succ d))).finrank_eq] at hb
    have ha : finrank E (LinearMap.range f) ≤ 1 :=
      (Submodule.finrank_le _).trans (finrank_self E).le
    have hc := f.finrank_range_add_finrank_ker
    omega
  have hb : cut n X (d+1) ≤ cut n X d := by
    intro x hx j hj
    exact hx j (lt_of_le_of_ne hj (fun h' ↦ h ⟨j,h'.symm⟩))
  exact (Submodule.finrank_mono hb).trans (Nat.le_succ _)

theorem end_point (j : ℕ) (hj : j ≤ Fintype.card J) :
    ∃ d : ℕ, j ≤ finrank E (cut n X d) := by
  obtain ⟨M,hM⟩ := Finite.bddAbove_range (key n)
  have ht : cut n X (M+1) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _ i hi
    exact (Nat.not_succ_le_self M (hi.trans (hM ⟨i,rfl⟩))).elim
  refine ⟨M+1,?_⟩
  rw [ht,finrank_top,finrank_pi]
  exact hj

end Slices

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

open Matrix Module
universe u₁ u₂
variable {I : Type u₁} [Fintype I] {J : Type u} [Fintype J]
  {E : Type u} [Field E] {G : Type u₂} [Group G]
  (n : I → ℕ) (X : (J → E) →ₗ[E] (I → E))
namespace Slices

def height (j : ℕ) : ℕ := Nat.find (end_point n X (min j (Fintype.card J)) (min_le_right _ _))

theorem height_mono : Monotone (height n X) := by
  intro i j hij
  exact Nat.find_mono (hp:=end_point n X _ (min_le_right _ _))
    (hq:=end_point n X _ (min_le_right _ _))
    (fun _ h ↦ (min_le_min_right _ hij).trans h)

theorem cut_rank (hx : Function.Injective X) (j : ℕ) (hj : j ≤ Fintype.card J) :
    finrank E (cut n X (height n X j)) = j := by
  let b := end_point n X (min j (Fintype.card J)) (min_le_right _ _)
  have h := Nat.find_spec b
  refine le_antisymm ?_ ((min_eq_left hj).symm.le.trans h)
  change finrank E (cut n X (Nat.find b)) ≤ j
  cases he : Nat.find b with
  | zero => rw [cut_zero n X hx,finrank_bot];exact Nat.zero_le _
  | succ d =>
    have hh := Nat.find_min b (m:=d) (by rw [he];exact Nat.lt_succ_self _)
    rw [min_eq_left hj] at hh
    exact (cut_step n X d).trans (Nat.succ_le_of_lt (not_le.mp hh))

theorem stable {x : J → E} (d : ℕ) (h : x ∈ cut n X d) {y : J → E}
    (R : Matrix I I E) (hr : ∀ i j, i ≠ j → n j ≤ n i → R i j = 0)
    (he : X y = R *ᵥ X x) : y ∈ cut n X d := by
  intro i hi
  rw [he, Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : d ≤ key n j
  · rw [h j hj,mul_zero]
  have hh := (not_le.mp hj).trans_le hi
  rw [hr i j (fun eq ↦ (ne_of_gt hh) (congrArg (key n) eq)) (key_reflect n hh.le),zero_mul]

end Slices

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

open Matrix Module
universe u₁ u₂
variable {I : Type u₁} [Fintype I] {J : Type u} [Fintype J]
  {E : Type u} [Field E] {G : Type u₂} [Group G]
  (n : I → ℕ) (X : (J → E) →ₗ[E] (I → E))
namespace Slices

theorem by_lines {S : Type u} [Group S] [LinearOrder J] (T : S →* GL J E)
    (hx : Function.Injective X) (R : S → Matrix I I E)
    (hr : ∀ g i j, i ≠ j → n j ≤ n i → R g i j = 0)
    (he : ∀ g x, X ((T g).val *ᵥ x) = R g *ᵥ X x) :
    SinglePlace.Potential.ByLines T := by
  apply SinglePlace.Potential.lines
  exact {
    V := fun i ↦ cut n X (height n X i)
    rank := cut_rank n X hx
    mono := fun _ _ hij _ ↦ cut_mono n X (height_mono n X hij)
    stable := fun j _ g x h ↦ stable n X _ h _ (hr g) (he g x)
  }

theorem by_matrix {S : Type u} [Group S] [LinearOrder J] (T : S →* GL J E)
    (B : Matrix I J E) (hx : Function.Injective B.mulVec) (R : S → Matrix I I E)
    (hr : ∀ g i j, i ≠ j → n j ≤ n i → R g i j = 0)
    (he : ∀ g, B * (T g).val = R g * B) :
    SinglePlace.Potential.ByLines T :=
  by_lines n B.mulVecLin T hx R hr fun g x ↦ by
    change B *ᵥ ((T g).val *ᵥ x) = (R g) *ᵥ (B *ᵥ x)
    rw [mulVec_mulVec,mulVec_mulVec,he]

end Slices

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

open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  (e : AlgebraicClosure k →+* A ℓ)

open BUFM.Sen BUFM.Sen.Rational
universe w₁
variable (D : Cp.{0} ℓ)
  {ι : Type w₁} [Fintype ι] [DecidableEq ι]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U)) (p : Path U (initial k m))
  (ρ : Γ →* Matrix ι ι ℚ_[ℓ]) (n : ι → ℕ)

open Matrix
variable {e : AlgebraicClosure k →+* A ℓ} {a : Γ ≃ₜ* Aut (fibre U)}
  {p : Path U (initial k m)} {ρ : Γ →* Matrix ι ι ℚ_[ℓ]} {n : ι → ℕ}
  {f : AlgebraicClosure H →+* A ℓ} {q : Path U ht} {h : LiesOver e f}
  {J S E : Type u} [Fintype J] [LinearOrder J] [Group S] [Field E] (j : ℚ_[ℓ] →+* E)

theorem matched.lines (z : matched e a p ρ n f q h) (hc : diagonal e a p ρ)
    (tr : S → localGroup f) (T : S →* GL J E) (B : Matrix ι J E)
    (hb : Function.Injective B.mulVec)
    (he : ∀ s, B * (T s).val = j.mapMatrix (ρ (Paths.via a q (atEmbedding f (tr s)))) * B) :
    SinglePlace.Potential.ByLines T := by
  obtain ⟨d,hd⟩ := z
  let M := j.mapMatrix (ρ d)
  let R := fun s ↦ j.mapMatrix (ρ (d * Paths.via a q (atEmbedding f (tr s)) * d⁻¹))
  apply Slices.by_matrix n T (M * B) _ R
  · intro s x y hxy hy
    change j (ρ (d * Paths.via a q (atEmbedding f (tr s)) * d⁻¹) x y) = 0
    rw [hd (tr s) x y hy,hc _ _ _ hxy,map_zero]
  · intro s
    have h₁ : R s * M = M * j.mapMatrix (ρ (Paths.via a q (atEmbedding f (tr s)))) := by
      dsimp only [R,M]
      rw [← map_mul,← map_mul,inv_mul_cancel_right,map_mul,map_mul]
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,← h₁,Matrix.mul_assoc]
  · have hu : IsUnit M := ((Group.isUnit d).map ρ).map j.mapMatrix
    intro x y hxy
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hxy
    exact hb (Matrix.mulVec_injective_of_isUnit hu hxy)

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.Slices.by_lines

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.matched.lines

