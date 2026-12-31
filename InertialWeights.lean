import LeadingWeight
import LocalSpecialization

/-! # Inertial weights after simultaneous specialization -/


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

namespace Leading
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime]
    (D : Cp.{0} ℓ)
    {I : Type u₁} [Fintype I] (n : I → ℕ)
    (R : SinglePlace.Hodge.TateFixed.G ℓ → Matrix I I D.C)
    (d : ℤ)


theorem germ_local (f : AlgebraicClosure k →+* A ℓ) : Germ (fun g ↦ g ∈ localGroup f) := by
  let t := f.comp (algebraMap k (AlgebraicClosure k))
  let b := Module.finBasis ℚ k
  let S := Finset.univ.image (fun i ↦ t (b i))
  refine ⟨S,fun g hg ↦ ?_⟩
  let s := g.toRingEquiv.toRingHom.comp t
  have he : s.toRatAlgHom.toLinearMap = t.toRatAlgHom.toLinearMap := by
    apply b.ext
    intro i
    exact hg _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact fun x ↦ LinearMap.congr_fun he x

def read (f : AlgebraicClosure k →+* A ℓ) (g : G ℓ) : GK k :=
  if hg : g ∈ localGroup f then atEmbedding f ⟨g,hg⟩ else 1

theorem read_mem {f : AlgebraicClosure k →+* A ℓ} {g : G ℓ} (hg : g ∈ localGroup f) :
    read f g = atEmbedding f ⟨g,hg⟩ := dif_pos hg

def scalars : ℚ_[ℓ] →+* D.C := (emb D).comp (algebraMap ℚ_[ℓ] (A ℓ))

theorem rational_eq (g : G ℓ) (n : ℕ) :
    rational D g (n:ℤ) = scalars D ((χ g).val : ℚ_[ℓ]) ^ n := by
  rw [rational,zpow_natCast,Units.val_pow_eq_pow_val,map_pow,map_pow]
  rfl

end Leading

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

open SinglePlace.Hodge.TateFixed.Inertial Leading

def inertial_law : Prop := ∀ s : localGroup e, Inertia s.val → ∀ i : ι,
  (↑(χ s.val).val : ℚ_[ℓ]) ^ n i * side e a p ρ s i i = 1

def nearby (D : Cp.{0} ℓ) (f : AlgebraicClosure H →+* A ℓ)
    (a : Γ ≃ₜ* Aut (fibre U)) (q : Path U ht) (ρ : Γ →* Matrix ι ι ℚ_[ℓ])
    (d : Γ) (g : G ℓ) :=
  (Leading.scalars D).mapMatrix (ρ (d * Paths.via a q (Leading.read f g) * d⁻¹))

theorem matched.weights (z : matched e a p ρ n f q h) (hc : diagonal e a p ρ)
    (hi : inertial_law (e:=e) (a:=a) (p:=p) (ρ:=ρ) (n:=n)) :
    ∃ d : Γ, Leading.triangular D n (nearby D f a q ρ d) := by
  obtain ⟨d,hd⟩ := z
  obtain ⟨S,hS⟩ := germ_local f
  refine ⟨d,S,?_⟩
  intro g hg
  let u : localGroup f := ⟨g,hS g hg⟩
  let r := Subgroup.inclusion h.le u
  have hv (i j) (hy : n j ≤ n i) :
      nearby D f a q ρ d g i j = Leading.scalars D (side e a p ρ r i j) := by
    unfold nearby
    rw [Leading.read_mem (hS g hg)]
    exact congrArg (Leading.scalars D) (hd u i j hy)
  refine ⟨fun i j hne hy ↦ ?_,fun h₀ i ↦ ?_⟩
  · rw [hv i j hy,hc r i j hne,map_zero]
  · rw [hv i i le_rfl,Leading.rational_eq,← map_pow,← map_mul]
    exact (congrArg (Leading.scalars D) (hi r h₀ i)).trans (map_one _)

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.matched.weights

