import OrdinaryFlags
import CoreBatch10358
import DeepSpecialization

/-! # Successive lines over the prolongations of the actual number field -/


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

open BUFM.PositiveBG.Crystalline.Rational SinglePlace.Induction SinglePlace.Potential
  SinglePlace

variable {v : PointAt H ℓ} (d : Position v)

def restrict : decomp v.w →* localGroup d.globalMap :=
  d.lift.codRestrict _ (fun g x ↦ by rw [d.onGlobal,AlgEquiv.commutes])

theorem restriction (g : decomp v.w) :
    atEmbedding d.globalMap (restrict d g) = g.val := by
  apply AlgEquiv.ext
  intro x
  apply d.globalMap.injective
  exact (embedding_apply d.globalMap (restrict d g) x).symm.trans (d.onGlobal g x)

variable {V : Curves.Valuation.{u} ℓ} (b : FractionRing V.D →+* E)
  (r : GK H →* GL J V.D)

def arithmetic_cut (a : Γ ≃ₜ* Aut (fibre U)) (q : Path U ht) (ρ : Γ →* Matrix ι ι ℚ_[ℓ]) :=
  ∃ B : Matrix ι J E, Function.Injective B.mulVec ∧
    ∀ g, B * (scalarExtension b r g).val = j.mapMatrix (ρ (Paths.via a q g)) * B

theorem lines_of_cut {h' : LiesOver e d.globalMap} (z : matched e a p ρ n d.globalMap q h')
    (hc : diagonal e a p ρ) (hb : arithmetic_cut j b r a q ρ) :
    ByLines ((scalarExtension b r).comp (decomp v.w).subtype) := by
  obtain ⟨B,hB,hb⟩ := hb
  exact z.lines j hc (restrict d) _ B hB (fun s ↦ by rw [restriction];exact hb s.val)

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

open BUFM.PositiveBG.Crystalline.Rational SinglePlace.Induction SinglePlace.Potential
  SinglePlace

variable {V : Curves.Valuation.{u} ℓ} (b : FractionRing V.D →+* E)

theorem local_lines (a : Γ ≃ₜ* Aut (fibre U)) (p : Path U (initial k m))
    (R : (k →+* A ℓ) → Γ →* Matrix ι ι ℚ_[ℓ]) (w : (k →+* A ℓ) → ι → ℕ)
    (hc : ∀ i : k →+* A ℓ, diagonal (viewpoint i) a p (R i))
    (hs : ∀ i : k →+* A ℓ, ∃ N, around (viewpoint i) D a p (R i) (w i) N) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1}, Close ℓ N t → ∀ q : Path U ht, ∀ r : GK H →* GL J V.D,
        (∀ i : k →+* A ℓ, arithmetic_cut j b r a q (R i)) → LocalLines b r := by
  obtain ⟨N,hN⟩ := uniform D a p R w hs
  refine ⟨N,?_⟩
  intro H _ _ _ t ht h q r hr z u hu
  let y : PointAt H ℓ := ⟨z.val,u,(not_iff_not.mp Primes.below_ne).mpr z.property,hu⟩
  let d := position y
  let f := d.globalMap
  let i := baseOf k f
  exact lines_of_cut j d b r (hN f (depth_of_small D f h) q) (hc i) (hr i)

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.restriction

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.lines_of_cut

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.local_lines

