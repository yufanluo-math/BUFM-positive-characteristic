import FullDiscComparison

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

open Matrix Module SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial Crystalline.Rational OverUnramified
open Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open AbovePrime Division.Fontaine
namespace AtCrystal
variable {ℓ : ℕ} [Fact ℓ.Prime]
  {I : Type u} [Fintype I] [DecidableEq I]
  {W : Type u} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {a : Γ ≃ₜ* Aut (fibre U)} {p : Path U (initial k m)}
  {ρ : Γ →* Matrix I I ℚ_[ℓ]} {n : I → ℕ}
  {e : AlgebraicClosure k →+* A ℓ} {q : Path U ht}
  {v : PointAt H ℓ} (d : Position v)
  {J : Type u} [Fintype J] [LinearOrder J]
  {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ : ℤ_[ℓ] →+* V.D)
  (r : GK H →* GL J V.D)

open Crystalline

theorem all_bases.crystalline {M : Frobenii} {s : GK H → Matrix W W ℤ_[ℓ]}
    (h : all_bases M (fun g ↦ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (s g))) :
    AllPlaces (Rational.theory (period_model M) (model_valid M)).rings κ
      (fun g ↦ κ.mapMatrix (s g)) := by
  intro z w hw
  let d := position (Completion.point z w hw)
  apply invariant_extension _ κ z w hw (fun g ↦ s g.val)
  exact (Completion.transport_basis _ (model_valid M ℓ) d
    (fun g ↦ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (s g.val))).mp (h _)

theorem all_bases.at_primes {M : Frobenii} {s : GK H → Matrix W W ℤ_[ℓ]}
    (h : ∀ (v : atPrime H ℓ) (w : RootIdeal H) (hw : Above w v.val),
      let d := position (Completion.point v w hw)
      Completion.localBasis (period_model M ℓ) d (fun σ ↦
        (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (s (Completion.localMap d σ)))) :
    AllPlaces (Rational.theory (period_model M) (model_valid M)).rings κ
      (fun g ↦ κ.mapMatrix (s g)) := by
  intro z w hw
  let d := position (Completion.point z w hw)
  apply invariant_extension _ κ z w hw (fun g ↦ s g.val)
  exact (Completion.transport_basis _ (model_valid M ℓ) d
    (fun g ↦ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (s g.val))).mp (h z w hw)

end AtCrystal

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end

