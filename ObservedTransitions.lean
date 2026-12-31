import TransitionMaps



/-! # Descent of the coefficient reductions from observations on separate covers -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}




/-- The common action matches each of the original labelled covers. -/
theorem Labelled.concordance (Y : ∀ a : ℕ, 0 < a → Labelled P c B p a)
    (E : Chebotarev L) (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n)
    (hy : ∀ a ha, (Y a ha).observed D r) :
    ∃ R : GK L → Matrix W W ℤ_[p], AtEach P c B R ∧
      ∀ a ha g, truncation p a (R g) = truncation p a ((Y a ha).lifts g) := by
  let F := fun (a : ℕ) (x : GK L → Matrix W W ℤ_[p]) (_ : Sample P c B x a) ↦
    ∀ (ha : 0 < a) g, truncation p a (x g) = truncation p a ((Y a ha).lifts g)
  have s : SingleSamples D r P c B p F := by
    intro a ha
    let X := Y a ha
    exact ⟨X.lifts,X.asSample (X.extend E (hy a ha).1),Labelled.fits (hy a ha),
      fun _ _ ↦ rfl⟩
  have q := s.pair E hρ hz hp (fun _ e h ha g ↦ (e g).trans (h ha g))
  obtain ⟨R,_,u,v⟩ := q.assemble E hρ hz
  refine ⟨R,u,fun a ha g ↦ ?_⟩
  obtain ⟨x,hx,Z,hZ⟩ := v a ha
  exact (hx g).trans (hZ ha g)

open ResidueColumns

theorem Levels.fits.transitions {T : Levels β V p} (e : T.fits D r)
    (P : PointedLine L m) (g₀ : Compass.AnalyticAt β m) (h : 2 < m) (hv : V.Acts M)
    (E : Chebotarev L) (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n) : T.Transitions := by
  let Y := fun a ha ↦ ((T a ha).over P g₀ h).asLabelled hv
  have hy (a) (ha : 0 < a) : (Y a ha).observed D r :=
    (T a ha).transfer P g₀ h (e a ha)
  obtain ⟨R,H,u⟩ := Labelled.concordance Y E hρ hz hp hy
  let Z := fun a ha ↦ ((Y a ha).asSample ((Y a ha).extend E (hy a ha).1)).moveSection (u a ha)
  have hz₀ (a ha v) : P.paths.zero.atPoint (Z a ha).Y ((Z a ha).j v) = (T a ha).zero v :=
    (P.paths.zero.atPoint _).apply_symm_apply _
  intro a b ha hb hab
  obtain ⟨f,hf⟩ := (Z a ha).reduction (Z b hb) H ((Compass.standard P g₀ h).realize.dense P) hab
  refine ⟨f,fun v ↦ ?_⟩
  have he := P.paths.zero.natural f ((Z b hb).j v)
  rw [hf,hz₀,hz₀] at he
  exact he.symm
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end
