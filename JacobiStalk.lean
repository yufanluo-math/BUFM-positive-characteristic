import CoreBatch19307
import JacobiPurity
import CoreBatch19350
import CrystallineSpecialization
import SimpleSlopeMinors

/-! # From the split Fermat eigensystem to crystalline columns on the actual Galois stalk -/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4300
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace Jacobi
namespace Archimedean
open BUFM.PositiveBG SinglePlace.Hodge.TateFixed
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary

open AtCoefficient.PrimitiveDescent
variable {J K L : Type u} [Fintype J] [Field K] [Field L] [CharZero L] [IsAlgClosed L]
  {m : ℕ} [NeZero m] {p : ℕ} [Fact p.Prime]
  (j : K →+* L) (b : ℚ_[p] →+* L)
  (ρ : rootsOfUnity m K ≃* rootsOfUnity m (Section.residue.{u} p))
  (δ : L →+* A p)
  (hs : m ∣ p-1) (hc : Fintype.card J = m)

include δ hc in
theorem pure_split {n : Characters J m → ℕ} {a : Characters J m → ℤ_[p]ˣ}
    (h : ∀ t : Characters J m, down p (Section.splitScalar (b.comp (down p).toRingHom) j hs ρ t)
      = slope_eigenvalue (a t) (n t)) : same_weight a n := by
  let r := algebraMap (ULift.{u} (ZMod p)) (Section.residue.{u} p)
  have hd : m ∣ Fintype.card (ULift.{u} (ZMod p)) - 1 := by
    simpa only [Fintype.card_ulift,ZMod.card] using hs
  refine pure ULift.ringEquiv r j ρ δ b hd hc ?_
  intro t
  rw [← h]
  exact Section.scalar_map (b.comp (down p).toRingHom) j hs ρ (RingHom.id L) t

end Archimedean
end Jacobi
end BUFM.PoleProof
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4300
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace Jacobi
namespace Archimedean
open BUFM.PositiveBG SinglePlace.Hodge.TateFixed
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open BUFM.Reduction BUFM.Primes
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ordinary Ordinary.LocalFrobenius
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {z : Primes.Frobenius K} {h : Primes.below z.v = p} (d : Position (localPoint z h))
  {a : ℤ_[p]ˣ} {ψ : decomp z.w →* ℤ_[p]ˣ}

theorem prescribed (hχ : characterAt (z:=z) ψ a) :
    ∃ x : (W₀ p)ˣ, WittVector.frobenius x.val = Constants.base p a.val * x.val ∧
      ∀ g : decomp z.w, WittVector.map (Constants.residueAction (d.lift g)) x.val =
        Constants.base p (ψ g).val * x.val := by
  haveI : IsAlgClosed (residueClosure p) := residue_closed
  obtain ⟨x,hx⟩ := Ordinary.rotation (Units.map (Constants.base p).toMonoidHom a)
  exact ⟨x,hx,on_all d ψ x.val hχ.1 hχ.2.1 (a:=a) hx hχ.2.2⟩

theorem twist_eq (ψ : decomp z.w →* ℤ_[p]ˣ) (n : ℕ) (g : decomp z.w) :
    AtCrystal.twist z (ψ g) n g = multiplier d ψ n g := by
  have he : (↑(χ (d.lift g)).val : ℚ_[p]) = (localEpsilon d.lift g).val := rfl
  rw [AtCrystal.twist,multiplier,← he,d.cyclotomic]
  rfl

variable {W I : Type u} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {r : GK K →* Matrix W W ℤ_[p]} {X : Matrix W I ℚ_[p]}
  {n : I → ℕ} {u : I → ℤ_[p]ˣ}

theorem from_unramified (hw : same_weight u n)
    (hψ : ∀ i, ∃ ψ : decomp z.w →* ℤ_[p]ˣ, characterAt (z:=z) ψ (u i) ∧
      ∀ (g : decomp z.w) j, ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g.val) * X) j i *
        multiplier d ψ (n i) g = X j i) :
    AtCrystal.columns r h X n := by
  choose ψ hu hg using hψ
  choose x hx hs using fun i ↦ prescribed d (hu i)
  refine ⟨d,u,x,hw,hx,fun g i ↦ ⟨ψ i g,(hu i).2.1 g,hs i g,?_⟩⟩
  intro j
  rw [twist_eq d (ψ i)]
  exact hg i g j

end Archimedean
end Jacobi
end BUFM.PoleProof
end



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4300
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace Jacobi
namespace Archimedean
open BUFM.PositiveBG SinglePlace.Hodge.TateFixed
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary
open BUFM.Reduction BUFM.Primes
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ordinary Ordinary.LocalFrobenius
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {z : Primes.Frobenius K} {h : Primes.below z.v = p} (d : Position (localPoint z h))
  {a : ℤ_[p]ˣ} {ψ : decomp z.w →* ℤ_[p]ˣ}

open AtCoefficient.PrimitiveDescent
variable {J M L W : Type u} [Fintype J] [Field M] [Field L] [CharZero L] [IsAlgClosed L]
  [Fintype W] [DecidableEq W] {m : ℕ} [NeZero m]
  (j : M →+* L) (b : ℚ_[p] →+* L)
  (ρ : rootsOfUnity m M ≃* rootsOfUnity m (Section.residue.{u} p))
  (δ : L →+* A p) (hs : m ∣ p-1) (hc : Fintype.card J = m)
  {X : Matrix W (Characters J m) ℚ_[p]} {Y : Matrix (Characters J m) W ℚ_[p]}
  {D R : Matrix W W ℚ_[p]} {r : GK K →* Matrix W W ℤ_[p]}
  {n : Characters J m → ℕ}

include δ hc in
theorem at_split {l w : ℕ}
    (hX : X * Y = 1) (hY : Y * X = 1)
    (hD : D * X = X * Matrix.diagonal (fun i ↦
      down p (Section.splitScalar (b.comp (down p).toRingHom) j hs ρ i)))
    (he : ∀ i : Characters J m, ∃ (u : ℤ_[p]ˣ) (ψ : decomp z.w →* ℤ_[p]ˣ),
      characterAt (z:=z) ψ u ∧
      down p (Section.splitScalar (b.comp (down p).toRingHom) j hs ρ i) =
        Ordinary.eigenvalue u (n i) ∧
      ∀ (g : decomp z.w) t, ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g.val) * X) t i *
        multiplier d ψ (n i) g = X t i)
    {V : Matrix W (Fin l) ℚ_[p]} {C : Matrix (Fin l) W ℚ_[p]}
    {u : Fin l → ℤ_[p]ˣ} (hR : V * C = R)
    (hV : D * V = V * Matrix.diagonal fun i ↦
      algebraMap ℤ_[p] ℚ_[p] (u i).val * (p:ℚ_[p])^(w+i.val)) :
    Label.minors n (Y * R * X) ∧ AtCrystal.columns r h X n := by
  choose a ψ hψ ha hr using he
  have hw := pure_split j b ρ δ hs hc (n:=n) (a:=a) ha
  refine ⟨?_,from_unramified d hw (fun i ↦ ⟨ψ i,hψ i,hr i⟩)⟩
  have ha' := funext ha
  rw [ha'] at hD
  exact TowerAction.slope_minors (u:=a) (v:=u) (w:=fun i : Fin l ↦ w + i.val)
    hX hY hD hV hR (fun i j hij ↦ Fin.ext (Nat.add_left_cancel hij))

end Archimedean
end Jacobi
end BUFM.PoleProof
end



#print axioms BUFM.PoleProof.Jacobi.Archimedean.pure_split

#print axioms BUFM.PoleProof.Jacobi.Archimedean.from_unramified

#print axioms BUFM.PoleProof.Jacobi.Archimedean.at_split

