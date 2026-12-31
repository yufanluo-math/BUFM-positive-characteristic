import CoreBatch00664
import CoreBatch00638




/-! # Separating the Thom intersection coordinate from the return map -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
namespace Lattice
open scoped TensorProduct
open Matrix
variable {W : Type v} [Fintype W] [DecidableEq W] (D : Lattice t m J W)

open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {U : Set (Fibre m J)}
    (P : Pair.NormalChart G U (m-3)) (ω : ℤ ≃+ H (Sphere G) (m-3))
    (j : C(Sphere G,Fibre m J)) (Q : Matrix W W ℤ)

/-- The intersection coordinate uses only a normal disk, the oriented
sphere, and the global pairing. -/
def Thom : Prop :=
  ∃ τ : Pair.Relative (interior U)ᶜ (m-3) ≃+ ℤ,
    (τ P.normal = 1 ∨ τ P.normal = -1) ∧ ∀ v : W → ℤ,
      τ (Pair.restrict (interior U)ᶜ (m-3) (D.basis v)) =
        Q.toBilin' v (D.vanishing ω j)

theorem geometric_variation (hs : Pair.SphereClass (m-3))
    {f : C(Fibre m J,Fibre m J)} (hf : Pair.Fixed (interior U)ᶜ f) (h : P.radial f)
    (hj : (Pair.inclusion U).Homotopic (j.comp P.retract)) (hi : D.Thom P ω j Q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ D.Variation ω j Q f ε :=
  D.picard_lefschetz (Pair.NormalChart.transverse h) ω j Q hs hf hj hi
end Lattice

end Pencil
end BUFM.Singular
end
