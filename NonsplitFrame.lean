import ModelOfFrame
import CoreBatch10005




/-! # The hyperbolic frame at the nonsplit prime in the quadratic extension -/

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

open PlaceRing Hermitian
namespace Branch
variable (b : Branch J v)


open SignedSatake.Reflection.Hyperbolic

theorem witt_frame (N : ℕ) :
    Nonempty (Coordinates.Frame (panelVal b.place) b.conjugation (ULift.{u} (Fin N)) N) := by
  obtain ⟨A,ha⟩ := b.quasi N
  exact Coordinates.frame (panelVal b.place) b.conjugation (τ₀:=b.star) (A:=A)
    Equiv.ulift.symm (panelCopy b.place).toRingHom (fun x ↦ (b.conjugation_int x).symm) ha

def hyperbolic (N : ℕ) :
    letI := (placeTopology b.place).top
    letI := (placeTopology b.place).ring
    Model (Coordinates.lattice (panel b.place) b.conjugation (ULift.{u} (Fin N))) (N/2) :=
  Coordinates.model (panelVal b.place) (placeTopology b.place) b.residueAction
    (Classical.choice (b.witt_frame N))

end Branch
end Nonsplit

end BUFM.PositiveBG
end
