import SingularCap
import CoreBatch00707




/-! # Capping cycles with cocycles and coboundaries -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}
open FreeAbelianGroup
variable {p q r : ℕ}

theorem vanishes (a : closed X p) : a.val.comp (boundary (p+1)) = 0 :=
  AddMonoidHom.ext fun c ↦ a.prop c

theorem cap_vanish (h : p+q=r) (c : Chain X r) : capChain h 0 c = 0 :=
  (capAt h c).map_zero

theorem cap_closed (h : p+1+(q+1)=r+1) (a : closed X p) (z : cycles X r) :
    boundary q (capChain h a.val z.val) = 0 := by
  have e := cap_boundary (show p+1+q=r by omega) a.val z.val
  rw [show boundary r z.val = 0 from z.prop,map_zero,vanishes a,cap_vanish,zero_add] at e
  have s := congrArg (fun c ↦ sign (p+1) • c) e
  simp only [smul_zero,smul_smul,sign_sq,one_smul] at s
  exact s.symm

def capCycles (h : p+1+(q+1)=r+1) (z : cycles X r) : closed X p →+ cycles X q :=
  ((capAt h z.val).comp (closed X p).subtype).codRestrict _ (fun a ↦ cap_closed h a z)

theorem cap_exact (h : p+1+(q+1)=r+1) (z : cycles X r) (a : Chain X p →+ ℤ) :
    capCycles h z (coboundary p a) ∈ boundaries X q := by
  have w : p+(q+1)=r := by omega
  have e := cap_boundary w a z.val
  rw [show boundary r z.val = 0 from z.prop,map_zero,eq_comm,add_eq_zero_iff_eq_neg] at e
  refine ⟨-(sign p • capChain (lastStep w) a z.val),Subtype.ext ?_⟩
  change boundary (q+1) _ = capChain h (a.comp (boundary p)) z.val
  rw [map_neg,map_zsmul]
  exact e.symm

def capClass (h : p+1+(q+1)=r+1) (z : cycles X r) : Coh X p →+ H X q :=
  QuotientAddGroup.map _ _ (capCycles h z) (by
    rintro _ ⟨a,rfl⟩
    exact cap_exact h z a)

theorem cap_mk (h : p+1+(q+1)=r+1) (z : cycles X r) (a : closed X p) :
    capClass h z (cls p a) = cl q (capCycles h z a) := rfl


end BUFM.Singular.Integral
end
