import CoreBatch10210
import BUFM.HullOperations




/-! # Representatives preserving a full flag -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

theorem normalMap {G : Type u} [Group G] {x : G} {V : Subgroup G} :
    x ∈ V.normalizer ↔ V.map (MulAut.conj x).toMonoidHom = V := by
  rw [Subgroup.mem_normalizer_iff]
  let e := MulAut.conj x
  constructor
  · intro h
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    exact (Subgroup.mem_map_iff_mem e.injective).trans (h z)
  · intro h y
    have t : e y ∈ V.map e.toMonoidHom ↔ y ∈ V := Subgroup.mem_map_iff_mem e.injective
    change V.map e.toMonoidHom = V at h
    rw [h] at t
    exact t.symm

theorem normalDerived {g : GL ι k} (hg : g ∈ H.normalizer) : g ∈ (derived H).normalizer := by
  apply hull_normalizer
  rw [normalMap,Subgroup.map_commutator,normalMap.mp hg]

theorem triangularRep [IsAlgClosed k] (ha : A ∈ H) (hu : Upper A)
    {w : ι → ℤ} (hw : Supported H w) (hin : Injective w)
    (hadj : ∀ r j, r ⋖ j → A.val r j ≠ 0) {g : GL ι k} (hg : g ∈ H.normalizer) :
    ∃ d ∈ derived H, Upper (d*g) := by
  have h : Near (derived H) (trig ι k) 1 g := by
    simpa using (nearIdentity ha hu hw hin hadj g⁻¹).normalLeft (normalDerived hg)
  obtain ⟨a,h₁,b,h₂,e⟩ := meet (hull_closed _) (par_closed k id)
    (nearIdentity ha hu hw hin hadj g) h
  refine ⟨a,h₁,?_⟩
  rw [e,one_mul]
  exact h₂


end BUFM.SingleBlock.Direct
end
