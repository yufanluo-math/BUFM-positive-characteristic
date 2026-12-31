import CartanPowers
import CoreBatch00642
import CoreBatch10006





/-! # Contraction of a unipotent rectangle for a prescribed congruence subgroup -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Matrix Control Control.Panel
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}

open TriangularLevel Adeles.IwahoriFixed

theorem gain (d : P.Valuation) (m : ℕ) (x : P.F) :
    ∃ n : ℕ, ∀ z : ℤ, (n:ℤ) ≤ z →
      congruent P.O P.π m ((P.uniformizer^z).val * x) := by
  by_cases hx : x = 0
  · exact ⟨0,fun z _ ↦ ⟨0,P.O.zero_mem,by rw [hx,mul_zero,mul_zero]⟩⟩
  let u := Units.mk0 x hx
  refine ⟨(m - d.order u : ℤ).toNat,fun z hz ↦ ?_⟩
  let y := P.uniformizer ^ (z-m) * u
  have hy : y.val ∈ P.O := by
    rw [d.integral_iff]
    unfold y
    rw [d.mul,d.toDiscrete.pow]
    omega
  refine ⟨y.val,hy,?_⟩
  have he : P.uniformizer^z * u = P.uniformizer^m * y := by
    unfold y
    rw [← mul_assoc,← zpow_natCast,← _root_.zpow_add,show (m:ℤ)+(z-m)=z by omega]
  have ht := congrArg Units.val he
  rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val] at ht
  exact ht

theorem contracts (d : P.Valuation) {S : Set ι} {x : GL ι P.F} (h : Rectangular (P:=P) S x)
    (m : ℕ) : ∃ n : ℕ, ∀ a : ι → ℤ, Gap a S n →
      NearOne P.O P.π m (diagPower P a * x * (diagPower P a)⁻¹) := by
  choose n hn using fun i j ↦ gain d m (x.val i j)
  refine ⟨Finset.univ.sup (fun i ↦ Finset.univ.sup (n i)),fun a ha i j ↦ ?_⟩
  rw [diagPower_conj]
  by_cases e : i = j
  · subst j
    rw [h.1 i,sub_self,zpow_zero,Units.val_one,mul_one,Matrix.one_apply_eq,sub_self]
    exact ⟨0,P.O.zero_mem,(mul_zero _).symm⟩
  rw [Matrix.one_apply_ne e,sub_zero]
  by_cases hz : x.val i j = 0
  · rw [hz,mul_zero]
    exact ⟨0,P.O.zero_mem,(mul_zero _).symm⟩
  obtain ⟨hi,hj⟩ := h.2 i j e hz
  apply hn
  have le : n i j ≤ Finset.univ.sup (fun i ↦ Finset.univ.sup (n i)) :=
    (Finset.le_sup (f:=n i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i ↦ Finset.univ.sup (n i)) (Finset.mem_univ i))
  exact ha.weaken le i hi j hj

end BUFM.Jacquet.Factors
end
