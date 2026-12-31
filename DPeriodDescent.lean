import DPeriodWindow


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module
universe u v w z k h
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 190000
variable {K : Type u} {M : Type v} {A : Type w} {D : Type z} {S : Type h}
    [Field K] [Field M] [Field A] [Field D] [CommRing S] [IsDomain S]
    [Algebra K M] [Algebra K A] [Algebra K S] [Module.Finite K M]
    [Algebra.IsSeparable K M] [IsAlgClosed A] {ι : Type k} [Fintype ι]
local notation "Ring₁" => S ⊗[K] M
local notation "R₁" => Ext.right K S M
local notation "L₁" => Ext.left K S M
local notation "E₁" => M →ₐ[K] A

namespace Window
variable {P : Window K M A S D} {i : M →ₐ[K] A} {d x y : S ⊗[K] M} {m : Mˣ} {f : ℕ}
local notation "orb" => Ext.orbit P.φ
local notation "δ" => algebraMap K S

theorem repr_op (b : Basis ι K M) (φ : S →ₐ[K] S) (x : Ring₁) (j : ι) :
    (b.baseChange S).repr (Ext.op M φ x) j = φ ((b.baseChange S).repr x j) :=
  repr_map (b.baseChange S) (b.baseChange S) φ.toRingHom (Ext.op M φ)
    (Ext.op_left _ _) (Ext.of_basis _ _) _ _

theorem commute_coeff (c : K) :
    L₁ (δ c) = R₁ (algebraMap K M c) := by
  change δ c ⊗ₜ[K] (1:M) = (1:S) ⊗ₜ[K] algebraMap K M c
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
  exact TensorProduct.smul_tmul _ _ _

theorem descends (P : Window K M A S D) (b : Basis ι K M)
    (h : Ext.op M P.φ x = x) (hx : ∀ i, P.J i x ∈ P.U) : ∃ c : M, x=R₁ c := by
  obtain ⟨e⟩ := enumerate b A
  have hc (j : ι) : ∃ c : K, (b.baseChange S).repr x j=δ c := by
    apply P.fundamental
    · exact integral_coeff b e P.r P.s P.J P.left P.right P.U P.closure x hx j
    rw [←repr_op,h]
  choose c hc using hc
  refine ⟨∑ j, c j • b j,?_⟩
  conv_lhs => rw [←(b.baseChange S).sum_repr x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc,Algebra.smul_def,Algebra.smul_def,map_mul,commute_coeff,Basis.baseChange_apply]
  rfl

theorem periodic_tensor (P : Window K M A S D) (b : Basis ι K M) (hf : 0 < f)
    (h : Ext.orbit P.φ x f = x)
    (hx : ∀ n i, P.J i (Ext.orbit P.φ x n) ∈ P.U)
    (w : S) (hw : (P.φ^f) w=w) (hb : Bounded P.φ P.r P.U w)
    (hi : Function.Injective (fun i : Fin f ↦ (P.φ^i.val) w))
    (g : S →ₐ[K] S) (hg : ∀ n : ℕ, g ((P.φ^n) w)=(P.φ^n) w) :
    Ext.op M g x=x := by
  obtain ⟨e⟩ := enumerate b A
  apply (b.baseChange S).ext_elem
  intro j
  rw [repr_op]
  apply periodic_action P.fundamental hf _ _ hw hb hi g hg
  · rw [←repr_op]; exact congrArg (fun z ↦ (b.baseChange S).repr z j) h
  intro n
  rw [←repr_op]
  exact integral_coeff b e P.r P.s P.J P.left P.right P.U P.closure _ (hx n) j

#print axioms periodic_tensor

end Window
end BUFM.Periods.DivisionTower
end
