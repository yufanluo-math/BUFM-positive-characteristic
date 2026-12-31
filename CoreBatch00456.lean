import BUFM.SingleKernel
import BUFM.HenselBasis
import CoreBatch00136
import CoreBatch00280
import CoreBatch00113
import CoreBatch00402


-- Positive.LowestMonodromyLine
section


/-! # The lowest eigenvalue and invariant images for one monodromy block -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module LinearMap
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {N F : Module.End k V} {q : k}
namespace StringBasis

/-- A vector reaching the last nonzero image spans the kernel.
No splitting field for the Frobenius is needed. -/
theorem first (h : Long N) (hn : 0 < finrank k V) (hf : Function.Injective F)
    (hr : ∀ z, N (F z) = q • F (N z)) :
    ∃ x : k, x ≠ 0 ∧ (∀ y, N y = 0 → F y = x • y) ∧
      ∃ y : V, y ∈ range (N ^ (finrank k V - 1)) ∧ y ≠ 0 ∧ F y = x • y := by
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp (h.lower (finrank k V - 1) (by omega))
  let y := (N ^ (finrank k V - 1)) v
  have hy : y ≠ 0 := hv
  have he : N y = 0 := by
    change (N * N ^ (finrank k V - 1)) v = _
    rw [← pow_succ',Nat.sub_add_cancel hn,h.zero,LinearMap.zero_apply]
  have eq : Submodule.span k {y} = ker N := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_ker.mpr he)
    have h₁ := h.bound 1 hn
    rw [finrank_span_singleton hy]
    rwa [pow_one] at h₁
  have sp (z : V) (hz : N z = 0) : ∃ b : k, b • y = z := by
    apply Submodule.mem_span_singleton.mp
    rw [eq,mem_ker,hz]
  obtain ⟨x,hx⟩ := sp (F y) (by rw [hr,he,map_zero,smul_zero])
  refine ⟨x,fun ha ↦ hy (hf ?_),?_,y,⟨v,rfl⟩,hy,hx.symm⟩
  · rw [← hx,ha,zero_smul,map_zero]
  intro z hz
  obtain ⟨b,rfl⟩ := sp z hz
  rw [map_smul,← hx,smul_comm]

omit [FiniteDimensional k V] in
theorem stable (hq : q ≠ 0) (hr : ∀ z, N (F z) = q • F (N z)) (a : ℕ)
    {z : V} (hz : z ∈ range (N ^ a)) : F z ∈ range (N ^ a) := by
  induction a generalizing z with
  | zero => exact ⟨F z,by rw [pow_zero];rfl⟩
  | succ a ih =>
    obtain ⟨v,rfl⟩ := hz
    rw [pow_succ',Module.End.mul_apply]
    obtain ⟨w,hw⟩ := ih (z:=(N^a) v) ⟨v,rfl⟩
    refine ⟨q⁻¹ • w,?_⟩
    rw [map_smul,Module.End.mul_apply,hw,hr,inv_smul_smul₀ hq]

end StringBasis
end BUFM.SingleBlock

end
end


-- Positive.LiftMonodromyEigenvectors
section


/-! # Lifting eigenvectors through a regular nilpotent operator -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module LinearMap
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {N F : Module.End k V} {q : k}
namespace StringBasis

variable {x a : k}

omit [FiniteDimensional k V] in
theorem lift (hq : q ≠ 0) (hr : ∀ z, N (F z) = q • F (N z))
    (hk : ∀ y, N y = 0 → F y = x • y) (hax : q*a ≠ x) {i : ℕ}
    (h : ∃ y : V, y ∈ range (N ^ (i+1)) ∧ y ≠ 0 ∧ F y = a • y) :
    ∃ y : V, y ∈ range (N ^ i) ∧ y ≠ 0 ∧ F y = (q*a) • y := by
  obtain ⟨_,⟨v,rfl⟩,hy,he⟩ := h
  rw [pow_succ',Module.End.mul_apply] at hy he
  let z := (N^i) v
  have hz : z ∈ range (N ^ i) := ⟨v,rfl⟩
  have hn : N (F z) = (q*a) • N z := by rw [hr,show F (N z) = a • N z from he,smul_smul]
  have ht := hk (F z - (q*a) • z) (by rw [map_sub,hn,map_smul,sub_self])
  refine ⟨F z - x • z,Submodule.sub_mem _ (stable hq hr i hz) (Submodule.smul_mem _ _ hz),?_,?_⟩
  · intro e
    have hne := congrArg N e
    rw [map_sub,hn,map_smul,map_zero,← sub_smul] at hne
    exact (smul_ne_zero (sub_ne_zero.mpr hax) hy) hne
  rw [map_sub,map_smul,smul_sub] at ht
  rw [map_sub,map_smul,smul_sub,sub_eq_iff_eq_add.mp ht]
  module

theorem ladder (h : Long N) (hn : 0 < finrank k V) (hf : Function.Injective F)
    (hq : q ≠ 0) (hd : Function.Injective fun i : ℕ ↦ q^i)
    (hr : ∀ z, N (F z) = q • F (N z)) :
    ∃ x : k, x ≠ 0 ∧ ∀ i < finrank k V, ∃ v, F.HasEigenvector (q^i*x) v := by
  obtain ⟨x,hx,hk,he⟩ := first h hn hf hr
  have up (i : ℕ) (hi : i < finrank k V) :
      ∃ y : V, y ∈ range (N ^ (finrank k V - 1 - i)) ∧ y ≠ 0 ∧ F y = (q^i*x) • y := by
    induction i with
    | zero => simpa only [pow_zero,one_mul,Nat.sub_zero] using he
    | succ i ih =>
      have h₀ := ih (by omega)
      rw [show finrank k V - 1 - i = finrank k V - 1 - (i+1) + 1 by omega] at h₀
      rw [pow_succ',mul_assoc]
      apply lift hq hr hk _ h₀
      intro h₁
      rw [← mul_assoc,← pow_succ'] at h₁
      have eq := hd (show q ^ (i+1) = q ^ 0 from
        mul_right_cancel₀ hx (by rw [h₁,pow_zero,one_mul]))
      omega
  refine ⟨x,hx,fun i hi ↦ ?_⟩
  obtain ⟨y,_,hy,he⟩ := up i hi
  exact ⟨y,Module.End.mem_eigenspace_iff.mpr he,hy⟩

end StringBasis
end BUFM.SingleBlock

end
end


-- Positive.MatrixMonodromyString
section


/-! # The geometric progression in the normalized Weil parameter -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module LinearMap
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {N F : Module.End k V} {q : k}
namespace StringBasis

variable {n : ℕ} {M A : Matrix (Fin n) (Fin n) k}

theorem matrix (hn : 0 < n) (hN : M ^ n = 0) (hl : M ^ (n-1) ≠ 0)
    (hA : IsUnit A) (hq : q ≠ 0) (hd : Function.Injective fun i : ℕ ↦ q^i)
    (hr : M * A = q • (A * M)) :
    ∃ (x : kˣ) (B : GL (Fin n) k), B.inv * A * B.val =
        diagonal (fun i : Fin n ↦ q^i.val * x.val) := by
  let N := Matrix.toLinAlgEquiv' M
  let F := Matrix.toLinAlgEquiv' A
  have dd : finrank k (Fin n → k) = n := by rw [finrank_pi,Fintype.card_fin]
  have h : Long N := by
    constructor
    · rw [dd,show N = Matrix.toLinAlgEquiv' M from rfl,← map_pow,hN,map_zero]
    intro i hi he
    rw [dd] at hi
    apply hl
    apply pow_eq_zero_of_le (show i ≤ n-1 by omega)
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_pow,map_zero]
    exact he
  have hF : Function.Injective F := Matrix.mulVec_injective_iff_isUnit.mpr hA
  have hR (z) : N (F z) = q • F (N z) := by
    simp only [N,F,Matrix.toLinAlgEquiv'_apply,Matrix.mulVec_mulVec,hr,Matrix.smul_mulVec_assoc]
  obtain ⟨x,hx,he⟩ := ladder h (by rwa [dd]) hF hq hd hR
  let d := fun i : Fin n ↦ q^i.val * x
  have hd' : Function.Injective d := fun i j hij ↦ Fin.ext (hd (mul_right_cancel₀ hx hij))
  choose v hv using fun i : Fin n ↦ he i.val (by rw [dd]; exact i.isLt)
  let P := Matrix.of fun i j ↦ v j i
  have hP : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.mp
    (Module.End.eigenvectors_linearIndependent' F d hd' v hv)
  have hm : A * P = P * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (hv j).apply_eq_smul i
  obtain ⟨B,hB⟩ := hP
  refine ⟨Units.mk0 x hx,B,?_⟩
  rw [mul_assoc,hB,hm,← mul_assoc,← hB,B.inv_val,one_mul]
  rfl

end StringBasis
end BUFM.SingleBlock

end
end


-- Positive.PeriodicAtOneEigenvalue
section


/-! # Finite order on a generalized eigenspace in characteristic zero -/
noncomputable section
namespace BUFM.Periods.Weil.FiniteDescent
open Matrix Module LinearMap
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {N F : Module.End k V} {q : k}
variable {x : k} {y z : V}

omit [FiniteDimensional k V]
theorem iterate (hy : F y = x • y) (m : ℕ) : (F ^ m) y = x^m • y := by
  induction m with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ m ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,hy,smul_smul,pow_succ]

theorem second (hy : F y = x • y) (hz : F z = y + x • z) (m : ℕ) :
    (F^(m+1)) z = ((↑(m+1 : ℕ) : k) * x^m) • y + x^(m+1) • z := by
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [pow_succ' F,Module.End.mul_apply,ih,map_add,map_smul,hy,map_smul,hz]
    push_cast
    rw [pow_succ x m,pow_succ x (m+1),pow_succ x m]
    module

theorem periodic [CharZero k] {m : ℕ} (hx : x ≠ 0) (hz : (F^(m+1)) z = z)
    (a : ℕ) (ha : ((F - x • (1 : Module.End k V))^a) z = 0) : F z = x • z := by
  induction a generalizing z with
  | zero =>
    rw [pow_zero] at ha
    change z = 0 at ha
    rw [ha,map_zero,smul_zero]
  | succ a ih =>
    let y := F z - x • z
    have hp : (F^(m+1)) y = y := by
      unfold y
      rw [map_sub,map_smul,← Module.End.mul_apply,← pow_succ,pow_succ' F (m+1),
        Module.End.mul_apply,hz]
    have hy : F y = x • y := by
      apply ih hp
      rw [pow_succ,Module.End.mul_apply] at ha
      exact ha
    by_contra hn
    have hne : y ≠ 0 := sub_ne_zero.mpr hn
    have eq : x^(m+1) = 1 := by
      rw [iterate hy] at hp
      by_contra h
      exact (smul_ne_zero (sub_ne_zero.mpr h) hne) (by rw [sub_smul,hp,one_smul,sub_self])
    rw [second hy (show F z = y + x • z by unfold y; abel),eq,one_smul,add_eq_right] at hz
    exact (smul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m)
      (pow_ne_zero m hx)) hne) hz

end BUFM.Periods.Weil.FiniteDescent

end
end


-- Positive.ScalarOnPeriodicVectors
section



/-! # A scalar characteristic polynomial on the periodic vectors -/
noncomputable section
namespace BUFM.Periods.Weil.FiniteDescent
open Matrix Module LinearMap
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {N F : Module.End k V} {q : k}
variable {x : k} {y z : V}

open Polynomial
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) k}

theorem one_root (h : A.charpoly = (x • (1 : Matrix (Fin n) (Fin n) k)).charpoly) :
    (A - x • (1 : Matrix (Fin n) (Fin n) k))^n = 0 := by
  have hc := Matrix.aeval_self_charpoly A
  rw [h,Matrix.smul_one_eq_diagonal,LocalBasis.diagonal_poly,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,map_pow,map_sub,aeval_X,aeval_C,
    Algebra.algebraMap_eq_smul_one] at hc
  exact hc

theorem periodic_scalar [CharZero k] {m : ℕ} {v : Fin n → k}
    (hx : x ≠ 0) (hm : 0 < m) (he : (A ^ m) *ᵥ v = v)
    (h : A.charpoly = (x • (1 : Matrix (Fin n) (Fin n) k)).charpoly) :
    A *ᵥ v = x • v := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h₁ : ((Matrix.toLinAlgEquiv' A)^(a+1)) v = v := by
    rw [← map_pow,Matrix.toLinAlgEquiv'_apply]
    exact he
  have h₂ := congrArg Matrix.toLinAlgEquiv' (one_root h)
  rw [map_pow,map_sub,map_smul,map_one,map_zero] at h₂
  exact periodic hx h₁ n (by rw [h₂,LinearMap.zero_apply])

end BUFM.Periods.Weil.FiniteDescent

end
end


-- Positive.LiftingAnEigenvectorWithPrescribedImageUnderMonodromy
section


/-! # An eigenvector lift with the prescribed monodromy image -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module LinearMap
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {N F : Module.End k V} {q : k}
namespace StringBasis

variable {x a : k}


omit [FiniteDimensional k V] in
theorem lift_exactly (hq : q ≠ 0) (hr : ∀ z, N (F z) = q • F (N z))
    (hk : ∀ y, N y = 0 → F y = x • y) (hax : q*a ≠ x) {i : ℕ}
    {y : V} (hy : y ∈ range (N ^ (i+1))) (he : F y = a • y) :
    ∃ w : V, w ∈ range (N ^ i) ∧ N w = y ∧ F w = (q*a) • w := by
  obtain ⟨v,rfl⟩ := hy
  rw [pow_succ',Module.End.mul_apply] at he ⊢
  let z := (N^i) v
  have hz : z ∈ range (N ^ i) := ⟨v,rfl⟩
  have hn : N (F z) = (q*a) • N z := by rw [hr,show F (N z) = a • N z from he,smul_smul]
  have ht := hk (F z - (q*a) • z) (by rw [map_sub,hn,map_smul,sub_self])
  have hf : F (F z - x • z) = (q*a) • (F z - x • z) := by
    rw [map_sub,map_smul,smul_sub] at ht
    rw [map_sub,map_smul,smul_sub,sub_eq_iff_eq_add.mp ht]
    module
  refine ⟨(q*a-x)⁻¹ • (F z - x • z),
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (stable hq hr i hz) (Submodule.smul_mem _ _ hz)),?_,?_⟩
  · rw [map_smul,map_sub,hn,map_smul,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr hax)]
  · rw [map_smul,hf,smul_comm]

end StringBasis
end BUFM.SingleBlock

end
end


-- Positive.AWholeEigenvectorChainFromTheLowestMonodromyLine
section


/-! # A simultaneous chain of Frobenius eigenvectors and monodromy images -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module LinearMap
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {N F : Module.End k V} {q : k}
namespace StringBasis

variable {x a : k}


theorem cyclic_ladder (h : Long N) (hn : 0 < finrank k V) (hf : Function.Injective F)
    (hq : q ≠ 0) (hd : Function.Injective fun i : ℕ ↦ q^i)
    (hr : ∀ z, N (F z) = q • F (N z)) :
    ∃ (x : k) (w : V), x ≠ 0 ∧ ∀ j < finrank k V,
      F.HasEigenvector (q^(finrank k V - 1 - j)*x) ((N^j) w) := by
  obtain ⟨x,hx,hk,y,hy,hy₀,he⟩ := first h hn hf hr
  have up (i : ℕ) (hi : i < finrank k V) :
      ∃ w ∈ range (N ^ (finrank k V - 1 - i)),
        ∀ j ≤ i, F.HasEigenvector (q^(i-j)*x) ((N^j) w) := by
    induction i with
    | zero =>
      refine ⟨y,hy,fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      simpa only [Nat.sub_zero,pow_zero,one_mul,Module.End.one_apply] using
        (show F.HasEigenvector x y from ⟨Module.End.mem_eigenspace_iff.mpr he,hy₀⟩)
    | succ i ih =>
      obtain ⟨z,hz,hs⟩ := ih (by omega)
      have hz₁ := (hs 0 (Nat.zero_le _)).apply_eq_smul
      rw [pow_zero,Module.End.one_apply,Nat.sub_zero] at hz₁
      have hd' : q*(q^i*x) ≠ x := by
        rw [← mul_assoc,← pow_succ']
        exact fun e ↦ (Nat.succ_ne_zero i) (hd (mul_right_cancel₀ hx
          (by simpa only [pow_zero,one_mul] using e)))
      rw [show finrank k V - 1 - i = finrank k V - 1 - (i+1) + 1 by omega] at hz
      obtain ⟨w,hw,hw₀,hw₁⟩ := lift_exactly hq hr hk hd' hz hz₁
      refine ⟨w,hw,fun j hj ↦ ?_⟩
      cases j with
      | zero =>
        rw [pow_zero,Module.End.one_apply,Nat.sub_zero,pow_succ',mul_assoc]
        refine ⟨Module.End.mem_eigenspace_iff.mpr hw₁,fun h₀ ↦ ?_⟩
        have hz₀ := (hs 0 (Nat.zero_le _)).2
        rw [pow_zero,Module.End.one_apply,← hw₀,h₀,map_zero] at hz₀
        exact hz₀ rfl
      | succ j =>
        rw [Nat.succ_sub_succ_eq_sub,pow_succ,Module.End.mul_apply,hw₀]
        exact hs j (by omega)
  obtain ⟨w,_,hw⟩ := up (finrank k V - 1) (by omega)
  exact ⟨x,w,hx,fun j hj ↦ hw j (by omega)⟩

end StringBasis
end BUFM.SingleBlock

end
end


-- Positive.TheCyclicVectorAndTheBasisForRegularWeilMonodromy
section


/-! # A common basis for the nilpotent operator and Frobenius -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module LinearMap
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {N F : Module.End k V} {q : k}
namespace StringBasis

variable {x a : k}


theorem joint_basis {n : ℕ} (dim : finrank k V = n) (h : Long N) (hn : 0 < n)
    (hf : Function.Injective F) (hq : q ≠ 0) (hd : Function.Injective fun i : ℕ ↦ q^i)
    (hr : ∀ z, N (F z) = q • F (N z)) :
    ∃ (x : kˣ) (B : Basis (Fin n) k V),
      (∀ i, F (B i) = (q^(n-1-i.val)*x.val) • B i) ∧
      (∀ i j : Fin n, j.val = i.val + 1 → N (B i) = B j) ∧
      (∀ i : Fin n, i.val + 1 = n → N (B i) = 0) := by
  obtain ⟨x,w,hx,hw⟩ := cyclic_ladder h (by rwa [dim]) hf hq hd hr
  rw [dim] at hw
  let d := fun i : Fin n ↦ q^(n-1-i.val)*x
  let f := fun i : Fin n ↦ (N^i.val) w
  have hi : Function.Injective d := by
    intro i j he
    have h₁ : n-1-i.val = n-1-j.val := hd (mul_right_cancel₀ hx he)
    exact Fin.ext (by omega)
  have hl := Module.End.eigenvectors_linearIndependent' F d hi f (fun i ↦ hw i.val i.isLt)
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hl ((Fintype.card_fin n).trans dim.symm)
  have hb : ⇑B = f := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨Units.mk0 x hx,B,?_,?_,?_⟩
  · intro i
    rw [hb]
    exact (hw i.val i.isLt).apply_eq_smul
  · intro i j hj
    rw [hb]
    change (N * N^i.val) w = (N^j.val) w
    rw [hj,pow_succ']
  · intro i he
    rw [hb]
    change (N * N^i.val) w = _
    rw [← pow_succ',he,← dim,h.zero,LinearMap.zero_apply]

end StringBasis
end BUFM.SingleBlock

end
end


-- Positive.GeometricFrobeniusFromTheMonodromyCovariance
section



/-! # All powers of Frobenius from the covariance of one monodromy block -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 2100000

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]

variable {G : Type w} [Group G] {r : G →* GL ι k} {D N : Subgroup G} {g x y : G}

variable {s : G →* GL ι k}

theorem all_powers_of_covariance {Y : Module.End k (ι → k)} {q : ℕ}
    (hY : Long Y) (hq : 1 < q)
    (he : ∀ z, Y (action M z) = (q : k) • action M (Y z)) :
    AllPowers M := by
  have hn : 0 < finrank k (ι → k) := by rw [finrank_pi]; exact Fintype.card_pos
  have hq₀ : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : Function.Injective fun i : ℕ ↦ (q : k)^i :=
    by
      intro i j e
      change (q : k)^i = (q : k)^j at e
      have eq : q^i = q^j := by exact_mod_cast e
      exact Nat.pow_right_injective hq eq
  have hf : Function.Injective (action M) := Matrix.mulVec_injective_iff_isUnit.mpr M.isUnit
  obtain ⟨x,hx,hy⟩ := StringBasis.ladder hY hn hf hq₀ hd he
  let j := Fintype.equivFin ι
  let t := fun i : ι ↦ (j i).val
  have ht : Function.Injective t := Fin.val_injective.comp j.injective
  let d := fun i : ι ↦ (q : k)^t i * x
  have hd' : Function.Injective d := fun _ _ e ↦ ht (hd (mul_right_cancel₀ hx e))
  choose v hv using fun i : ι ↦ hy (t i) (by rw [finrank_pi];exact (j i).isLt)
  let P := Matrix.of fun i j ↦ v j i
  have hP : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.mp
    (Module.End.eigenvectors_linearIndependent' (action M) d hd' v hv)
  have hm : M.val * P = P * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (hv j).apply_eq_smul i
  obtain ⟨B,hB⟩ := hP
  apply geometric_powers hx hq ht
  rw [← Discriminant.poly_conj B⁻¹]
  change (B.inv * M.val * B.val).charpoly = _
  rw [mul_assoc,hB,hm,← mul_assoc,← hB,B.inv_val,one_mul]
  simp only [d,mul_comm x]

end BUFM.SingleBlock

end
end


-- Positive.OneFactorDetectsFixedVectors
section



/-! # Fixed vectors in any single simple summand of a local factor -/
noncomputable section
namespace BUFM.Jacquet
open Module UnitaryForm Parabolic
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {F H G V : Type u} [Field F] [Group H] [Group G] [AddCommGroup V] [Module F V]
    {R : H →* Module.End F V} {D : Submodule F V}

theorem hasFixed_iff_ne_bot (s : G →* Module.End F V) :
    HasFixed s ↔ FixSpace s ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  exact ⟨fun ⟨x,hx,hf⟩ ↦ ⟨x,hf,hx⟩,fun ⟨x,hf,hx⟩ ↦ ⟨x,hx,hf⟩⟩

theorem Selector.fixed_in_simple (e : Selector H G)
    (hi : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤)
    (hd : SimplePart (R.comp e.inl) D) (U : Subgroup G) :
    FixSpace ((R.comp e.inl).comp U.subtype) ≠ ⊥ ↔
      FixSpace (hd.2.1.subaction.comp U.subtype) ≠ ⊥ := by
  rw [Submodule.ne_bot_iff,Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x,hf,hx⟩
    obtain ⟨b,hg,hb⟩ := e.projections hi hd
    obtain ⟨i,hi⟩ := not_forall.mp (mt (hb x) hx)
    exact ⟨b i x,fun g ↦ (hg i g.val x).symm.trans (congrArg (b i) (hf g)),hi⟩
  · rintro ⟨x,hf,hx⟩
    exact ⟨x.val,fun g ↦ congrArg Subtype.val (hf g),fun h ↦ hx (Subtype.ext h)⟩

end BUFM.Jacquet

end
end


-- Positive.UniquenessOfTheLocalSimpleFactor
section



/-! # All simple summands of a fixed local factor are isomorphic -/
noncomputable section
namespace BUFM.Jacquet
open Module UnitaryForm Parabolic
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {F H G V : Type u} [Field F] [Group H] [Group G] [AddCommGroup V] [Module F V]
    {R : H →* Module.End F V} {D : Submodule F V}

omit [Group H] in
theorem simple_on_subspace {r : G →* Module.End F V} (h : SimplePart r D)
    (M : Submodule F D) (hm : Preserved h.2.1.subaction M) : M = ⊥ ∨ M = ⊤ := by
  have hs : Preserved r (M.map D.subtype) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨h.2.1.subaction g x,hm g _ hx,rfl⟩
  have he := Submodule.map_injective_of_injective D.subtype_injective
  rcases h.2.2 _ (Submodule.map_subtype_le D M) hs with h'|h'
  · left
    apply he
    rwa [Submodule.map_bot]
  · right
    apply he
    rwa [Submodule.map_subtype_top]

theorem Selector.local_unique (e : Selector H G)
    (hi : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤) {A : Submodule F V}
    (ha : SimplePart (R.comp e.inl) A) (hd : SimplePart (R.comp e.inl) D) :
    ∃ p : A ≃ₗ[F] D, ∀ g x, p (ha.2.1.subaction g x) = hd.2.1.subaction g (p x) := by
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp ha.1
  obtain ⟨b,hg,hb⟩ := e.projections hi hd
  obtain ⟨i,hn⟩ := not_forall.mp (mt (hb x) hne)
  let p := (b i).comp A.subtype
  have hp (g : G) (y : A) : p (ha.2.1.subaction g y) = hd.2.1.subaction g (p y) :=
    hg i g y.val
  have hk : Preserved ha.2.1.subaction (LinearMap.ker p) := by
    intro g y hy
    rw [LinearMap.mem_ker,hp,LinearMap.mem_ker.mp hy,map_zero]
  have hr : Preserved hd.2.1.subaction (LinearMap.range p) := by
    rintro g _ ⟨y,rfl⟩
    exact ⟨_,hp g y⟩
  have pinj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    exact (simple_on_subspace ha _ hk).resolve_right (fun he ↦
      hn (LinearMap.mem_ker.mp (show (⟨x,hx⟩ : A) ∈ LinearMap.ker p by rw [he];trivial)))
  have psur : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    apply (simple_on_subspace hd _ hr).resolve_left
    intro he
    have hx' : b i x ∈ LinearMap.range p := ⟨⟨x,hx⟩,rfl⟩
    rw [he,Submodule.mem_bot] at hx'
    exact hn hx'
  exact ⟨LinearEquiv.ofBijective p ⟨pinj,psur⟩,hp⟩

end BUFM.Jacquet

end
end


-- Positive.NonzeroLocalMaps
section


/-! # Recovering simple local constituents from nonzero intertwining maps -/
noncomputable section
namespace BUFM.Jacquet
open Module UnitaryForm Parabolic
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {F H G V : Type u} [Field F] [Group H] [Group G] [AddCommGroup V] [Module F V]
    {R : H →* Module.End F V} {D : Submodule F V}

variable {W : Type u} [AddCommGroup W] [Module F W]
    {r : G →* Module.End F V} {s : G →* Module.End F W}

def HasLocalMap (r : G →* Module.End F V) (s : G →* Module.End F W) : Prop :=
  ∃ p : V →ₗ[F] W, p ≠ 0 ∧ ∀ g x, p (r g x) = s g (p x)

theorem HasLocalMap.image (h : HasLocalMap r s)
    (hi : ∀ A, Preserved r A → A = ⊥ ∨ A = ⊤) :
    ∃ (A : Submodule F W) (b : SimplePart s A) (e : V ≃ₗ[F] A),
      ∀ g x, e (r g x) = b.2.1.subaction g (e x) := by
  obtain ⟨p,hp,he⟩ := h
  have hn : ∃ x, p x ≠ 0 := by
    by_contra! hh
    exact hp (LinearMap.ext hh)
  obtain ⟨x,hx⟩ := hn
  have ker : Preserved r (LinearMap.ker p) := by
    intro g v hv
    rw [LinearMap.mem_ker,he,LinearMap.mem_ker.mp hv,map_zero]
  have inj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply (hi _ ker).resolve_right
    intro e
    exact hx (LinearMap.mem_ker.mp (show x ∈ LinearMap.ker p by rw [e];trivial))
  have ht : SimplePart r ⊤ := by
    refine ⟨(Submodule.ne_bot_iff _).mpr ⟨x,trivial,?_⟩,
      fun _ _ _ ↦ trivial,fun M _ ↦ hi M⟩
    exact fun e ↦ hx (e.symm ▸ map_zero p)
  have hs : SimplePart s (LinearMap.range p) := by
    rw [← Submodule.map_top]
    exact ht.embed inj he
  exact ⟨_,hs,LinearEquiv.ofInjective p inj,fun g v ↦ Subtype.ext (he g v)⟩

end BUFM.Jacquet

end
end


-- Positive.ProjectionAlongASummand
section


/-! # Equivariant projection along an invariant complement -/
noncomputable section
namespace BUFM.Jacquet
open Module UnitaryForm Parabolic
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {F H G V : Type u} [Field F] [Group H] [Group G] [AddCommGroup V] [Module F V]
    {R : H →* Module.End F V} {D : Submodule F V}

variable {W : Type u} [AddCommGroup W] [Module F W]
    {r : G →* Module.End F V} {s : G →* Module.End F W}

theorem HasLocalMap.project {A X N : Submodule F V}
    (hA : Preserved r A) (hX : Preserved r X) (hN : Preserved r N)
    (hd : Disjoint X N) (hl : A ≤ X ⊔ N) (hn : ¬ A ≤ N) :
    HasLocalMap hA.subaction hX.subaction := by
  have lift : ∀ y : A, ∃ x : X, (y : V) - x.val ∈ N := by
    intro y
    obtain ⟨x,hx,n,h,e⟩ := Submodule.mem_sup.mp (hl y.property)
    refine ⟨⟨x,hx⟩,?_⟩
    change (y : V) - x ∈ N
    rw [← e,add_sub_cancel_left]
    exact h
  choose f hf using lift
  have uniq (y : A) (z : X) (hz : (y : V) - z.val ∈ N) : f y = z := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hd _ (X.sub_mem (f y).property z.property)
    simpa using N.sub_mem hz (hf y)
  let p : A →ₗ[F] X :=
    { toFun := f
      map_add' := fun y z ↦ uniq _ _ (by
        change (y : V) + z.val - ((f y).val + (f z).val) ∈ N
        rw [add_sub_add_comm]
        exact N.add_mem (hf y) (hf z))
      map_smul' := fun c y ↦ uniq _ _ (by
        change c • y.val - c • (f y).val ∈ N
        rw [← smul_sub]
        exact N.smul_mem c (hf y)) }
  refine ⟨p,?_,?_⟩
  · intro e
    apply hn
    intro y hy
    have he : f ⟨y,hy⟩ = 0 := LinearMap.congr_fun e _
    have hi := hf ⟨y,hy⟩
    simpa [he] using hi
  · intro g y
    apply uniq
    change r g y.val - r g (f y).val ∈ N
    rw [← map_sub]
    exact hN g _ (hf y)

end BUFM.Jacquet

end
end


-- Positive.RestrictingMapsToALocalGroup
section


/-! # Persistence of subrepresentations under a nonzero equivariant map -/
noncomputable section
namespace BUFM.Jacquet
open Module UnitaryForm Parabolic
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {F H G V : Type u} [Field F] [Group H] [Group G] [AddCommGroup V] [Module F V]
    {R : H →* Module.End F V} {D : Submodule F V}

variable {W : Type u} [AddCommGroup W] [Module F W]
    {r : G →* Module.End F V} {s : G →* Module.End F W}

theorem HasLocalMap.through {U : Type u} [AddCommGroup U] [Module F U]
    (h : HasLocalMap r s) (hi : ∀ A, Preserved r A → A = ⊥ ∨ A = ⊤)
    (i : H →* G) {t : H →* Module.End F U} (l : HasLocalMap t (r.comp i)) :
    HasLocalMap t (s.comp i) := by
  obtain ⟨A,b,e,he⟩ := h.image hi
  obtain ⟨p,hp,hp'⟩ := l
  let f := A.subtype.comp (e.toLinearMap.comp p)
  refine ⟨f,?_,?_⟩
  · intro hf
    apply hp
    ext x
    apply e.injective
    rw [LinearMap.zero_apply,map_zero]
    exact Subtype.ext (LinearMap.congr_fun hf x)
  · intro g x
    change (e (p (t g x)) : W) = s (i g) (e (p x) : W)
    rw [hp',MonoidHom.comp_apply,he]
    rfl

end BUFM.Jacquet

end
end


-- Positive.VectorsInAnIrreducibleLocalFactor
section


/-! # Transport of fixed vectors from a local factor through a nonzero intertwiner -/
noncomputable section
namespace BUFM.Jacquet
open Module UnitaryForm Parabolic
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {F H G V : Type u} [Field F] [Group H] [Group G] [AddCommGroup V] [Module F V]
    {R : H →* Module.End F V} {D : Submodule F V}

variable {W : Type u} [AddCommGroup W] [Module F W]
    {r : G →* Module.End F V} {s : G →* Module.End F W}

open FieldChange

theorem Selector.fixed_iff_of_map (q : Selector H G)
    (hR : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤)
    (hs : ∀ M, Preserved s M → M = ⊥ ∨ M = ⊤)
    (h : HasLocalMap s (R.comp q.inl)) (K : Subgroup G) :
    HasFixed (s.comp K.subtype) ↔ FixSpace ((R.comp q.inl).comp K.subtype) ≠ ⊥ := by
  obtain ⟨D,hd,e,he⟩ := h.image hs
  have ht : Intertwines (j:=RingEquiv.refl F) e s hd.2.1.subaction := he
  have hu := ht.comp K.subtype
  rw [hasFixed_iff_ne_bot,q.fixed_in_simple hR hd]
  exact ⟨hu.fixed,hu.inverse.fixed⟩

end BUFM.Jacquet

end
end


-- Positive.RecoveringASimpleConstituent
section


/-! # A simple subrepresentation in an arbitrary algebraic sum -/
noncomputable section
namespace BUFM.Jacquet
open Module UnitaryForm Parabolic
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {F H G V : Type u} [Field F] [Group H] [Group G] [AddCommGroup V] [Module F V]
    {R : H →* Module.End F V} {D : Submodule F V}

variable {W : Type u} [AddCommGroup W] [Module F W]
    {r : G →* Module.End F V} {s : G →* Module.End F W}

theorem disjoint_add_simple {A X N : Submodule F V}
    (hA : SimplePart r A) (hX : Preserved r X) (hN : Preserved r N)
    (hd : Disjoint X N) (hn : ¬ HasLocalMap hA.2.1.subaction hX.subaction) :
    Disjoint X (A ⊔ N) := by
  rw [Submodule.disjoint_def]
  intro x hx he
  obtain ⟨y,hy,z,hz,hyz⟩ := Submodule.mem_sup.mp he
  have hs : Preserved r (A ⊓ (X ⊔ N)) :=
    fun g t ht ↦ ⟨hA.2.1 g t ht.1,(hX.sup hN) g t ht.2⟩
  have ht : y ∈ A ⊓ (X ⊔ N) := by
    refine ⟨hy,Submodule.mem_sup.mpr ⟨x,hx,-z,N.neg_mem hz,?_⟩⟩
    rw [← hyz,add_neg_cancel_right]
  apply Submodule.disjoint_def.mp hd x hx
  rw [← hyz]
  apply N.add_mem _ hz
  rcases hA.2.2 _ inf_le_left hs with h | h
  · rw [h,Submodule.mem_bot] at ht
    rw [ht]
    exact N.zero_mem
  · have hl : A ≤ X ⊔ N := h ▸ (inf_le_right : A ⊓ (X ⊔ N) ≤ X ⊔ N)
    by_contra he
    exact hn (HasLocalMap.project hA.2.1 hX hN hd hl fun h ↦ he (h hy))

theorem constituent_in_sum {I : Type*} {X : Submodule F V} (hx : SimplePart r X)
    (L : I → Submodule F V) (hL : ∀ i, SimplePart r (L i)) (h : X ≤ ⨆ i, L i) :
    ∃ i, HasLocalMap (hL i).2.1.subaction hx.2.1.subaction := by
  classical
  by_contra! hh
  have aux (s : Finset I) :
      Preserved r (⨆ i ∈ s, L i) ∧ Disjoint X (⨆ i ∈ s, L i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp
      intro g x he
      rw [Submodule.mem_bot] at he ⊢
      rw [he,map_zero]
    | @insert i t _ ih =>
      rw [Finset.iSup_insert]
      exact ⟨(hL i).2.1.sup ih.1, disjoint_add_simple (hL i) hx.2.1 ih.1 ih.2 (hh i)⟩
  obtain ⟨x,hx',hne⟩ := (Submodule.ne_bot_iff X).mp hx.1
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp (h hx')
  exact hne (Submodule.disjoint_def.mp (aux s).2 x hx' hs)

end BUFM.Jacquet

end
end
