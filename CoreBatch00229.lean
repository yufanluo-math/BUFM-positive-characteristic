import BUFM.PeriodRealization
import BUFM.SinglePower
import CoreBatch00127
import BUFM.TameSpectrum
import CoreBatch00136
import CoreBatch00178
import CoreBatch00191
import CoreBatch00110
import CoreBatch00121
import BUFM.TranslationSum


-- Positive.ConjugatePeriods
section


/-! # Transporting the subobjects of an admissible period module -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Periods
open Module Finset Jacquet
universe u
variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a : ℕ → F}

variable {B : S → Filtration F n} {M : Matrix (Fin n) (Fin n) F} {A : Finset (Fin n)}

open Matrix
variable {I : Type u} [Group I] {σ : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F}


variable {T : G →* Matrix ι ι F} {L : Lines G I F}

def Comparison.carry (d : Comparison B M ν a θ R L)
    (e : (ι → F) ≃ₗ[F] (ι → F)) (h : ∀ g v, e (R g *ᵥ v) = T g *ᵥ e v) :
    Comparison B M ν a θ T L where
  weak := d.weak
  sub A hA := (d.sub A hA).map e.toLinearMap
  rank A hA := (e.finrank_map_eq _).trans (d.rank A hA)
  mono A hA C hC ha := Submodule.map_mono (d.mono _ hA _ hC ha)
  stable := by
    rintro A hA g x ⟨v,hv,rfl⟩
    exact ⟨_,d.stable _ hA g v hv,h g v⟩
  quotient := by
    intro A hA C hC i b hi hc hm hj
    obtain ⟨δ,hδ,he⟩ := d.quotient _ hA _ hC i b hi hc hm hj
    refine ⟨δ,hδ,?_⟩
    rintro g x ⟨v,hv,rfl⟩
    refine ⟨_,he g v hv,?_⟩
    change e (R g *ᵥ v - δ g • v) = T g *ᵥ e v - δ g • e v
    rw [map_sub,map_smul,h]

def Comparison.matrix (d : Comparison B M ν a θ R L)
    (P : GL ι F) (h : ∀ g, P.val * R g = T g * P.val) :
    Comparison B M ν a θ T L := by
  apply d.carry (LinearMap.GeneralLinearGroup.toLinearEquiv (GeneralLinearGroup.toLin P))
  intro g v
  change P.val *ᵥ R g *ᵥ v = T g *ᵥ P.val *ᵥ v
  rw [mulVec_mulVec,mulVec_mulVec,h]

end BUFM.Periods

end
end


-- Positive.TameFiltration
section


/-! # The action of a Frobenius lift on the successive kernels of tame inertia -/
noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    {A B : Module.End k V} {q i : ℕ}

open Finset

theorem geom_on_fixed (x : V) (hx : (A-1) x = 0) (q : ℕ) :
    (∑ j ∈ range q, A^j) x = (q : k) • x := by
  have he : A x = x := sub_eq_zero.mp hx
  have hv (j : ℕ) : (A^j) x = x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',Module.End.mul_apply,ih,he]
  rw [LinearMap.sum_apply]
  simp only [hv,Finset.sum_const,card_range,Nat.cast_smul_eq_nsmul]

theorem tame_graded (h : A * B = B * A^q)
    {x : V} (hx : ((A-1)^(i+1)) x = 0) :
    ((A-1)^i) (B x) = (q : k)^i • B (((A-1)^i) x) := by
  let S := ∑ j ∈ range q, A^j
  have hs : Commute S (A-1) := show S*(A-1) = (A-1)*S by
    unfold S
    rw [geom_sum_mul,mul_geom_sum]
  have hb : (A-1)*B = B*(A^q-1) := by rw [sub_mul,one_mul,h,mul_sub,mul_one]
  have hp (j : ℕ) : (A-1)^j * B = B*(A^q-1)^j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_mul,mul_one]
    | succ j ih => rw [pow_succ,mul_assoc,hb,← mul_assoc,ih,mul_assoc,← pow_succ]
  have he : A^q - 1 = S*(A-1) := (geom_sum_mul A q).symm
  have hf : (A-1) (((A-1)^i) x) = 0 := by
    rw [← Module.End.mul_apply,← pow_succ']
    exact hx
  have hv (n : ℕ) : (S^n) (((A-1)^i) x) = (q:k)^n • ((A-1)^i) x := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,geom_on_fixed _ hf,smul_smul,pow_succ]
  rw [← Module.End.mul_apply,hp,he,hs.mul_pow,Module.End.mul_apply,Module.End.mul_apply,hv,map_smul]

end BUFM.SingleBlock

end
end


-- Positive.KernelScalar
section


/-! # An eigenvalue detected on one tame graded piece -/
noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    {A B : Module.End k V} {q i : ℕ}

variable [FiniteDimensional k V] {a : k} {f : Module.End k V}

omit [FiniteDimensional k V] in
theorem tame_preserves (h : A * B = B * A^q) (i : ℕ)
    (x : V) (hx : x ∈ ker ((A-1)^i)) : B x ∈ ker ((A-1)^i) := by
  have ha := mem_ker.mp hx
  apply mem_ker.mpr
  have hb : ((A-1)^(i+1)) x = 0 := by rw [pow_succ',Module.End.mul_apply,ha,map_zero]
  rw [tame_graded h hb,ha,map_zero,smul_zero]

theorem Long.first_scalar (h : Long f) (hn : 0 < finrank k V)
    (hb : Function.Injective B) (hs : ∀ x ∈ ker f, B x ∈ ker f) :
    ∃ a : k, a ≠ 0 ∧ ∀ x ∈ ker f, B x = a • x := by
  obtain ⟨v,hv,hv'⟩ := SetLike.exists_of_lt (h.strict 0 hn)
  rw [zero_add,pow_one] at hv
  rw [pow_zero,show (1 : Module.End k V) = LinearMap.id from rfl,ker_id,
    Submodule.mem_bot] at hv'
  have he : Submodule.span k {v} = ker f := by
    have ht := h.unique (Submodule.span k {v}) (by
      intro x hx
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul,mem_ker.mp hv,smul_zero]
      exact Submodule.zero_mem _)
    rwa [finrank_span_singleton hv',pow_one] at ht
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (he.symm ▸ hs v hv :
    B v ∈ Submodule.span k {v})
  refine ⟨a,fun h₀ ↦ hv' (hb ?_),?_⟩
  · rw [← ha,h₀,zero_smul,map_zero]
  intro x hx
  rw [← he] at hx
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul,← ha,smul_comm]

theorem eigenvalue_of_drop (S : Submodule k V)
    (h : ∀ x ∈ S, B x - a • x ∈ S) (y : V) (hy : y ∈ S)
    (hg : ∀ x ∈ S, B x - a • x ≠ y) : B.HasEigenvalue a := by
  rw [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def,ne_eq,ker_eq_bot]
  intro hh
  let g := B - a • (1 : Module.End k V)
  have hm : ∀ x ∈ S, g x ∈ S := h
  have hi : Function.Injective (g.restrict hm) :=
    fun _ _ he ↦ Subtype.ext (hh (congrArg Subtype.val he))
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi ⟨y,hy⟩
  exact hg x.val x.prop (congrArg Subtype.val hx)

end BUFM.SingleBlock

end
end


-- Positive.TameEigenvalues
section


/-! # Frobenius in the presence of a single unipotent block -/
noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    {A B : Module.End k V} {q i : ℕ}

variable [FiniteDimensional k V] {a : k} {f : Module.End k V}

theorem tame_eigenvalues (h : A * B = B * A^q) (hb : Function.Injective B)
    (ha : Long (A-1)) (hn : 0 < finrank k V) :
    ∃ a : k, a ≠ 0 ∧ ∀ i < finrank k V, B.HasEigenvalue (a * (q:k)^i) := by
  have hs : ∀ x ∈ ker (A-1), B x ∈ ker (A-1) := by
    simpa only [pow_one] using tame_preserves h 1
  obtain ⟨a,ha',hf⟩ := ha.first_scalar hn hb hs
  refine ⟨a,ha',?_⟩
  intro i hi
  obtain ⟨y,hy,hy'⟩ := SetLike.exists_of_lt (ha.strict i hi)
  apply eigenvalue_of_drop _ (fun x hx ↦ Submodule.sub_mem _
    (tame_preserves h _ x hx) (Submodule.smul_mem _ _ hx)) y hy
  intro x hx he
  have hh : ((A-1)^(i+1)) x = 0 := mem_ker.mp hx
  have hu : ((A-1)^i) x ∈ ker (A-1) := by
    rw [mem_ker,← Module.End.mul_apply,← pow_succ',hh]
  apply hy'
  rw [← he,mem_ker,map_sub,map_smul,tame_graded h hh,hf _ hu,smul_smul,mul_comm,sub_self]

end BUFM.SingleBlock

end
end


-- Positive.EigenvalueList
section




/-! # A complete list of distinct eigenvalues determines the characteristic polynomial -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B : GL ι k} {q : ℕ} {z : ι → k}

theorem root_from_action {a : k} (h : (action B).HasEigenvalue a) :
    IsRoot B.val.charpoly a := by
  have hh : a ∈ spectrum k (Matrix.toLinAlgEquiv' B.val) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mp h
  rw [AlgEquiv.spectrum_eq,spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero,not_not] at hh
  rw [Polynomial.IsRoot,Matrix.charpoly,eval_det,matPolyEquiv_charmatrix]
  change (scalar ι a - B.val).det = 0 at hh
  simpa using hh

theorem eigenvalue_list (hh : Function.Injective z) (he : ∀ i, (action B).HasEigenvalue (z i)) :
    B.val.charpoly = (diagonal z).charpoly := by
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (charpoly_monic _) (charpoly_monic _)
  · rw [LocalBasis.diagonal_poly]
    exact Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hh)
      (fun i ↦ dvd_iff_isRoot.mpr (root_from_action (he i)))
  rw [charpoly_natDegree_eq_dim,charpoly_natDegree_eq_dim]

end BUFM.SingleBlock

end
end


-- Positive.TameRootList
section



/-! # The geometric progression forced by a tame pair -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B : GL ι k} {q : ℕ} {z : ι → k}

theorem tame_root_list [CharZero k] [Nonempty ι] (hA : Block A) (hq : 1 < q)
    (h : B⁻¹ * A * B = A^q) :
    ∃ a : k, a ≠ 0 ∧ ∃ b : ι → ℕ, Function.Injective b ∧
      B.val.charpoly = (diagonal fun i ↦ a * (q : k) ^ b i).charpoly := by
  have hf : action A * action B = action B * (action A)^q := by
    rw [← map_pow,← h,← map_mul,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  have hn : 0 < finrank k (ι → k) := by rw [Module.finrank_pi]; exact Fintype.card_pos
  have hb : Function.Injective (action B) :=
    (LinearMap.GeneralLinearGroup.toLinearEquiv (GeneralLinearGroup.toLin B)).injective
  obtain ⟨a,ha,he⟩ := tame_eigenvalues hf hb hA hn
  let b : ι → ℕ := fun i ↦ (Fintype.equivFin ι i).val
  have hi : Function.Injective b := fun _ _ h ↦ (Fintype.equivFin ι).injective (Fin.ext h)
  refine ⟨a,ha,b,hi,eigenvalue_list ?_ (fun i ↦ he _ ?_)⟩
  · simpa only [pow_one] using distinct_ratios ha hq (by decide : 0 < 1) hi
  rw [Module.finrank_pi]
  exact (Fintype.equivFin ι i).isLt

end BUFM.SingleBlock

end
end


-- Positive.FiniteOrderAndTrivialityOnTheFirstKernel
section


/-! # A periodic operator fixing the first kernel of a commuting nilpotent -/
noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
variable {k V : Type u} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {T A : Module.End k V} {m n : ℕ}

theorem fixed_difference (hp : 0 < m) (ht : T^m = 1)
    (x : V) (h : T (T x - x) = T x - x) : T x = x := by
  have he (j : ℕ) : (T^j) x = x + (j : k) • (T x - x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_add,map_smul,h,Nat.cast_succ,add_smul,one_smul]
      abel
  have hh := he m
  rw [ht,Module.End.one_apply] at hh
  have hz := add_left_cancel (hh.symm.trans (add_zero x).symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hp.ne'))

theorem fixed_on_kernels (hp : 0 < m) (ht : T^m = 1)
    (hc : Commute A T) (hk : ∀ x ∈ ker A, T x = x) (x : V)
    (hx : (A^n) x = 0) : T x = x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hx
    rw [hx,map_zero]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at hx
    apply fixed_difference hp ht
    apply hk
    rw [mem_ker,map_sub,← Module.End.mul_apply,hc.eq,Module.End.mul_apply,ih _ hx,sub_self]

end BUFM.SingleBlock

end
end


-- Positive.TheFiniteOrderCentralizerOfOneNilpotentBlock
section


/-! # A finite order operator commuting with a single nilpotent block is scalar -/
noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
variable {k V : Type u} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {T A : Module.End k V} {m n : ℕ}

theorem Long.scalar_of_order [FiniteDimensional k V] (h : Long A)
    (hn : 0 < finrank k V) (hc : Commute A T) (hi : Function.Injective T)
    (hp : 0 < m) (ht : T^m = 1) : ∃ a : k, T = a • (1 : Module.End k V) := by
  obtain ⟨a,ha,hk⟩ := h.first_scalar hn hi (by
    intro x hx
    rw [mem_ker,← Module.End.mul_apply,hc.eq,Module.End.mul_apply,mem_ker.mp hx,map_zero])
  obtain ⟨v,hv,hv'⟩ := SetLike.exists_of_lt (h.strict 0 hn)
  rw [zero_add,pow_one] at hv
  rw [pow_zero,mem_ker,Module.End.one_apply] at hv'
  have he (j : ℕ) : (T ^ j) v = a ^ j • v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,hk v hv,smul_smul,pow_succ]
  have hm : a ^ m = 1 := smul_left_injective k hv' (by
    change a ^ m • v = (1 : k) • v
    rw [← he,ht,Module.End.one_apply,one_smul])
  let U := a⁻¹ • T
  have hu : U ^ m = 1 := by rw [show U = a⁻¹ • T from rfl,smul_pow,ht,inv_pow,hm,inv_one,one_smul]
  have hc' : Commute A U := by
    change A * (a⁻¹ • T) = (a⁻¹ • T) * A
    rw [mul_smul_comm,smul_mul_assoc,hc.eq]
  have hk' (x) (hx : x ∈ ker A) : U x = x := by
    change a⁻¹ • T x = x
    rw [hk x hx,inv_smul_smul₀ ha]
  refine ⟨a,?_⟩
  apply LinearMap.ext
  intro x
  have hx := fixed_on_kernels hp hu hc' hk' x
    (show (A ^ finrank k V) x = 0 by rw [h.zero,LinearMap.zero_apply])
  change a⁻¹ • T x = x at hx
  exact (inv_smul_eq_iff₀ ha).mp hx

end BUFM.SingleBlock

end
end


-- Positive.TheScalarInertiaTestOnMatrices
section



/-! # Scalar inertia on a complex matrix with maximal nilpotence index -/
noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
variable {k V : Type u} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {T A : Module.End k V} {m n : ℕ}

open Matrix

theorem scalar_on_one_block (M : Matrix (Fin n) (Fin n) k)
    (T : GL (Fin n) k) (hn : 0 < n) (hz : M ^ n = 0) (hl : M ^ (n-1) ≠ 0)
    (hc : Commute T.val M) (ho : IsOfFinOrder T) :
    ∃ a : k, T.val = a • (1 : Matrix (Fin n) (Fin n) k) := by
  let e := Matrix.toLinAlgEquiv' (n:=Fin n) (R:=k)
  have hd : finrank k (Fin n → k) = n := by rw [finrank_pi,Fintype.card_fin]
  have ha : Long (e M) := by
    constructor
    · rw [hd,← map_pow,hz,map_zero]
    intro j hj he
    rw [hd] at hj
    apply hl
    apply pow_eq_zero_of_le (show j ≤ n-1 by omega)
    apply e.injective
    rw [map_pow,he,map_zero]
  have hi : Function.Injective (e T.val) := Matrix.mulVec_injective_of_isUnit T.isUnit
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ho
  have ht : (e T.val) ^ m = 1 := by
    rw [← map_pow,← Units.val_pow_eq_pow_val,he,Units.val_one,map_one]
  obtain ⟨a,h⟩ := ha.scalar_of_order (hd.symm ▸ hn) (hc.symm.map e) hi hm ht
  exact ⟨a,e.injective (by rw [map_smul,map_one,h])⟩

end BUFM.SingleBlock

end
end


-- Positive.FullDense
section



/-! # Passing from the topological geometric monodromy to the full étale image -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable [TopologicalSpace Γ] {V : Subgroup Γ}

theorem Full.of_dense (F : A.Full U) (hc : A.LocallyConstant) (h : U ≤ V)
    (hd : (V : Set Γ) ⊆ closure (U : Set Γ)) : A.Full V := by
  refine ⟨?_,?_⟩
  · intro g hg
    obtain ⟨a,⟨hs,ht,hδ⟩,ha⟩ := mem_closure_iff_nhds.mp (hd hg) _
      ((hc.s.eventually_eq g).and ((hc.t.eventually_eq g).and (hc.sgn.eventually_eq g)))
    rw [← hs,← ht,← hδ]
    exact F.1 _ ha
  rw [← F.2]
  apply Set.Subset.antisymm _ (Set.image_mono h)
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,⟨hd',he⟩,ha⟩ := mem_closure_iff_nhds.mp (hd hg) _
    ((hc.d.eventually_eq g).and (hc.e.eventually_eq g))
  exact ⟨a,ha,Prod.ext hd' he⟩

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.GeometricPair
section



/-! # The two monodromy calculations on the same punctured base -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable [TopologicalSpace Γ] {B : Type w} [Group B] {pr : Γ →* B}
    {D : Numbers} {M : System δ ι k} {N : System δ ι L}

structure Punctures (D : Numbers) (pr : Γ →* B) (M : System δ ι k) (N : System δ ι L) where
  Δ : Type u
  [group : Group Δ]
  Z : Type u
  [deck : Group Z]
  a : Δ
  b : Δ
  w : Δ →* Z
  winding : w a = w b
  loops : Subgroup.closure {a,b} = ⊤
  j : w.ker →* Γ
  trivial : ∀ t, pr (j t) = 1
  dense : (pr.ker : Set Γ) ⊆ closure (j.range : Set Γ)
  F : GeometricFibre D ι k a b
  E : GeometricFibre D ι L a b
  comparison : ∀ t : w.ker, M.mat (j t) = F.r t.val ∧ N.mat (j t) = E.r t.val

attribute [instance] Punctures.group Punctures.deck

theorem Punctures.full [CharP k 2] {p : ℕ} [Fact p.Prime] [CharP L p]
    (P : Punctures D pr A.D A.E) (h : A.LocallyConstant)
    (hk : Nat.card k = 2^(2*D.d)) (hL : Nat.card L = p) (hp : 2 < p)
    (K₂ : Kantor ι k) (Kp : PrimeKantor ι L p)
    (hs : ∀ g, pr g = 1 → δ g = 1 ∧ A.S.mat g = 1 ∧ A.T.mat g = 1) :
    A.Full pr.ker := by
  have hf : A.Full P.j.range := from_punctures P.F P.E hk hL hp K₂ Kp P.w P.winding
    P.loops P.j P.comparison (fun t ↦ hs _ (P.trivial t))
  refine hf.of_dense h ?_ P.dense
  rintro _ ⟨t,rfl⟩
  exact P.trivial t


end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.OddInvolution
section


/-! # Every negative involution has symmetric matrix in odd rank -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace System
variable (D S : System δ ι k)

variable {c : Γ}

theorem real_equation (hc : δ c = -1) (hi : c*c = 1) :
    (D.mat c).valᵀ = (D.ν c).val • (D.mat c).val := by
  have he := D.mul c c
  rw [hi,D.one,Polar.act,if_neg (by omega : δ c ≠ 1)] at he
  have hm : (1 : Matrix ι ι k) = (D.mat c).val * ((D.ν c).val • (D.mat c).invᵀ) :=
    congrArg Units.val he
  calc
    _ = (1 : Matrix ι ι k) * (D.mat c).valᵀ := (one_mul _).symm
    _ = _ := by rw [hm,Matrix.mul_assoc,Matrix.smul_mul,← transpose_mul,Units.val_inv,
      transpose_one,Matrix.mul_smul,mul_one]

theorem real_symmetric (hn : Odd (Fintype.card ι)) (hc : δ c = -1) (hi : c*c = 1) :
    (D.mat c).valᵀ = (D.mat c).val := by
  have he := D.real_equation hc hi
  have ht := congrArg Matrix.det he
  rw [Matrix.det_transpose,Matrix.det_smul] at ht
  have hv : (D.ν c).val ^ 2 = 1 := by
    rw [pow_two,← Units.val_mul,← map_mul,hi,map_one,Units.val_one]
  obtain ⟨m,hm⟩ := hn
  rw [hm,pow_succ,pow_mul,hv,one_pow,one_mul] at ht
  have hu : (D.ν c).val = 1 := mul_right_cancel₀
    ((Matrix.isUnit_iff_isUnit_det _).mp (D.mat c).isUnit).ne_zero
    (ht.symm.trans (one_mul _).symm)
  rw [he,hu,one_smul]

end System

end BUFM.Dwork.Matching

end
end


-- Positive.RealCover
section




/-! # The comparison cover has fixed points for all real conjugations -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable {G : Type w} [TopologicalSpace G] {C : Set G} {f : G → Γ}
    {D : Numbers} {e : ι ≃ Index D.r} {s : ℕ} [Finite k] [Finite L]

variable [TopologicalSpace Γ]

omit [Finite k] [Finite L] [TopologicalSpace Γ] in
theorem real_sign (A : Comparison δ ι k L) (hn : Odd (Fintype.card ι))
    (hc : δ c = -1) (hi : c*c = 1) : A.SymmetricAt c :=
  ⟨hc,A.D.real_symmetric hn hc hi,A.S.real_symmetric hn hc hi,
    A.E.real_symmetric hn hc hi,A.T.real_symmetric hn hc hi⟩

omit [Finite k] [Finite L] in
theorem Cover.involution (P : Cover A U) (hn : Odd (Fintype.card ι))
    (hc : δ c = -1) (hi : c*c = 1) : ∃ y, P.H.action c y = y :=
  P.real c (real_sign _ hn hc hi)

theorem involution_cover (F : A.Full U) (h : A.LocallyConstant)
    (Z : SectionData A U D e f C) (t : Targets A D f s)
    (hc : δ c = -1) (hi : c*c = 1) : Nonempty (Cover A U) :=
  matching_cover F h Z t (real_sign A (odd_rank e) hc hi)

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.SectionAtZero
section


/-! # The decomposition of a positive element using the section at zero -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable {G : Type w} [TopologicalSpace G] {C : Set G} {f : G → Γ}
    {D : Numbers} {e : ι ≃ Index D.r} {s : ℕ} [Finite k] [Finite L]

variable [TopologicalSpace Γ]

variable {B : Type w} [Group B] [Group G] {J : G →* B} {pr : Γ →* B} {σ : B →* ℤ}
    {j : G →* Γ}

structure PullbackSection (δ : Γ →* ℤ) (σ : B →* ℤ)
    (pr : Γ →* B) (J : G →* B) (j : G →* Γ) : Prop where
  commutes : ∀ x, pr (j x) = J x
  sign : ∀ x, δ x = σ (pr x)
  positive : σ.ker = J.range
  cont : Continuous j

omit [Finite k] [Finite L] in
theorem PullbackSection.factor (h : PullbackSection δ σ pr J j)
    (x : Γ) (hx : δ x = 1) : ∃ a ∈ pr.ker, ∃ t, a*j t = x := by
  have he : pr x ∈ J.range := by
    rw [← h.positive,MonoidHom.mem_ker,← h.sign,hx]
  obtain ⟨t,ht⟩ := he
  exact ⟨x*(j t)⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,h.commutes,ht,mul_inv_cancel],
    t,by rw [mul_assoc,inv_mul_cancel,mul_one]⟩

omit [Finite k] [Finite L] in
theorem section_at_zero (h : PullbackSection δ σ pr J j)
    (hc : A.LocallyConstant) (hd : Dense C)
    (hx : ∀ t ∈ C, Nonempty (AtZero D e (A.D.mat (j t))))
    (hy : ∀ t ∈ C, Nonempty (AtZero D e (A.E.mat (j t)))) :
    SectionData A pr.ker D e j C :=
  ⟨h.factor,hd,hc.d.comp_continuous h.cont,hc.e.comp_continuous h.cont,
    hc.s.comp_continuous h.cont,hc.t.comp_continuous h.cont,hx,hy⟩

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.InfiniteBraid
section


/-! # Injectivity of monomial operators on arbitrary spaces of functions -/
noncomputable section
namespace BUFM.Control
open Matrix Module Iwahori Diagonal
universe u v w
set_option maxHeartbeats 1200000

variable {F V Y W G D I : Type u} [Field F] [AddCommGroup V] [Module F V]
    [Group W] [Group G] [CommGroup D] {N : Subgroup G} {χ : N →* D}
    {L : Length W} {T : W → Module.End F V} {p j : ℕ}

theorem regular_left (x : Module.End F V) [CharZero F]
    (h : Quadratic.{u,u,u} p j (RingHom.id _) x) : Function.Injective x := by
  obtain ⟨A,B,_,_,_,_,π,q,b,_,_,_,_,hq,e⟩ := h
  change x*x = (q : Module.End F V) + (∑ i : A, b (π i))*x at e
  apply (injective_iff_map_eq_zero x).mpr
  intro v hv
  have hc := congrArg (fun f : Module.End F V ↦ f v) e
  simp only [Module.End.mul_apply,hv,map_zero,LinearMap.add_apply,add_zero] at hc
  have eq : (q : Module.End F V) = (q : F) • (1 : Module.End F V) := by
    rw [Nat.cast_smul_eq_nsmul,nsmul_one]
  rw [eq,LinearMap.smul_apply,Module.End.one_apply] at hc
  exact (smul_eq_zero.mp hc.symm).resolve_left (Nat.cast_ne_zero.mpr hq.ne')

theorem regular_braid (h : Braid L T)
    (hs : ∀ s ∈ L.simple, Function.Injective (T s)) (w : W) :
    Function.Injective (T w) := by
  induction w using WellFounded.induction (measure L.len).wf with
  | h w ih =>
    by_cases he : L.len w = 0
    · have hi := (h.zero ((L.inv w).trans he) w).symm
      rw [inv_mul_cancel,h.identity] at hi
      intro v u hv
      have hw (a : V) : T w⁻¹ (T w a) = a := by
        rw [← Module.End.mul_apply,hi,Module.End.one_apply]
      exact (hw v).symm.trans ((congrArg (T w⁻¹) hv).trans (hw u))
    obtain ⟨s,hh,ht⟩ := L.lower w he
    rw [h.lower hh ht]
    exact (hs s hh).comp (ih (s*w) (show L.len (s*w) < L.len w by omega))

theorem IwahoriAction.regular [CharZero F] [Fact p.Prime] [MulAction D Y]
    {M : Type u} [MulAction G M] {π : M → Y} {m : W →* G}
    {a : W → Module.End F (Y → F)} (A : IwahoriAction χ π m L a) (hj : 0 < j)
    (h : ∀ z ∈ L.simple, RootData p j χ π (m z) (a z)) (w : W) :
    Function.Injective (a w) := by
  apply regular_braid A.braid _ w
  intro z hz
  exact regular_left (a z) (RootData.provides (p:=p) (O:=F)
    (RingHom.id (Module.End F (Y → F))) (a z) A.onto A.quotient A.action
    (fun d ↦ shift d) (fun _ ↦ rfl) hj (h z hz))


end BUFM.Control

end
end


-- Positive.CoefficientTest
section




/-! # Testing a finite Hecke sum against arbitrary matrix coefficients -/
noncomputable section
namespace BUFM.Control
open Module Iwahori Diagonal Adeles
universe u v w
set_option maxHeartbeats 1200000

variable {F V Y W G D I : Type u} [Field F] [AddCommGroup V] [Module F V]
    [Group W] [Group G] [CommGroup D] {N : Subgroup G} {χ : N →* D}
    {L : Length W} {T : W → Module.End F V} {p j : ℕ}

variable {r : G →* Module.End F V} {v : V} {s : G} {Q : Level G Y}
    {u : Module.End F (Y → F)} [Fintype I]

omit [Fintype I] in
theorem factors_coefficient (h : Kernel Q χ)
    (fix : ∀ a : N, χ a = 1 → r a.val v = v) (l : V →ₗ[F] F) :
    ∃ f : Y → F, ∀ g, f (Q.π g) = l (r g⁻¹ v) := by
  refine ⟨fun y ↦ l (r (Q.sectionAt y)⁻¹ v),fun g ↦ ?_⟩
  obtain ⟨a,ha,he⟩ := (h _ _).mp (Q.at_point (Q.π g)).symm
  change a.val * g = Q.sectionAt _ at he
  dsimp only
  rw [← he,mul_inv_rev,map_mul,Module.End.mul_apply]
  exact congrArg (fun x ↦ l (r g⁻¹ x)) (fix a⁻¹ (by rw [map_inv,ha,inv_one]))

theorem test_coefficient (h : Kernel Q χ) {C : Common χ s I} (e : C.Formula Q.π u)
    (hi : Function.Injective u) (fix : ∀ a : N, χ a = 1 → r a.val v = v)
    (hz : Jacquet.positiveSum r C.below v = 0) : v = 0 := by
  by_contra hn
  obtain ⟨l,hl,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem
    (show v ∉ (⊥ : Submodule F V) by simpa using hn) inferInstance
  obtain ⟨f,hf⟩ := factors_coefficient h fix l
  have hh : u f = 0 := by
    funext y
    obtain ⟨g,rfl⟩ := Q.onto y
    rw [e]
    change (∑ i, f (Q.π ((C.reps i)⁻¹ * g))) = 0
    simp only [hf,mul_inv_rev,inv_inv,map_mul,Module.End.mul_apply]
    rw [← map_sum,← map_sum]
    rw [Jacquet.positiveSum,LinearMap.sum_apply] at hz
    change (∑ i, r (C.reps i) v) = 0 at hz
    rw [hz,map_zero,map_zero]
  have h₀ := hi (hh.trans u.map_zero.symm)
  have hy := hf 1
  rw [h₀,inv_one,map_one,Module.End.one_apply] at hy
  exact hl hy.symm


end BUFM.Control

end
end
