import CoreBatch00278
import BUFM.DualityLaw
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import BUFM.OrdinarySummands
import CoreBatch00191
import CoreBatch00110


-- Positive.QuotientCharacter
section


/-! # The character on two consecutive Galois subspaces -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (ι → F)} {x : ι → F}

def Stable (R : G →* Matrix ι ι F) (U : Submodule F (ι → F)) : Prop :=
  ∀ g, ∀ x ∈ U, R g *ᵥ x ∈ U

def ByScalar (R : G →* Matrix ι ι F) (U V : Submodule F (ι → F)) (δ : G →* F) :=
  ∀ g, ∀ x ∈ V, R g *ᵥ x - δ g • x ∈ U

omit [DecidableEq ι] [Fintype ι] in
theorem only_scalar (hn : x ∉ U) {a b : F} {y : ι → F}
    (ha : y - a • x ∈ U) (hb : y - b • x ∈ U) : a = b := by
  have hm := U.sub_mem hb ha
  rw [sub_sub_sub_cancel_left,← sub_smul] at hm
  by_contra h
  exact hn ((U.smul_mem_iff (sub_ne_zero.mpr h)).mp hm)

theorem quotient_character (hU : U ≤ V) (hd : finrank F V = finrank F U + 1)
    (hu : Stable R U) (hv : Stable R V) :
    ∃ δ : G →* F, ByScalar R U V δ := by
  obtain ⟨x,hx,hn⟩ := one_more hU hd
  choose f hf using fun g ↦ modulo hU hd hx hn _ (hv g x hx)
  have hone : f 1 = 1 := by
    apply only_scalar hn (hf 1)
    rw [map_one,one_mulVec,one_smul,sub_self]
    exact U.zero_mem
  have hmul (g h : G) : f (g*h) = f g * f h := by
    apply only_scalar hn (hf _)
    have h₀ := U.add_mem (hu g _ (hf h)) (U.smul_mem (f h) (hf g))
    rw [mulVec_sub,mulVec_smul,smul_sub,smul_smul,mul_comm (f h),
      sub_add_sub_cancel,mulVec_mulVec,← map_mul] at h₀
    exact h₀
  refine ⟨⟨⟨f,hone⟩,hmul⟩,fun g y hy ↦ ?_⟩
  obtain ⟨c,hc⟩ := modulo hU hd hx hn y hy
  have h₀ := U.add_mem (U.sub_mem (hu g _ hc) (U.smul_mem (f g) hc))
    (U.smul_mem c (hf g))
  rw [mulVec_sub,mulVec_smul,smul_sub,smul_sub,smul_comm (f g) c] at h₀
  convert h₀ using 1
  change R g *ᵥ y - f g • y = _
  abel

end Weil

end BUFM.Periods

end
end


-- Positive.AQuotientCharacterIsAMatrixCoefficient
section


/-! # Reading the character on a line quotient as a matrix coefficient -/
noncomputable section
namespace BUFM.Periods.Weil
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000
variable {G I E F ι : Type u} [Field E] [Field F] [Group G] [Group I]
    [Fintype ι] [DecidableEq ι] {u₁ : I →* G} {δ : G →* E}
    {R : G →* Matrix ι ι E} {U V : Submodule E (ι → E)}

theorem ByScalar.coefficient (h : ByScalar R U V δ) (hl : U ≤ V)
    (hd : finrank E V = finrank E U + 1) :
    ∃ x y : ι → E, ∀ g, δ g = ∑ i, (∑ j, R g i j * x j) * y i := by
  obtain ⟨x,hx,hn⟩ := one_more hl hd
  obtain ⟨f,hf,hU⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hn inferInstance
  let b := Pi.basisFun E ι
  refine ⟨x,fun i ↦ f (b i) * (f x)⁻¹,fun g ↦ ?_⟩
  have hmem : f (R g *ᵥ x - δ g • x) ∈ U.map f := ⟨_,h g x hx,rfl⟩
  rw [hU,Submodule.mem_bot,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hmem
  have e := congrArg f (b.sum_repr (R g *ᵥ x))
  rw [map_sum,hmem] at e
  simp only [b,Pi.basisFun_repr,map_smul,smul_eq_mul] at e
  simp only [← mul_assoc,← Finset.sum_mul]
  exact (mul_inv_cancel_right₀ hf _).symm.trans
    (congrArg (fun a ↦ a * (f x)⁻¹) e.symm)

end BUFM.Periods.Weil

end
end


-- Positive.ContinuityOfTheCharacterOnALineQuotient
section


/-! # Continuity after realization over the larger coefficient field -/
noncomputable section
namespace BUFM.Periods.Weil
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000
variable {G I E F ι : Type u} [Field E] [Field F] [Group G] [Group I]
    [Fintype ι] [DecidableEq ι] {u₁ : I →* G} {δ : G →* E}
    {R : G →* Matrix ι ι E} {U V : Submodule E (ι → E)}

variable [TopologicalSpace I] [TopologicalSpace F] [IsTopologicalRing F]

theorem ByScalar.continuous (h : ByScalar R U V δ) (hl : U ≤ V)
    (hd : finrank E V = finrank E U + 1) (f : E →+* F)
    (hc : ∀ i j, Continuous fun g ↦ f (R (u₁ g) i j)) :
    Continuous ((f.toMonoidHom.comp δ).comp u₁) := by
  obtain ⟨x,y,e⟩ := h.coefficient hl hd
  change Continuous (fun g ↦ f (δ (u₁ g)))
  simp only [e,map_sum,map_mul]
  exact continuous_finset_sum _ fun i _ ↦ (continuous_finset_sum _ fun j _ ↦
    (hc i j).mul continuous_const).mul continuous_const

end BUFM.Periods.Weil

end
end


-- Positive.DualCharacterPair
section




/-! # The direct sum of the two inverse primitive character spaces -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix CompactSupport
universe u v w
set_option maxHeartbeats 1200000

variable {Γ : Type v} [Group Γ] {δ : Γ →* ℤ} {ι O k : Type u} [Fintype ι]
    [DecidableEq ι] [CommRing O] [Field k] {μ : Γ →* Oˣ}


def cross (ι O : Type u) [Fintype ι] [DecidableEq ι] [CommRing O] :
    Matrix (ι ⊕ ι) (ι ⊕ ι) O :=
  fromBlocks 0 1 (-1) 0

def block (s : ℤ) (A B : Matrix ι ι O) :=
  if s = 1 then fromBlocks A 0 0 B else fromBlocks 0 A B 0

/-- The chosen bases of the two character parts are dual for the alternating pairing.
At a negative element the two summands are exchanged. -/
structure Action (δ : Γ →* ℤ) (μ : Γ →* Oˣ) (ι : Type u) [Fintype ι] [DecidableEq ι] where
  full : Γ →* GL (ι ⊕ ι) O
  a : Γ → Matrix ι ι O
  b : Γ → Matrix ι ι O
  blocks : ∀ g, (full g).val = block (δ g) (a g) (b g)
  pairing : ∀ g, (full g).valᵀ * cross ι O * (full g).val = (μ g).val • cross ι O

namespace Action
variable (T : Action δ μ ι)

theorem identity : T.a 1 = 1 := by
  have h := (T.blocks 1).symm
  rw [map_one,map_one,Units.val_one,block,if_pos rfl,← fromBlocks_one,fromBlocks_inj] at h
  exact h.1

theorem product (g h : Γ) : T.a (g*h) = T.a g * (if δ g = 1 then T.a h else T.b h) := by
  have he := (T.blocks (g*h)).symm
  rw [map_mul,map_mul,Units.val_mul,T.blocks,T.blocks] at he
  rcases sign_cases δ g with hg|hg <;> rcases sign_cases δ h with hh|hh <;>
    simp [block,hg,hh,fromBlocks_multiply,fromBlocks_inj] at he ⊢ <;> tauto

theorem invertible (g : Γ) : IsUnit (T.a g) := by
  let U := if δ g = 1 then T.a g⁻¹ else T.b g⁻¹
  have h : T.a g * U = 1 := by rw [← T.product,mul_inv_cancel,T.identity]
  exact ⟨⟨_,U,h,Matrix.mul_eq_one_comm.mp h⟩,rfl⟩

def top (g : Γ) : GL ι O := (T.invertible g).unit

end Action

end BUFM.Dwork.DualPair

end
end


-- Positive.IntegralCharacterIdempotents
section


/-! # Integral idempotents for distinct diagonal characters -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

/-- Integral Fourier projector with c equal to the reciprocal of the group order. -/
def part (a : H →* Matrix V V O) (χ : H →* Oˣ) (c : O) :=
  c • ∑ h, (χ h⁻¹).val • a h

theorem left (a : H →* Matrix V V O) (χ : H →* Oˣ) (c : O) (g : H) :
    a g * part a χ c = (χ g).val • part a χ c := by
  rw [part,Matrix.mul_smul,smul_comm _ c]
  congr 1
  rw [Matrix.mul_sum,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h ↦ ?_)
  simp only [Equiv.coe_mulLeft,Matrix.mul_smul,smul_smul,← Units.val_mul,← map_mul]
  rw [_root_.mul_inv_rev,mul_left_comm g h⁻¹,mul_inv_cancel,mul_one]

theorem right (a : H →* Matrix V V O) (χ : H →* Oˣ) (c : O) (g : H) :
    part a χ c * a g = (χ g).val • part a χ c := by
  rw [← left,part,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  simp_rw [Matrix.smul_mul,Matrix.mul_smul,← map_mul,mul_comm g]

theorem idem (a : H →* Matrix V V O) (χ : H →* Oˣ) (hc : c * (Fintype.card H : O) = 1) :
    part a χ c * part a χ c = part a χ c := by
  conv_lhs => lhs; unfold part
  rw [Matrix.smul_mul,Matrix.sum_mul]
  simp_rw [Matrix.smul_mul,left,smul_smul,← Units.val_mul,← map_mul,inv_mul_cancel,
    map_one,Units.val_one,one_smul]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul O,smul_smul,hc,one_smul]

theorem off [IsDomain O] (a : H →* Matrix V V O) (c : O) (hn : χ ≠ ψ) :
    part a χ c * part a ψ c = 0 := by
  obtain ⟨g,hg⟩ : ∃ g, (χ g).val ≠ (ψ g).val := by
    by_contra! h
    exact hn (MonoidHom.ext fun g ↦ Units.ext (h g))
  have h := Matrix.mul_assoc (part a χ c) (a g) (part a ψ c)
  rw [right,left,Matrix.smul_mul,Matrix.mul_smul] at h
  ext i j
  exact (mul_eq_mul_right_iff.mp (congrFun (congrFun h i) j)).resolve_left hg

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.CupProductIdempotents
section


/-! # Adjoints and Galois conjugation of the integral projectors -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

/-- Orthogonality for the perfect cup product on the whole cohomology.
There is no assumption about the restriction of this pairing to a summand. -/
theorem adjoint (χ : H →* Oˣ) (c : O) {J : Matrix V V O}
    (hc : ∀ g, (a g)ᵀ * J * a g = J) :
    (part a χ c)ᵀ * J = J * part a χ⁻¹ c := by
  have he (g : H) : (a g)ᵀ * J = J * a g⁻¹ := by
    conv_rhs => lhs; rw [← hc g]
    rw [Matrix.mul_assoc _ (a g),← map_mul,mul_inv_cancel,map_one,Matrix.mul_one]
  rw [part,transpose_smul,transpose_sum,Matrix.smul_mul,part,Matrix.mul_smul,
    Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv H) _ _ (fun g ↦ ?_)
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,he]
  simp

theorem transport (χ : H →* Oˣ) (c : O) {R : Matrix V V O} {d : ℤ}
    (hc : ∀ g, R * a g = a (if d = 1 then g else g⁻¹) * R) :
    R * part a χ c = (if d = 1 then part a χ c else part a χ⁻¹ c) * R := by
  by_cases hd : d = 1
  · rw [if_pos hd,part,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
    simp_rw [Matrix.smul_mul,Matrix.mul_smul,hc,if_pos hd]
  rw [if_neg hd,part,part,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv H) _ _ (fun g ↦ ?_)
  rw [Matrix.smul_mul,Matrix.mul_smul,hc,if_neg hd]
  simp

/-- Two orthogonal idempotents exchanged by the adjoint involution. -/
structure Parts (δ : Γ →* ℤ) (μ : Γ →* Oˣ) (V : Type u) [Fintype V] [DecidableEq V] where
  J : GL V O
  P : Matrix V V O
  Q : Matrix V V O
  s : Γ →* Matrix V V O
  skew : J.valᵀ = -J.val
  sim : ∀ g, (s g)ᵀ * J.val * s g = (μ g).val • J.val
  idem : P * P = P
  adj : Pᵀ * J.val = J.val * Q
  pq : P * Q = 0
  qp : Q * P = 0
  plus : ∀ g, s g * P = (if δ g = 1 then P else Q) * s g
  minus : ∀ g, s g * Q = (if δ g = 1 then Q else P) * s g

def parts [IsDomain O] (J : GL V O) (s : Γ →* Matrix V V O)
    (hs : J.valᵀ = -J.val) (hm : ∀ g, (s g)ᵀ * J.val * s g = (μ g).val • J.val)
    (hp : ∀ h, (a h)ᵀ * J.val * a h = J.val)
    (ht : ∀ g h, s g * a h = a (if δ g = 1 then h else h⁻¹) * s g)
    (hn : χ ≠ χ⁻¹) (hc : c * (Fintype.card H : O) = 1) : Parts δ μ V where
  J := J
  P := part a χ c
  Q := part a χ⁻¹ c
  s := s
  skew := hs
  sim := hm
  idem := idem a χ hc
  adj := adjoint χ c hp
  pq := off _ _ hn
  qp := off _ _ hn.symm
  plus g := transport χ c (ht g)
  minus g := by simpa only [inv_inv] using transport χ⁻¹ c (ht g)

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.FramesFromTrace
section



/-! # Integral coordinates on a summand from its characteristic-zero trace -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

/-- A basis and its coordinate retraction, both defined over the original ring. -/
structure Frame (P : Matrix V V O) (ι : Type u) [Fintype ι] [DecidableEq ι] where
  U : Matrix V ι O
  L : Matrix ι V O
  ul : U * L = P
  lu : L * U = 1

variable {P : Matrix V V O}

theorem fixed_map (h : P * P = P) : Control.Idempotent P.toLin' := by
  have ht := congrArg Matrix.toLin' h
  rw [toLin'_mul] at ht
  exact fun x ↦ DFunLike.congr_fun ht x

theorem frame_of_rank [IsLocalRing O] (h : P * P = P)
    (hr : finrank O (LinearMap.range P.toLin') = Fintype.card ι) : Nonempty (Frame P ι) := by
  let M := LinearMap.range P.toLin'
  obtain ⟨_,_⟩ := (fixed_map h).free
  let e : M ≃ₗ[O] (ι → O) := LinearEquiv.ofFinrankEq _ _ (hr.trans (Module.finrank_pi O).symm)
  let u := M.subtype.comp e.symm.toLinearMap
  let l := e.toLinearMap.comp P.toLin'.rangeRestrict
  refine ⟨⟨LinearMap.toMatrix' u,LinearMap.toMatrix' l,?_,?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp]
    have he : u.comp l = P.toLin' := by
      apply LinearMap.ext
      intro x
      change (e.symm (e (P.toLin'.rangeRestrict x))).val = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [he,LinearMap.toMatrix'_toLin']
  rw [← LinearMap.toMatrix'_comp]
  have he : l.comp u = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e ((P.toLin'.rangeRestrict.comp M.subtype) (e.symm x)) = x
    rw [(fixed_map h).split]
    exact e.apply_symm_apply _
  rw [he,LinearMap.toMatrix'_id]

theorem frame [IsLocalRing O] [CharZero O] (h : P * P = P)
    (ht : P.trace = (Fintype.card ι : O)) : Nonempty (Frame P ι) := by
  let n := finrank O (LinearMap.range P.toLin')
  obtain ⟨F⟩ := frame_of_rank (V := V) (O := O) (P := P) (ι := ULift.{u} (Fin n)) h
    (by simp only [Fintype.card_ulift,Fintype.card_fin];rfl)
  have he := ht
  rw [← F.ul,trace_mul_comm,F.lu,trace_one,Fintype.card_ulift,Fintype.card_fin] at he
  exact frame_of_rank (V := V) (O := O) (P := P) (ι := ι) h (Nat.cast_injective he)

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.FramesForInverseCharacters
section


/-! # Dual bases and the perfect alternating pairing in residual characteristic two -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

namespace Parts
variable (C : Parts δ μ V) (F : Frame C.P ι)

/-- The coordinates on the inverse summand are forced by the cup product. -/
def dual : Frame C.Q ι where
  U := (C.J⁻¹).val * F.Lᵀ
  L := F.Uᵀ * C.J.val
  ul := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (C.J⁻¹).val,← transpose_mul,F.ul,
      Matrix.mul_assoc,C.adj,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  lu := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ C.J.val,Units.mul_inv,Matrix.mul_one,
      ← transpose_mul,F.lu,transpose_one]

omit [DecidableEq V] in
theorem fix_right {A : Matrix V V O} (T : Frame A ι) : T.L * A = T.L := by
  conv_lhs => rhs; rw [← T.ul]
  rw [← Matrix.mul_assoc,T.lu,Matrix.one_mul]

omit [DecidableEq V] in
theorem fix_left {A : Matrix V V O} (T : Frame A ι) : A * T.U = T.U := by
  conv_lhs => lhs; rw [← T.ul]
  rw [Matrix.mul_assoc,T.lu,Matrix.mul_one]

omit [DecidableEq V] in
theorem vanishing {A B : Matrix V V O} (S : Frame A ι) (T : Frame B ι)
    (hz : A * B = 0) : S.L * T.U = 0 := by
  rw [← fix_right S,← fix_left T,← Matrix.mul_assoc,Matrix.mul_assoc S.L,hz,
    Matrix.mul_zero,Matrix.zero_mul]

theorem pairing : C.J.val * (C.dual F).U = F.Lᵀ := by
  change C.J.val * ((C.J⁻¹).val * F.Lᵀ) = F.Lᵀ
  rw [← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]

theorem negative : (C.dual F).Uᵀ * C.J.val = -F.L := by
  have h := congrArg Matrix.transpose (C.pairing F)
  rw [transpose_mul,C.skew,Matrix.mul_neg,transpose_transpose,neg_eq_iff_eq_neg] at h
  exact h

theorem inverse_coordinates : F.Uᵀ * C.J.val = (C.dual F).L := rfl

theorem gram :
    F.Uᵀ * C.J.val * F.U = 0 ∧ (C.dual F).Uᵀ * C.J.val * (C.dual F).U = 0 ∧
    F.Uᵀ * C.J.val * (C.dual F).U = 1 ∧ (C.dual F).Uᵀ * C.J.val * F.U = -1 := by
  rw [C.negative,C.inverse_coordinates,Matrix.neg_mul,Matrix.neg_mul,F.lu,
    (C.dual F).lu,vanishing F _ C.pq,vanishing _ F C.qp,neg_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Parts

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.AlternatingDirectSum
section


/-! # The perfect alternating form on the direct sum of inverse summands -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

namespace Parts
variable (C : Parts δ μ V) (F : Frame C.P ι)

def cols (U B : Matrix V ι O) : Matrix V (ι ⊕ ι) O :=
  Matrix.of fun i ↦ Sum.elim (U i) (B i)

def rows (L N : Matrix ι V O) : Matrix (ι ⊕ ι) V O :=
  Matrix.of (Sum.elim L N)

omit [DecidableEq V] [DecidableEq ι] [Fintype ι] [Fintype V] [CommRing O] in
theorem swap (U B : Matrix V ι O) : (cols U B)ᵀ = rows Uᵀ Bᵀ := by
  ext (i|i) j <;> rfl

omit [DecidableEq V] [DecidableEq ι] [Fintype V] in
theorem sum_parts (U B : Matrix V ι O) (L N : Matrix ι V O) :
    cols U B * rows L N = U * L + B * N := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  rfl

omit [DecidableEq V] [DecidableEq ι] [Fintype ι] in
theorem four_parts (L N : Matrix ι V O) (U B : Matrix V ι O) :
    rows L N * cols U B = fromBlocks (L * U) (L * B) (N * U) (N * B) := by
  ext (i|i) (j|j) <;> rfl

omit [DecidableEq V] [DecidableEq ι] [Fintype ι] in
theorem act_rows (L N : Matrix ι V O) (X : Matrix V V O) :
    rows L N * X = rows (L * X) (N * X) := by
  ext (i|i) j <;> rfl

def embed := cols F.U (C.dual F).U

def retract := rows F.L (C.dual F).L

theorem projection : C.embed F * C.retract F = C.P + C.Q := by
  rw [embed,retract,sum_parts,F.ul,(C.dual F).ul]

theorem coord : C.retract F * C.embed F = 1 := by
  rw [embed,retract,four_parts,F.lu,(C.dual F).lu,vanishing _ _ C.pq,
    vanishing _ _ C.qp,fromBlocks_one]

theorem standard_form : (C.embed F)ᵀ * C.J.val * C.embed F = cross ι O := by
  rw [embed,swap,act_rows,four_parts,(C.gram F).1,(C.gram F).2.1,
    (C.gram F).2.2.1,(C.gram F).2.2.2,cross]

end Parts

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.TateSign
section


/-! # The component sign and the polarization multiplier in dual bases -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix CompactSupport
universe u v w
set_option maxHeartbeats 1200000

variable {Γ : Type v} [Group Γ] {δ : Γ →* ℤ} {ι O k : Type u} [Fintype ι]
    [DecidableEq ι] [CommRing O] [Field k] {μ : Γ →* Oˣ}

namespace Action
variable (T : Action δ μ ι)

def scalar (δ : Γ →* ℤ) (μ : Γ →* Oˣ) : Γ →* Oˣ :=
  ((Int.castRingHom O).toMonoidHom.comp δ).toHomUnits * μ

theorem scalar_val (g : Γ) :
    ((scalar δ μ) g).val = (δ g : O) * (μ g).val := rfl

theorem form (g : Γ) : (T.a g)ᵀ * T.b g = ((scalar δ μ) g).val • (1 : Matrix ι ι O) := by
  have h := T.pairing g
  rw [T.blocks,cross] at h
  rw [scalar_val]
  rcases sign_cases δ g with hg | hg
  · simp [block,hg,fromBlocks_transpose,fromBlocks_multiply,
      fromBlocks_smul,fromBlocks_inj] at h ⊢
    exact h.1
  · simp [block,hg,fromBlocks_transpose,fromBlocks_multiply,
      fromBlocks_smul,fromBlocks_inj] at h ⊢
    exact h.2

theorem bottom (g : Γ) : T.b g = (Polar.twist (scalar δ μ g) (T.top g)).val := by
  have h := congrArg (fun z ↦ (T.top g).invᵀ * z) (T.form g)
  dsimp only at h
  change (T.top g).invᵀ * ((T.top g).valᵀ * T.b g) = _ at h
  rw [← mul_assoc,← transpose_mul,Units.val_inv,transpose_one,one_mul,Matrix.mul_smul,mul_one] at h
  exact h

theorem top_mul (g h : Γ) :
    T.top (g*h) = T.top g * Polar.act δ (scalar δ μ) g h (T.top h) := by
  apply Units.ext
  change T.a (g*h) = _
  rw [T.product,T.bottom,Polar.act,Units.val_mul]
  split <;> rfl

end Action

end BUFM.Dwork.DualPair

end
end


-- Positive.DualAtConjugation
section



/-! # The integral pairing matrix at a real involution -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix CompactSupport
universe u v w
set_option maxHeartbeats 1200000

variable {Γ : Type v} [Group Γ] {δ : Γ →* ℤ} {ι O k : Type u} [Fintype ι]
    [DecidableEq ι] [CommRing O] [Field k] {μ : Γ →* Oˣ}

namespace Action
variable (T : Action δ μ ι)

variable {c : Γ} {G : Type w} [Group G] {i : G →* Γ}

theorem cross_inverse (hc : δ c = -1) (hi : c*c = 1) : T.b c = (T.top c).inv := by
  have h := T.product c c
  rw [hi,T.identity,if_neg (by omega : δ c ≠ 1)] at h
  change (1 : Matrix ι ι O) = (T.top c).val * T.b c at h
  rw [← one_mul (T.b c),← (T.top c).inv_val,mul_assoc,← h,mul_one]

theorem symmetric (hc : δ c = -1) (hi : c*c = 1) (hm : μ c = -1) :
    (T.top c).valᵀ = (T.top c).val := by
  have h := T.form c
  rw [T.cross_inverse hc hi,scalar_val,hc,hm] at h
  simp only [Int.cast_neg,Int.cast_one,Units.val_neg,Units.val_one,neg_mul_neg,
    one_mul,one_smul] at h
  change (T.top c).valᵀ * (T.top c).inv = 1 at h
  rw [← mul_one (T.top c).valᵀ,← (T.top c).inv_val,← mul_assoc,h,one_mul]

def even (i : G →* Γ) (he : ∀ g, δ (i g) = 1) : G →* GL ι O where
  toFun g := T.top (i g)
  map_one' := by rw [map_one]; exact Units.ext T.identity
  map_mul' g h := by rw [map_mul,T.top_mul,Polar.act,if_pos (he g)]

theorem equation (he : ∀ g, δ (i g) = 1) (hc : δ c = -1) {σ : G → G}
    (hs : ∀ g, i (σ g) * c = c * i g) :
    Correction.Equation σ (T.even i he) (T.top c) (μ.comp i) := by
  intro g
  have e := congrArg T.top (hs g)
  rw [T.top_mul,T.top_mul,Polar.act,if_pos (he _),Polar.act,if_neg (by omega : δ c ≠ 1)] at e
  change (T.top (i (σ g))).val * (T.top c).val * (T.top (i g)).valᵀ =
    (μ (i g)).val • (T.top c).val
  rw [← Units.val_mul,e,Units.val_mul]
  change (T.top c).val * ((scalar δ μ (i g)).val • (T.top (i g)).invᵀ) * _ = _
  rw [scalar_val,he,Int.cast_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,← transpose_mul,Units.val_inv,transpose_one,mul_one]

end Action

end BUFM.Dwork.DualPair

end
end


-- Positive.IntegralPairAction
section


/-! # The arithmetic action on a pair of character spaces -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

namespace Parts
variable (C : Parts δ μ V) (F : Frame C.P ι)

theorem invariant (g : Γ) :
    C.s g * (C.P + C.Q) = (C.P + C.Q) * C.s g := by
  rw [Matrix.mul_add,Matrix.add_mul,C.plus,C.minus]
  split
  · rfl
  · exact add_comm _ _

def matrix (g : Γ) := C.retract F * C.s g * C.embed F

theorem intertwine (g : Γ) :
    C.embed F * C.matrix F g = C.s g * C.embed F := by
  rw [matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,C.projection,← C.invariant,
    ← C.projection F,Matrix.mul_assoc,Matrix.mul_assoc _ _ (C.embed F),C.coord,Matrix.mul_one]

def representation : Γ →* Matrix (ι ⊕ ι) (ι ⊕ ι) O where
  toFun := C.matrix F
  map_one' := by rw [matrix,map_one,Matrix.mul_one,C.coord]
  map_mul' g h := by
    conv_rhs => lhs; unfold matrix
    rw [Matrix.mul_assoc _ (C.embed F),C.intertwine,matrix,map_mul]
    simp only [Matrix.mul_assoc]

theorem preserves (g : Γ) :
    (C.matrix F g)ᵀ * cross ι O * C.matrix F g = (μ g).val • cross ι O := by
  rw [← C.standard_form F,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,
    C.intertwine,Matrix.mul_assoc _ (C.embed F),C.intertwine,
    transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc C.J.val,
    ← Matrix.mul_assoc (C.s g)ᵀ,← Matrix.mul_assoc (C.s g)ᵀ,C.sim,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

end Parts

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.ResidualCharacterPair
section



/-! # Taking the residual polarized system of an integral character pair -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix CompactSupport
universe u v w
set_option maxHeartbeats 1200000

variable {Γ : Type v} [Group Γ] {δ : Γ →* ℤ} {ι O k : Type u} [Fintype ι]
    [DecidableEq ι] [CommRing O] [Field k] {μ : Γ →* Oˣ}

namespace Action
variable (T : Action δ μ ι)

open Matching

def residual (f : O →+* k) : System δ ι k where
  ν := (Units.map f.toMonoidHom).comp (scalar δ μ)
  mat g := GeneralLinearGroup.map f (T.top g)
  one := by rw [show T.top 1 = 1 from Units.ext T.identity,map_one]
  mul g h := by
    rw [T.top_mul,map_mul,Polar.act,Polar.act]
    split
    · rfl
    · congr 1
      apply Units.ext
      ext i j
      exact f.map_mul _ _

theorem top_entry (g : Γ) (i j : ι) : (T.top g).val i j =
    (T.full g).val (.inl i) (.inl j) + (T.full g).val (.inl i) (.inr j) := by
  change T.a g i j = _
  rw [T.blocks,block]
  split <;> simp

variable [TopologicalSpace Γ] {S : Type u} [CommRing S]

theorem top_locally (f : O →+* S)
    (h : IsLocallyConstant fun g ↦ f.mapMatrix (T.full g).val) :
    IsLocallyConstant fun g ↦ f.mapMatrix (T.top g).val := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [h.eventually_eq g] with y he
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply] at *
  rw [T.top_entry,T.top_entry,map_add,map_add]
  exact congrArg₂ (· + ·) (congrFun (congrFun he (.inl i)) (.inl j))
    (congrFun (congrFun he (.inl i)) (.inr j))

theorem residual_locally (f : O →+* k)
    (h : IsLocallyConstant fun g ↦ f.mapMatrix (T.full g).val) :
    IsLocallyConstant (T.residual f).mat := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(T.top_locally f h).eventually_eq g] with y he
  exact Units.ext he

end Action

end BUFM.Dwork.DualPair

end
end


-- Positive.InverseSummandAction
section


/-! # Exchange of the two inverse summands and descent to a single character -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

namespace Parts
variable (C : Parts δ μ V) (F : Frame C.P ι)

omit [DecidableEq V] in
theorem absent {A B D X : Matrix V V O} (S : Frame A ι) (T : Frame B ι)
    (hz : A * D = 0) (he : X * B = D * X) : S.L * X * T.U = 0 := by
  have h : S.L * D = 0 := by
    rw [← fix_right S,Matrix.mul_assoc,hz,Matrix.mul_zero]
  rw [← fix_left T,← Matrix.mul_assoc,Matrix.mul_assoc S.L,he,← Matrix.mul_assoc,
      h,Matrix.zero_mul,Matrix.zero_mul]

def upper (g : Γ) :=
  F.L * C.s g * (if δ g = 1 then F.U else (C.dual F).U)

def lower (g : Γ) :=
  (C.dual F).L * C.s g * (if δ g = 1 then (C.dual F).U else F.U)

theorem form (g : Γ) :
    C.matrix F g = block (δ g) (C.upper F g) (C.lower F g) := by
  have hp := C.plus g
  have hq := C.minus g
  rw [matrix,embed,retract,act_rows,four_parts,upper,lower,block]
  by_cases hg : δ g = 1
  · simp only [if_pos hg] at hp hq ⊢
    rw [absent F _ C.pq hq,absent _ F C.qp hp]
  simp only [if_neg hg] at hp hq ⊢
  rw [absent F F C.pq hp,absent _ _ C.qp hq]

def action : Action δ μ ι where
  full := (C.representation F).toHomUnits
  a := C.upper F
  b := C.lower F
  blocks := C.form F
  pairing := C.preserves F

theorem on_part (g : Γ) (hg : δ g = 1) :
    ((C.action F).top g).val = F.L * C.s g * F.U := by
  change C.upper F g = _
  rw [upper,if_pos hg]

end Parts

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.ContinuousPairedAction
section



/-! # Continuity and the projected matrices on the index-two subgroup -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

namespace Parts
variable (C : Parts δ μ V) (F : Frame C.P ι)

theorem continuous [TopologicalSpace Γ] {B : Type u} [CommRing B] (q : O →+* B)
    (h : IsLocallyConstant fun g ↦ q.mapMatrix (C.s g)) :
    IsLocallyConstant fun g ↦ q.mapMatrix ((C.action F).full g).val := by
  change IsLocallyConstant fun g ↦ (C.retract F * C.s g * C.embed F).map q
  simp_rw [Matrix.map_mul]
  exact h.comp (fun A ↦ (C.retract F).map q * A * (C.embed F).map q)

theorem full_action_on_columns (g : Γ) (hg : δ g = 1) :
    C.s g * F.U = F.U * ((C.action F).top g).val := by
  rw [C.on_part F g hg,← Matrix.mul_assoc,← Matrix.mul_assoc,F.ul,
    ← show C.s g * C.P = C.P * C.s g from by rw [C.plus,if_pos hg],
    Matrix.mul_assoc,fix_left]

end Parts

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.CompressOnSummand
section


/-! # The restricted group action in integral coordinates -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

namespace Frame
variable {P : Matrix V V O} (F : Frame P ι) (r : Γ →* Matrix V V O)
    (h : ∀ g, r g * P = P * r g)

include h in
theorem stable (g : Γ) :
    F.U * (F.L * r g * F.U) = r g * F.U := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,F.ul,← h,Matrix.mul_assoc,Parts.fix_left]

def compress (h : ∀ g, r g * P = P * r g) : Γ →* Matrix ι ι O where
  toFun g := F.L * r g * F.U
  map_one' := by rw [map_one,Matrix.mul_one,F.lu]
  map_mul' g t := by
    rw [Matrix.mul_assoc _ F.U,F.stable r h,map_mul]
    simp only [Matrix.mul_assoc]

def cut (h : ∀ g, r g * P = P * r g) : Γ →* GL ι O := (F.compress r h).toHomUnits

theorem cut_apply (g : Γ) : (F.cut r h g).val = F.L * r g * F.U := rfl

theorem cut_columns (g : Γ) : r g * F.U = F.U * (F.cut r h g).val :=
  (F.stable r h g).symm

end Frame

end Integral
end BUFM.Dwork.DualPair

end
end
