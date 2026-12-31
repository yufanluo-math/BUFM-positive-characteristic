import CoreBatch00558
import CoreBatch00121
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.LinearAlgebra.Matrix.Transvection
import CoreBatch10507
import CoreBatch00300
import CoreBatch10004
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion


-- TPShears
section



/-! # Complete pencils of transvections -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


/-- This allows the zero center and the zero functional. -/
def Pencil (H : Subgroup (GL ι k)) (x : ι → k) (f : Dual k (ι → k)) : Prop :=
  f x = 0 ∧ ∀ t : k, ∃ A ∈ H, ∀ y, action A y = y + (t * f y) • x

theorem zero_center (H : Subgroup (GL ι k)) (f : Dual k (ι → k)) :
    Pencil H 0 f := by
  exact ⟨map_zero f, fun t ↦ ⟨1,H.one_mem,fun y ↦ by simp⟩⟩

theorem zero_form (H : Subgroup (GL ι k)) (x : ι → k) : Pencil H x 0 := by
  exact ⟨rfl, fun t ↦ ⟨1,H.one_mem,fun y ↦ by simp⟩⟩

theorem Pencil.add (hx : Pencil H x f) (hy : Pencil H y f) : Pencil H (x+y) f := by
  refine ⟨by rw [map_add,hx.1,hy.1,add_zero],fun t ↦ ?_⟩
  obtain ⟨A,hA,eA⟩ := hx.2 t
  obtain ⟨B,hB,eB⟩ := hy.2 t
  refine ⟨B*A,H.mul_mem hB hA,fun z ↦ ?_⟩
  rw [map_mul, Module.End.mul_apply,eA,eB,map_add,map_smul,hx.1,smul_zero,
    add_zero,smul_add,add_assoc]

theorem Pencil.plus (hf : Pencil H x f) (hg : Pencil H x g) : Pencil H x (f+g) := by
  refine ⟨by rw [LinearMap.add_apply,hf.1,hg.1,add_zero],fun t ↦ ?_⟩
  obtain ⟨A,hA,eA⟩ := hf.2 t
  obtain ⟨B,hB,eB⟩ := hg.2 t
  refine ⟨B*A,H.mul_mem hB hA,fun z ↦ ?_⟩
  rw [map_mul,Module.End.mul_apply,eA,eB,map_add,map_smul,hg.1,smul_zero,add_zero,
    LinearMap.add_apply,mul_add,add_smul,add_assoc]

theorem Pencil.smul (h : Pencil H x f) (c : k) : Pencil H (c • x) f := by
  refine ⟨by rw [map_smul,h.1,smul_zero],fun t ↦ ?_⟩
  obtain ⟨A,hA,eA⟩ := h.2 (t*c)
  refine ⟨A,hA,fun y ↦ ?_⟩
  rw [eA,smul_smul,mul_right_comm t]

theorem Pencil.scale (h : Pencil H x f) (c : k) : Pencil H x (c • f) := by
  refine ⟨by rw [LinearMap.smul_apply,h.1,smul_zero],fun t ↦ ?_⟩
  obtain ⟨A,hA,eA⟩ := h.2 (t*c)
  refine ⟨A,hA,fun y ↦ ?_⟩
  rw [eA,LinearMap.smul_apply,smul_eq_mul,mul_assoc]

theorem cancel_inv (A : GL ι k) (v : ι → k) : action A⁻¹ (action A v) = v := by
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl

theorem cancel_act (A : GL ι k) (v : ι → k) : action A (action A⁻¹ v) = v := by
  simpa using cancel_inv A⁻¹ v

theorem act_ne (A : GL ι k) (hx : x ≠ 0) : action A x ≠ 0 :=
  fun he ↦ hx ((cancel_inv A x).symm.trans (by rw [he,map_zero]))

theorem Pencil.conj (hf : Pencil H x f) (hA : A ∈ H) :
    Pencil H (action A x) (f.comp (action A⁻¹)) := by
  refine ⟨by rw [LinearMap.comp_apply,cancel_inv,hf.1],fun t ↦ ?_⟩
  obtain ⟨B,hB,e⟩ := hf.2 t
  refine ⟨A*(B*A⁻¹),H.mul_mem hA (H.mul_mem hB (H.inv_mem hA)),fun y ↦ ?_⟩
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,e,map_add,map_smul,
    cancel_act,LinearMap.comp_apply]


end BUFM.Dwork.Pencils
end

end


-- TPPrime
section



/-! # Prime-field transvections extend to complete pencils -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


theorem casts [Fact p.Prime] (hk : Nat.card k = p) (t : k) : ∃ n : ℕ, (n:k) = t := by
  haveI := Nat.finite_of_card_ne_zero (hk.trans_ne (Fact.out : p.Prime).ne_zero)
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hk
  haveI : CharP k p := charP_of_card_eq_prime p hk
  let a := ZMod.castHom (dvd_refl p) k
  obtain ⟨b,rfl⟩ := ((Fintype.bijective_iff_injective_and_card a).mpr
    ⟨a.injective,(ZMod.card p).trans hk.symm⟩).2 t
  exact ⟨b.val,by rw [← map_natCast a,ZMod.natCast_zmod_val]⟩

theorem power_eq (e : ∀ y, action A y = y + (f y) • x) (hf : f x = 0)
    (n : ℕ) (y : ι → k) : action (A^n) y = y + ((n : k) * f y) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',map_mul,Module.End.mul_apply,ih,e,map_add,map_smul,hf,smul_zero,
      add_zero,Nat.cast_succ,add_mul,one_mul,add_smul,add_assoc]

theorem decomp (ht : Transvection A) :
    ∃ x : ι → k, ∃ f : Dual k (ι → k), f x = 0 ∧ ∀ y, action A y = y + (f y) • x := by
  obtain ⟨w,t,he⟩ := Transvections.expression ht
  let f : Dual k (ι → k) := {
    toFun := fun y ↦ t ⬝ᵥ y
    map_add' := dotProduct_add t
    map_smul' := fun a y ↦ dotProduct_smul a t y }
  have hd := det_one_add_replicateCol_mul_replicateRow (ι:=Unit) w t
  rw [← he,add_sub_cancel, ht.2.1] at hd
  refine ⟨w,f,add_left_cancel (hd.symm.trans (add_zero _).symm),fun y ↦ ?_⟩
  rw [act,← sub_add_cancel A.val 1,he,add_mulVec,one_mulVec,
    ← mulVec_mulVec,add_comm]
  ext i
  simp [mulVec,dotProduct,f,Matrix.mul_apply,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

def Generated (H : Subgroup (GL ι k)) : Prop :=
  ∀ A ∈ H, Transvection A →
    ∃ x : ι → k, ∃ f : Dual k (ι → k), Pencil H x f ∧ ∀ y, action A y = y + (f y) • x

theorem prime_generated [Fact p.Prime] (hk : Nat.card k = p) : Generated H := by
  intro A hA ht
  obtain ⟨x,f,hf,e⟩ := decomp ht
  refine ⟨x,f,⟨hf,fun t ↦ ?_⟩,e⟩
  obtain ⟨n,rfl⟩ := casts hk t
  exact ⟨A^n,H.pow_mem hA n,power_eq e hf n⟩


end BUFM.Dwork.Pencils
end

end


-- TPConjugate
section


/-! # Conjugation and transport of linear pencils -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


theorem Pencil.shift (hx : Pencil H x f) (hy : Pencil H y g) (t : k) :
    Pencil H (x+(t*g x) • y) (f + (-(t*f y)) • g) := by
  obtain ⟨A,hA,e⟩ := hy.2 t
  have e' (z : ι → k) : action A⁻¹ z = z - (t*g z) • y := by
    rw [← cancel_inv A (z - (t*g z) • y),e,map_sub,map_smul,hy.1,
      smul_zero,sub_zero,sub_add_cancel]
  have f' : f.comp (action A⁻¹) = f + (-(t*f y)) • g := by
    ext z
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,e',
      map_sub,map_smul,smul_eq_mul]
    ring
  simpa only [e,f'] using hx.conj hA

theorem Pencil.transfer (hx : Pencil H x f) (hy : Pencil H y g)
    (gx : g x ≠ 0) (fy : f y = 0) : Pencil H y f := by
  have ha : Pencil H (x+y) f := by
    simpa [fy,gx] using hx.shift hy (g x)⁻¹
  simpa using (hx.smul (-1)).add ha

theorem Pencil.transpose_transfer (hx : Pencil H x f) (hy : Pencil H y g)
    (gx : g x = 0) (fy : f y ≠ 0) : Pencil H x g := by
  have ha : Pencil H x (f+g) := by
    simpa [gx,fy] using hx.shift hy (-(f y)⁻¹)
  have ee : (-1 : k) • f = -f := by ext; simp
  simpa only [ee,neg_add_cancel_left] using (hx.scale (-1)).plus ha

def Realized (H : Subgroup (GL ι k)) (f : Dual k (ι → k)) : Prop :=
  ∃ x, x ≠ 0 ∧ Pencil H x f

theorem Realized.pencil (hf : Realized H f) (hy : Pencil H y g) (fy : f y ≠ 0)
    (t : k) : Realized H (f + t • g) := by
  obtain ⟨x,hx,h⟩ := hf
  obtain ⟨B,hB,eB⟩ := hy.2 (-(t / f y))
  refine ⟨action B x, act_ne B hx, ?_⟩
  simpa [eB,neg_mul,div_mul_cancel₀ _ fy] using h.shift hy (-(t / f y))


end BUFM.Dwork.Pencils
end

end


-- TPInvariant
section



/-! # Invariant subspaces and transvection generation -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


def Spanned (H : Subgroup (GL ι k)) :=
  H = Subgroup.closure {g | g ∈ H ∧ Transvection g}

theorem invariant (hg : Generated H) (hs : Spanned H) (W : Submodule k (ι → k))
    (h : ∀ x : ι → k, x ≠ 0 → ∀ f : Dual k (ι → k), Pencil H x f →
      ∀ y ∈ W, f y ≠ 0 → x ∈ W) :
    Invariant H W := by
  intro A hA
  have hA' : A ∈ Subgroup.closure {g | g ∈ H ∧ Transvection g} := hs ▸ hA
  suffices Keeps A W ∧ Keeps A⁻¹ W from this.1
  clear hA
  induction hA' using Subgroup.closure_induction with
  | mem B hb =>
    obtain ⟨x,f,ht,e⟩ := hg B hb.1 hb.2
    have h' (y) (hy : y ∈ W) : f y • x ∈ W := by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hf : f y = 0
      · simp [hf]
      exact W.smul_mem _ (h x hx f ht y hy hf)
    constructor
    · intro y hy
      rw [e]
      exact W.add_mem hy (h' _ hy)
    intro y hy
    have ie : action B⁻¹ y = y - f y • x := by
      rw [← cancel_inv B (y - f y • x),e,map_sub,map_smul,ht.1,smul_zero,
        sub_zero,sub_add_cancel]
    rw [ie]
    exact W.sub_mem hy (h' _ hy)
  | one => simp [Keeps]
  | mul B C _ _ ib ic =>
    rw [_root_.mul_inv_rev]
    constructor
    · intro y hy
      rw [map_mul,Module.End.mul_apply]
      exact ib.1 _ (ic.1 y hy)
    intro y hy
    rw [map_mul,Module.End.mul_apply]
    exact ic.2 _ (ib.2 y hy)
  | inv B _ ib =>
    rw [inv_inv]
    exact ib.symm

theorem has_form (hg : Generated H) (hs : Spanned H) (hi : Simple H)
    (hc : 1 < Fintype.card ι) :
    ∃ f, Realized H f ∧ f ≠ 0 := by
  by_contra! h
  letI := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let W : Submodule k (ι → k) := LinearMap.ker (LinearMap.proj i)
  have hw : Invariant H W := by
    apply invariant hg hs W
    intro x hx f hf y _ hy
    exact (hy (by rw [h f ⟨x,hx,hf⟩]; rfl)).elim
  rcases hi W hw with e|e
  · have hm : Pi.single j 1 ∈ W := by
      show (Pi.single j 1 : ι → k) i = 0
      simp [hij]
    rw [e,Submodule.mem_bot] at hm
    simpa using congrFun hm j
  have hm : Pi.single i 1 ∈ W := e.symm ▸ Submodule.mem_top
  change (Pi.single i 1 : ι → k) i = 0 at hm
  simpa using hm


end BUFM.Dwork.Pencils
end

end


-- TPAvoid
section


/-! # Three simultaneous nonvanishing conditions over an odd prime field -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


def Avoid (f : Dual k (ι → k)) (x : ι → k) := x = 0 ∨ f x ≠ 0

theorem Avoid.shift (ha : Avoid f x) (hz : g x = 0) (t : k) : Avoid (f+t • g) x := by
  simpa [Avoid,hz] using ha

theorem Avoid.either (ha : Avoid f x) (g : Dual k (ι → k)) (h₂ : (2:k) ≠ 0) :
    Avoid (f+(1:k) • g) x ∨ Avoid (f+(-1:k) • g) x := by
  rcases ha with h|h
  · exact Or.inl (Or.inl h)
  by_cases he : f x + g x = 0
  · right; right
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,neg_mul,one_mul]
    intro he'
    have eq : (2:k)*f x = 0 := by linear_combination he + he'
    exact mul_ne_zero h₂ h eq
  exact Or.inl (Or.inr (by simpa using he))

theorem multi_avoid (hg : Generated H) (hs : Spanned H) (hi : Simple H)
    (h₂ : (2:k) ≠ 0)
    (hf : Realized H f) (hn : f ≠ 0) (ha : Avoid f x) (hb : Avoid f y)
    (hz : z ≠ 0) :
    ∃ g, Realized H g ∧ Avoid g x ∧ Avoid g y ∧ g z ≠ 0 := by
  let W : Submodule k (ι → k) := {
    carrier := {v | ∀ a, Realized H a → Avoid a x → Avoid a y → a v = 0}
    zero_mem' := fun a _ _ _ ↦ map_zero a
    add_mem' := fun hv hw a hr h₁ h₂ ↦ by rw [map_add,hv a hr h₁ h₂,hw a hr h₁ h₂,add_zero]
    smul_mem' := fun c _ hv a hr h₁ h₂ ↦ by rw [map_smul,hv a hr h₁ h₂,smul_zero] }
  have hw : Invariant H W := by
    apply invariant hg hs W
    intro u hu g hp v hv hgv a hr hx hy
    by_contra hau
    have no (t : k) (ht : t ≠ 0) (tx : Avoid (a+t • g) x) (ty : Avoid (a+t • g) y) :
        False := by
      have hh := hv _ (hr.pencil hp hau t) tx ty
      rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hv _ hr hx hy,zero_add] at hh
      exact mul_ne_zero ht hgv hh
    by_cases gx : g x = 0
    · rcases hy.either g h₂ with e|e
      · exact no 1 one_ne_zero (hx.shift gx _) e
      exact no (-1) (neg_ne_zero.mpr one_ne_zero) (hx.shift gx _) e
    by_cases gy : g y = 0
    · rcases hx.either g h₂ with e|e
      · exact no 1 one_ne_zero e (hy.shift gy _)
      exact no (-1) (neg_ne_zero.mpr one_ne_zero) e (hy.shift gy _)
    exact hgv (hv _ ⟨u,hu,hp⟩ (.inr gx) (.inr gy))
  rcases hi W hw with e|e
  · by_contra! h
    have hmm : z ∈ W := fun a hr hx hy ↦ h a hr hx hy
    rw [e,Submodule.mem_bot] at hmm
    exact hz hmm
  · apply False.elim
    apply hn
    apply LinearMap.ext
    intro v
    have hmm : v ∈ W := by rw [e]; exact Submodule.mem_top
    exact hmm _ hf ha hb

theorem three (hg : Generated H) (hs : Spanned H) (hi : Simple H)
    (h₂ : (2:k) ≠ 0) (hc : 1 < Fintype.card ι) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ g, Realized H g ∧ g x ≠ 0 ∧ g y ≠ 0 ∧ g z ≠ 0 := by
  obtain ⟨a,ha,na⟩ := has_form hg hs hi hc
  obtain ⟨b,hb,_,_,bx⟩ := multi_avoid hg hs hi h₂ ha na (.inl rfl) (.inl rfl) hx
  have nb : b ≠ 0 := fun he ↦ bx (by rw [he];rfl)
  obtain ⟨c,hc,cx,_,cy⟩ := multi_avoid hg hs hi h₂ hb nb (.inr bx) (.inl rfl) hy
  have nc : c ≠ 0 := fun he ↦ cy (by rw [he];rfl)
  obtain ⟨d,hd,dx,dy,dz⟩ := multi_avoid hg hs hi h₂ hc nc cx (.inr cy) hz
  exact ⟨d,hd,dx.resolve_left hx,dy.resolve_left hy,dz⟩


end BUFM.Dwork.Pencils
end

end


-- TPCenters
section


/-! # Mutual detection of the centers of transvections -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


/-- Every shear moving x has a center detected by some shear at x. -/
def Mutual (H : Subgroup (GL ι k)) (x : ι → k) : Prop :=
  ∀ y : ι → k, y ≠ 0 → ∀ g, Pencil H y g → g x ≠ 0 → ∃ f, Pencil H x f ∧ f y ≠ 0

theorem mutual_some [Finite k] (hg : Generated H) (hs : Spanned H) (hi : Simple H)
    (hc : 1 < Fintype.card ι) : ∃ x, x ≠ 0 ∧ Mutual H x := by
  let U (x : ι → k) := {f | Pencil H x f}
  let S := {x : ι → k | x ≠ 0}
  obtain ⟨_,⟨w,hw,_⟩,_⟩ := has_form hg hs hi hc
  obtain ⟨x,hx,e⟩ := Set.Finite.exists_maximal_wrt U S (Set.toFinite S) ⟨w,hw⟩
  refine ⟨x,hx,fun y hy g hgy hgn ↦ ?_⟩
  by_contra! h
  have le : U x ≤ U y := fun f hf ↦ Pencil.transfer hf hgy hgn (h _ hf)
  have hg' : g ∈ U x := (e y hy le).symm ▸ (show g ∈ U y from hgy)
  exact hgn ((show Pencil H x g from hg').1)

theorem Mutual.act (hx : Mutual H x) (hA : A ∈ H) : Mutual H (action A x) := by
  intro y hy g hgy hgn
  have h' := hgy.conj (H.inv_mem hA)
  rw [inv_inv] at h'
  obtain ⟨f,hf,hn⟩ := hx _ (act_ne _ hy) _ h' hgn
  exact ⟨_,hf.conj hA,hn⟩

theorem Mutual.smul (hx : Mutual H x) (t : k) : Mutual H (t • x) := by
  intro y hy g hgy hgn
  have gn : g x ≠ 0 := fun e ↦ hgn (by rw [map_smul,e,smul_zero])
  obtain ⟨f,hf,hn⟩ := hx y hy g hgy gn
  exact ⟨f,hf.smul t,hn⟩

theorem Mutual.step (hx : Mutual H x) (hgy : Pencil H y g) (hgn : g x ≠ 0) (c : k) :
    Mutual H (x + c • y) := by
  obtain ⟨A,hA,e⟩ := hgy.2 (c / g x)
  simpa only [e,div_mul_cancel₀ _ hgn] using hx.act hA

theorem mutual_zero (H : Subgroup (GL ι k)) : Mutual H 0 :=
  fun _ _ _ _ hn ↦ (hn (map_zero _)).elim

theorem Mutual.add (hx : Mutual H x) (hy : Mutual H y) (hg : Generated H)
    (hs : Spanned H) (hi : Simple H) (h₂ : (2:k) ≠ 0) (hc : 1 < Fintype.card ι) :
    Mutual H (x + y) := by
  by_cases nx : x = 0
  · simpa [nx] using hy
  by_cases ny : y = 0
  · simpa [ny] using hx
  by_cases nxy : x+y = 0
  · rw [nxy]; exact mutual_zero H
  obtain ⟨a,⟨z,nz,hz⟩,ax,ay,axy⟩ := three hg hs hi h₂ hc nx ny nxy
  obtain ⟨b,hb,bz⟩ := hy z nz a hz ay
  by_cases bx : b x = 0
  · have m₁ : Mutual H (x+z) := by simpa using hx.step hz ax 1
    have bn : b (x+z) ≠ 0 := by rwa [map_add,bx,zero_add]
    have m₂ : Mutual H (x+y+z) := by simpa [add_right_comm x z y] using m₁.step hb bn 1
    have an : a (x+y+z) ≠ 0 := by rwa [map_add,hz.1,add_zero]
    simpa using m₂.step hz an (-1)
  simpa using hx.step hb bx 1

theorem all_mutual [Finite k] (hg : Generated H) (hs : Spanned H) (hi : Simple H)
    (h₂ : (2:k) ≠ 0) (hc : 1 < Fintype.card ι) (x : ι → k) : Mutual H x := by
  let W : Submodule k (ι → k) := {
    carrier := {x | Mutual H x}
    zero_mem' := mutual_zero H
    add_mem' := fun ha hb ↦ Mutual.add ha hb hg hs hi h₂ hc
    smul_mem' := fun c _ ha ↦ Mutual.smul ha c }
  have hw : Invariant H W := fun _ hA _ ha ↦ Mutual.act ha hA
  rcases hi W hw with e|e
  · obtain ⟨v,hv,hm⟩ := mutual_some hg hs hi hc
    have hme : v ∈ W := hm
    rw [e,Submodule.mem_bot] at hme
    exact (hv hme).elim
  show x ∈ W
  rw [e]; exact Submodule.mem_top


end BUFM.Dwork.Pencils
end

end


-- TPFull
section


/-! # Saturation in the dual space -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


def Full (H : Subgroup (GL ι k)) (f : Dual k (ι → k)) :=
  ∀ x, f x = 0 → Pencil H x f

theorem Full.pull (hf : Full H f) (hA : A ∈ H) : Full H (f.comp (action A)) := by
  intro x hx
  have hh := (hf _ hx).conj (H.inv_mem hA)
  rwa [cancel_inv,inv_inv] at hh

theorem Full.scale (hf : Full H f) (c : k) : Full H (c • f) := by
  intro x hx
  by_cases hc : c = 0
  · rw [hc,zero_smul]; exact zero_form _ _
  rw [LinearMap.smul_apply,smul_eq_mul] at hx
  exact (hf _ ((mul_eq_zero.mp hx).resolve_left hc)).scale c

theorem Full.add (hf : Full H f) (hg : Full H g) : Full H (f+g) := by
  by_cases h : ∃ y, g y = 0 ∧ f y ≠ 0
  · obtain ⟨y,gy,fy⟩ := h
    obtain ⟨A,hA,e⟩ := (hg y gy).2 (f y)⁻¹
    have hh : f.comp (action A) = f+g := by
      apply LinearMap.ext; intro v
      rw [LinearMap.comp_apply,e,map_add,map_smul,smul_eq_mul,LinearMap.add_apply,
        mul_right_comm,inv_mul_cancel₀ fy,one_mul]
    rw [← hh]
    exact hf.pull hA
  push_neg at h
  intro x hx
  rw [LinearMap.add_apply] at hx
  by_cases gx : g x = 0
  · exact (hf x (h x gx)).plus (hg x gx)
  have eh : f+g = 0 := by
    apply LinearMap.ext; intro v
    have he := h (v-(g v / g x) • x) (by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ gx,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,eq_neg_of_add_eq_zero_left hx,mul_neg,
      div_mul_cancel₀ _ gx,sub_neg_eq_add] at he
    exact he
  rw [eh]
  exact zero_form _ _

theorem saturation (hi : Simple H) (hf : Full H f) (hn : f ≠ 0) :
    ∀ g, Full H g := by
  let S : Submodule k (Dual k (ι → k)) := {
    carrier := {g | Full H g}
    zero_mem' := fun x _ ↦ zero_form H x
    add_mem' := fun a b ↦ Full.add a b
    smul_mem' := fun c _ a ↦ Full.scale a c }
  have hs : Invariant H S.dualCoannihilator := by
    intro A hA x hx
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    exact fun g hg ↦ hx _ (Full.pull hg hA)
  rcases hi _ hs with he|he
  · have et : S = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=S),he,
        Submodule.dualAnnihilator_bot]
    intro g
    show g ∈ S
    rw [et]
    exact Submodule.mem_top
  apply False.elim
  apply hn
  apply LinearMap.ext; intro x
  have hm : x ∈ S.dualCoannihilator := by rw [he]; exact Submodule.mem_top
  exact (Submodule.mem_dualCoannihilator x).mp hm f hf

/-- A second hyperplane at a center forces saturation. -/
theorem full_of_two (hm : ∀ z, Mutual H z) (nx : x ≠ 0)
    (hf : Pencil H x f) (hg : Pencil H x g) (fy : f y = 0) (gy : g y ≠ 0) :
    Full H f := by
  have aux (z) (fz : f z = 0) (gz : g z ≠ 0) : Pencil H z f := by
    obtain ⟨h,hh,hn⟩ := hm z x nx _ hg gz
    exact hf.transfer hh hn fz
  intro z fz
  by_cases gz : g z = 0
  · have h := aux (z+y) (by rw [map_add,fz,fy,add_zero]) (by rwa [map_add,gz,zero_add])
    simpa using h.add ((aux y fy gy).smul (-1))
  exact aux z fz gz


end BUFM.Dwork.Pencils
end

end


-- TPElementary
section



/-! # Elementary matrices inside the subgroup -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


variable {i j : ι} {M N : Matrix ι ι k}

def Inside (H : Subgroup (GL ι k)) (M : Matrix ι ι k) : Prop :=
  ∃ A ∈ H, A.val = M

theorem inside_one (H : Subgroup (GL ι k)) : Inside H 1 := ⟨1,H.one_mem,rfl⟩

theorem Inside.mul (hm : Inside H M) (hn : Inside H N) : Inside H (M*N) := by
  obtain ⟨A,hA,rfl⟩ := hm
  obtain ⟨B,hB,rfl⟩ := hn
  exact ⟨A*B,H.mul_mem hA hB,rfl⟩

theorem elem (hs : ∀ f, Full H f) (h : i ≠ j) (c : k) :
    Inside H (transvection i j c) := by
  let f : Dual k (ι → k) := LinearMap.proj j
  let x := (Pi.single i 1 : ι → k)
  have he : f x = 0 := by
    change x j = 0
    simp [x,h.symm]
  obtain ⟨A,hA,e⟩ := (hs f x he).2 c
  refine ⟨A,hA,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro r
  rw [← act,e,mulVec_single_one]
  ext s
  simp [f,x,Pi.single_apply,transvection,Matrix.one_apply,Matrix.stdBasisMatrix]
  split_ifs <;> simp_all

theorem elem_list (hs : ∀ f, Full H f) (L : List (TransvectionStruct ι k)) :
    Inside H (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => exact inside_one H
  | cons t l ih => exact (elem hs t.hij t.c).mul ih

def pairDiag (i j : ι) (a : k) (r : ι) : k :=
  if r = i then a else if r = j then a⁻¹ else 1

theorem pair (hs : ∀ f, Full H f) (h : i ≠ j) (a : k) (ha : a ≠ 0) :
    Inside H (diagonal (pairDiag i j a)) := by
  have he := (elem hs h.symm (-a⁻¹)).mul ((elem hs h (a-1)).mul
    ((elem hs h.symm 1).mul ((elem hs h (a⁻¹-1)).mul (inside_one H))))
  convert he using 1
  ext r s
  by_cases hr : r = i
  · subst r
    simp only [transvection_mul_apply_of_ne _ _ _ _ h,transvection_mul_apply_of_ne _ _ _ _ h.symm,
      transvection_mul_apply_same,diagonal_apply,pairDiag,one_apply]
    split_ifs <;> field_simp <;> ring
  by_cases ht : r = j
  · subst r
    simp only [transvection_mul_apply_of_ne _ _ _ _ h,transvection_mul_apply_of_ne _ _ _ _ h.symm,
      transvection_mul_apply_same,diagonal_apply,pairDiag,one_apply]
    split_ifs <;> field_simp <;> ring
  simp only [transvection_mul_apply_of_ne _ _ _ _ hr,transvection_mul_apply_of_ne _ _ _ _ ht,
    one_apply,diagonal_apply,pairDiag,hr,ht,if_false]


end BUFM.Dwork.Pencils
end

end


-- TPParity
section


/-! # An elementary parity argument without a polar space classification -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


variable {W : Submodule k (ι → k)}

def Detects (H : Subgroup (GL ι k)) (W : Submodule k (ι → k)) :=
  ∀ x ∈ W, x ≠ (0 : ι → k) → ∃ y ∈ W, ∃ f, Pencil H x f ∧ f y ≠ 0

theorem codim (hy : y ∈ W) (hf : f y ≠ 0) :
    finrank k ↥(W ⊓ LinearMap.ker f) + 1 = finrank k W := by
  have hn : f.comp W.subtype ≠ 0 :=
    fun he ↦ hf (DFunLike.congr_fun he (⟨y,hy⟩ : W))
  rw [← Submodule.map_comap_subtype,Submodule.finrank_map_subtype_eq,
    ← LinearMap.ker_comp]
  exact Dual.finrank_ker_add_one_of_ne_zero hn

theorem orthog (hm : ∀ v, Mutual H v) (hp : ∀ f, Full H f → f = 0)
    (nz : z ≠ 0) (nx : x ≠ 0) (hf : Pencil H x f) (nf : f ≠ 0) (fz : f z = 0)
    (hh : Pencil H z h) : h x = 0 := by
  by_contra hn
  obtain ⟨g,hg,gn⟩ := hm x _ nz _ hh hn
  exact nf (hp _ (full_of_two hm nx hf hg fz gn))

theorem cut (hm : ∀ v, Mutual H v) (hp : ∀ f, Full H f → f = 0) (hd : Detects H W)
    (wx : x ∈ W) (wy : y ∈ W) (hf : Pencil H x f) (hg : Pencil H y g)
    (fy : f y ≠ 0) (gx : g x ≠ 0) :
    Detects H (W ⊓ LinearMap.ker f ⊓ LinearMap.ker g) := by
  intro z hz nz
  obtain ⟨v,wv,h,hh,hv⟩ := hd z hz.1.1 nz
  have hx : h x = 0 := orthog hm hp nz (fun e ↦ gx (by rw [e,map_zero]))
    hf (fun e ↦ fy (by rw [e];rfl)) hz.1.2 hh
  have hy : h y = 0 := orthog hm hp nz (fun e ↦ fy (by rw [e,map_zero]))
    hg (fun e ↦ gx (by rw [e];rfl)) hz.2 hh
  refine ⟨v-(f v/f y) • y-(g v/g x) • x,⟨⟨W.sub_mem (W.sub_mem wv
    (W.smul_mem _ wy)) (W.smul_mem _ wx),?_⟩,?_⟩,h,hh,?_⟩
  · change f (v - (f v/f y) • y - (g v/g x) • x) = 0
    rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,
      div_mul_cancel₀ _ fy,hf.1,smul_zero,sub_self,sub_zero]
  · change g (v - (f v/f y) • y - (g v/g x) • x) = 0
    rw [map_sub,map_sub,map_smul,map_smul,hg.1,smul_zero,sub_zero,
      smul_eq_mul,div_mul_cancel₀ _ gx,sub_self]
  rwa [map_sub,map_sub,map_smul,map_smul,hx,hy,smul_zero,smul_zero,sub_zero,sub_zero]

theorem even (hm : ∀ v, Mutual H v) (hp : ∀ f, Full H f → f = 0)
    (W : Submodule k (ι → k)) (hd : Detects H W) : Even (finrank k W) := by
  suffices h : ∀ n : ℕ, ∀ S : Submodule k (ι → k), finrank k S = n → Detects H S →
      Even n from h _ W rfl hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S he hd
    by_cases ht : S = ⊥
    · rw [← he,ht,finrank_bot]; exact even_zero
    obtain ⟨x,wx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    obtain ⟨y,wy,f,hf,fy⟩ := hd x wx nx
    obtain ⟨g,hg,gx⟩ := hm y _ nx _ hf fy
    have e₁ := codim wy fy
    have e₂ := codim (W:=S ⊓ LinearMap.ker f) ⟨wx,hf.1⟩ gx
    obtain ⟨m,em⟩ := ih _ (show finrank k ↥(S ⊓ LinearMap.ker f ⊓ LinearMap.ker g) < n
      by omega) _ rfl (cut hm hp hd wx wy hf hg fy gx)
    exact ⟨m+1,by omega⟩

theorem saturation_odd [Finite k] (hg : Generated H) (hs : Spanned H) (hi : Simple H)
    (h₂ : (2:k) ≠ 0) (hc : 1 < Fintype.card ι) (ho : Odd (Fintype.card ι)) :
    ∀ g, Full H g := by
  by_contra h
  have hp : ∀ f, Full H f → f = 0 :=
    fun _ hf ↦ Classical.byContradiction fun hn ↦ h (saturation hi hf hn)
  have hm := all_mutual hg hs hi h₂ hc
  have hd : Detects H ⊤ := by
    intro x _ nx
    obtain ⟨a,⟨y,ny,ha⟩,ax,_⟩ := three hg hs hi h₂ hc nx nx nx
    obtain ⟨b,hb,by'⟩ := hm x _ ny _ ha ax
    exact ⟨y,Submodule.mem_top,b,hb,by'⟩
  have he := even hm hp _ hd
  rw [finrank_top,finrank_pi] at he
  exact (Nat.not_even_iff_odd.mpr ho) he


end BUFM.Dwork.Pencils
end

end


-- TPDiagonal
section



/-! # Generation of the determinant-one subgroup -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils
universe u v w
open scoped BigOperators Classical
open Function
open Matrix SingleBlock Module
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {A B : GL ι k}
    {x y z : ι → k} {f g h : Dual k (ι → k)} {p : ℕ}


theorem diagonal_inside (hs : ∀ f, Full H f) (hH : H ≤ special ι k)
    (j : ι) (s : Finset ι) (hj : j ∉ s) (D : ι → k) (hd : det (diagonal D) = 1)
    (ht : ∀ r, r ∉ s → r ≠ j → D r = 1) :
    Inside H (diagonal D) := by
  induction s using Finset.induction_on generalizing D with
  | empty =>
    have e : D j = 1 := by
      rw [det_diagonal,Finset.prod_eq_single j] at hd
      · exact hd
      · exact fun b _ hb ↦ ht b (by simp) hb
      · simp
    have h : D = fun _ ↦ 1 := by
      funext i
      by_cases h : i = j
      · exact h ▸ e
      exact ht _ (by simp) h
    rw [h,diagonal_one]
    exact inside_one H
  | @insert i s hi ih =>
    have hij : i ≠ j := fun e ↦ hj (e ▸ Finset.mem_insert_self _ _)
    have hj' : j ∉ s := fun he ↦ hj (Finset.mem_insert_of_mem he)
    have hne : D i ≠ 0 := by
      have hn := hd.trans_ne one_ne_zero
      rw [det_diagonal,Finset.prod_ne_zero_iff] at hn
      exact hn i (Finset.mem_univ i)
    let E := (fun r ↦ pairDiag i j (D i)⁻¹ r * D r)
    have hE : det (diagonal E) = 1 := by
      obtain ⟨A,hA,ea⟩ := pair hs hij _ (inv_ne_zero hne)
      have da := special_iff.mp (hH hA)
      rw [ea] at da
      dsimp [E]
      rw [← diagonal_mul_diagonal,Matrix.det_mul,da,hd,one_mul]

    have hE' : ∀ r, r ∉ s → r ≠ j → E r = 1 := by
      intro r hr hrj
      by_cases h : r = i
      · simp [h,E,pairDiag,hne]
      simp [E,pairDiag,h,hrj,ht r (by simp [hr,h]) hrj]
    have hprod := (pair hs hij _ hne).mul (ih hj' E hE hE')
    rw [diagonal_mul_diagonal] at hprod
    have he : (fun r ↦ pairDiag i j (D i) r * E r) = D := by
      funext r
      simp only [E,pairDiag,← mul_assoc]
      split_ifs <;> simp [hne]
    rwa [he] at hprod

theorem special_inside [Nonempty ι] (hs : ∀ f, Full H f) (hH : H ≤ special ι k) :
    H = special ι k := by
  refine le_antisymm hH ?_
  intro A hA
  have hd := special_iff.mp hA
  obtain ⟨L,R,D,e⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A.val
  rw [e,Matrix.det_mul,Matrix.det_mul,TransvectionStruct.det_toMatrix_prod,
    TransvectionStruct.det_toMatrix_prod,one_mul,mul_one] at hd
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hD := diagonal_inside hs hH j (Finset.univ.erase j) (by simp) D hd
    (fun r hr h ↦ (hr (by simp [h])).elim)
  obtain ⟨B,hB,hv⟩ := ((elem_list hs L).mul hD).mul (elem_list hs R)
  have h : B = A := Units.ext (hv.trans e.symm)
  exact h ▸ hB

theorem prime_case : PrimeKantor ι k p := by
  intro hp hp₂ hk hc ho H hH hi hcl
  haveI := Nat.finite_of_card_ne_zero (hk.trans_ne hp.ne_zero)
  letI := Fintype.ofFinite k
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP k p := charP_of_card_eq_prime p (by rwa [← Nat.card_eq_fintype_card])
  have h₂ : (2:k) ≠ 0 := by
    have hn := mt (CharP.cast_eq_zero_iff k p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp₂)
    simpa using hn
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact special_inside (saturation_odd (prime_generated hk) hcl hi h₂ (by omega) ho) hH

#print axioms prime_case


end BUFM.Dwork.Pencils
end

end


-- SGSplit
section






/-! # Base-field uniformizers and arbitrary residues at split primes -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]


open PositiveBG.PlaceRing
theorem residue_lift {v : Place F} {P : Ideal (𝓞 E)} (hP : P.IsPrime)
    (hu : P.under (𝓞 F) = v.val)
    (hp : ∀ x : 𝓞 E, x - x ^ Primes.norm v ∈ P) (x : 𝓞 E) :
    ∃ a : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) a - x ∈ P := by
  let f := algebraMap (𝓞 F) (𝓞 E)
  let g := Ideal.Quotient.mk P
  letI := res_max v
  letI := Ideal.Quotient.field v.val
  haveI : Finite (𝓞 F ⧸ v.val) := res_finite v
  let q : (𝓞 F ⧸ v.val) →+* (𝓞 E ⧸ P) :=
    Ideal.Quotient.lift v.val (g.comp f) fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (show f a ∈ P from (show a ∈ P.under (𝓞 F) from hu.symm ▸ ha))
  have eq : g x ^ Nat.card (𝓞 F ⧸ v.val) = g x := by
    rw [← map_pow]
    exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hp x)).symm
  obtain ⟨b,hb⟩ := power_descent q eq
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a,(Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hb⟩

theorem split [IsGalois F E] (c : InfiniteFrobenius F)
    (S : Set (Place E)) (hs : S.Finite) :
    ∃ w : Place E, w ∉ S ∧
      (∃ a : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) a ∈ w.val ∧
        algebraMap (𝓞 F) (𝓞 E) a ∉ w.val^2) ∧
      (∀ x : 𝓞 E, ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) b - x ∈ w.val) := by
  letI := NumberField.of_module_finite F E
  letI := top_group (K:=F)
  let q : GK F →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  have hq : IsLocallyConstant q := Marked.lc_of_open (by
    rw [show q.ker = E.fixingSubgroup from E.restrictNormalHom_ker]
    exact (isOpen_iff_finite E).mpr inferInstance)
  obtain ⟨_,T,_,_,ht,hd⟩ := extension_for_quotient hq
  have hf := ht.union (hs.image (Reduction.below F))
  obtain ⟨v,⟨P,hP,hu,hp⟩,hv⟩ := Set.not_subset.mp
    (show ¬ primesFor E 1 ⊆ _ from fun h ↦ c E 1 (hf.subset h))
  have ht' : v ∉ T := fun h ↦ hv (.inl h)
  have ho := (absolute_iff E v).mpr (hd v ht').unramified
  have hn := ram_not_square (ho P hP hu)
  have hne : P ≠ ⊥ := by
    intro e
    rw [e,Ideal.under_bot] at hu
    exact v.property.2 hu.symm
  let w : Place E := ⟨P,hP,hne⟩
  refine ⟨w,fun h ↦ hv (.inr ⟨w,h,Subtype.ext hu⟩),?_,?_⟩
  · by_contra! h
    apply hn
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have ham : a ∈ P.under (𝓞 F) := hu.symm ▸ ha
    exact h _ ham
  · rw [map_one] at hp
    exact residue_lift hP hu hp


end BUFM.SignedAux
end

end


-- SGEisenstein
section


/-! # An irreducible binomial over a prescribed finite extension -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]


open Polynomial

variable {n : ℕ}
theorem binomial [IsGalois F E] (c : InfiniteFrobenius F) (hn : n ≠ 0) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ Irreducible (X^n-C (algebraMap F E (a:F))) := by
  letI := NumberField.of_module_finite F E
  obtain ⟨w,_,⟨a,ha,ha'⟩,_⟩ := split (E:=E) c ∅ Set.finite_empty
  let b := algebraMap (𝓞 F) (𝓞 E) a
  have ne : a ≠ 0 := by
    intro h
    rw [h,map_zero] at ha'
    exact ha' (Ideal.zero_mem _)
  have hm := monic_X_pow_sub_C b hn
  have hp : Irreducible (X^n-C b) := by
    refine irreducible_of_eisenstein_criterion w.property.1 ?_ ?_ ?_ ?_ hm.isPrimitive
    · rw [hm.leadingCoeff]
      exact fun e ↦ w.property.1.ne_top (Ideal.eq_top_iff_one _ |>.mpr e)
    · intro i hi
      rw [degree_eq_natDegree hm.ne_zero,natDegree_X_pow_sub_C] at hi
      have il : i < n := by exact_mod_cast hi
      by_cases h : i = 0
      · simpa [h,coeff_X_pow,hn,hn.symm,b] using (show b ∈ w.val from ha)
      simp [coeff_X_pow,il.ne,il.ne',h,Ne.symm h, coeff_C]
    · rw [degree_eq_natDegree hm.ne_zero,natDegree_X_pow_sub_C]
      exact_mod_cast Nat.pos_of_ne_zero hn
    · simpa [coeff_X_pow,hn,hn.symm] using (show b ∉ w.val^2 from ha')
  have h := (hm.irreducible_iff_irreducible_map_fraction_map (K:=E)).mp hp
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] at h
  exact ⟨a,ne,h⟩


end BUFM.SignedAux
end

end


-- SGOrbit
section


/-! # Transitive integral orbits over the specified quotient -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
variable {ι : Type u} [Fintype ι]
    {H : Subgroup (GK F)}


open Polynomial
/-- A Galois-stable set of n integral points, transitive even over the chosen layer. -/
structure Orbit (ι : Type u) (H : Subgroup (GK F)) where
  root : ι → AlgebraicClosure F
  inj : Injective root
  integral : ∀ i, IsIntegral ℤ (root i)
  stable : ∀ (g : GK F) i, ∃ j, actOn g (root i) = root j
  move : ∀ i j, ∃ g ∈ H, actOn g (root i) = root j

theorem orbit [IsGalois F E] (c : InfiniteFrobenius F)
    (hh : E.fixingSubgroup ≤ H) (ι : Type u) [Fintype ι] [Nonempty ι] :
    Nonempty (Orbit ι H) := by
  let n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨a,_,he⟩ := binomial (E:=E) c hn.ne'
  let f : Polynomial E := X^n-C (algebraMap F E (a:F))
  have irr : Irreducible f := he
  have card : Fintype.card (f.rootSet (AlgebraicClosure F)) = n := by
    rw [card_rootSet_eq_natDegree irr.separable (IsAlgClosed.splits_codomain _)]
    exact natDegree_X_pow_sub_C
  let e : ι ≃ f.rootSet (AlgebraicClosure F) := Fintype.equivOfCardEq card.symm

  let t (i : ι) := (e i).val
  have ev (i : ι) : aeval (t i) f = 0 := (mem_rootSet.mp (e i).property).2
  have iff' (y : AlgebraicClosure F) : aeval y f = 0 ↔ y^n = algebraMap F _ (a:F) := by
    unfold f
    rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero,← IsScalarTower.algebraMap_apply F E]
  refine ⟨⟨t,fun _ _ h ↦ e.injective (Subtype.ext h),?_,?_,?_⟩⟩
  · intro i
    apply IsIntegral.of_pow hn
    rw [(iff' _).mp (ev i)]
    exact (show IsIntegral ℤ (a:F) from a.property).algebraMap
  · intro g i
    have hz : actOn g (t i) ∈ f.rootSet (AlgebraicClosure F) := by
      apply mem_rootSet.mpr
      refine ⟨irr.ne_zero,(iff' _).mpr ?_⟩
      rw [← map_pow,(iff' _).mp (ev i),(actOn g).commutes]
    obtain ⟨j,hj⟩ := e.surjective ⟨_,hz⟩
    exact ⟨j,(congrArg Subtype.val hj).symm⟩
  · intro i j
    have hy : IsAlgebraic E (t j) := ⟨f,irr.ne_zero,ev j⟩
    have eq := minpoly.eq_of_irreducible_of_monic irr (ev j) (monic_X_pow_sub_C _ hn.ne')
    obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root hy
      (show aeval (t i) (minpoly E (t j)) = 0 by rw [← eq]; exact ev i)
    obtain ⟨s,rfl⟩ := E.fixingSubgroupEquiv.surjective g
    exact ⟨s.val,hh s.property,hg⟩


end BUFM.SignedAux
end

end


-- SGLayer
section


/-! # Galois layers for the required subgroup and the orbit -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
variable {ι : Type u} [Fintype ι]
    {H : Subgroup (GK F)}


theorem layerFor (hH : IsOpen (H : Set (GK F))) (t : Set (AlgebraicClosure F)) (ht : t.Finite) :
    ∃ B : Layer F, FiniteDimensional F B ∧ IsGalois F B ∧ B.fixingSubgroup ≤ H ∧ t ⊆ B := by
  obtain ⟨A,hA,ha⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) _).mp
    (hH.mem_nhds H.one_mem)
  haveI := ht.to_subtype
  let L := IntermediateField.adjoin F t
  haveI : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  let M := A ⊔ L
  haveI : FiniteDimensional F M := by unfold M; infer_instance
  let B := normalClosure F M (AlgebraicClosure F)
  haveI : FiniteDimensional F B := by unfold B; infer_instance
  haveI : IsGalois F B := by unfold B; infer_instance
  have hm : M ≤ B := le_normalClosure M
  have h₁ : A ≤ B := le_sup_left.trans hm
  have h₂ : L ≤ B := le_sup_right.trans hm
  exact ⟨B,inferInstance,inferInstance,fun _ hg ↦ ha (fixingSubgroup.antimono h₁ hg),
    fun _ hx ↦ h₂ (subset_adjoin F t hx)⟩

theorem integral_orbit (c : InfiniteFrobenius F) (hH : IsOpen (H : Set (GK F)))
    (ι : Type u) [Fintype ι] [Nonempty ι] : Nonempty (Orbit ι H) := by
  obtain ⟨B,hb,hg,h,_⟩ := layerFor hH ∅ Set.finite_empty
  exact orbit c h ι


end BUFM.SignedAux
end

end


-- SGSeparate
section


/-! # A simultaneous nonsquare test using a second split prime -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
variable {ι : Type u} [Fintype ι]
    {H : Subgroup (GK F)}


theorem nonsquare {w : Place E} {a b : 𝓞 E} (ha : a ∈ w.val) (ha' : a ∉ w.val^2)
    (hb : b ∉ w.val) (x : E) : x^2 ≠ (a:E) * b := by
  letI := NumberField.of_module_finite F E
  intro eq
  have hx : IsIntegral ℤ x := IsIntegral.of_pow (n:=2) (by decide)
    (by rw [eq]; exact a.property.mul b.property)
  let z : 𝓞 E := ⟨x,hx⟩
  have hz : z^2 = a*b := by apply Subtype.ext; exact eq
  have hP : z ∈ w.val := w.property.1.mem_of_pow_mem 2 (by
    rw [hz]; exact Ideal.mul_mem_right _ _ ha)
  have h₂ : a*b ∈ w.val^2 := by
    rw [← hz,pow_two,pow_two]
    exact Ideal.mul_mem_mul hP hP
  have hw : (show Ideal (𝓞 E) from w.val).IsMaximal := res_max w
  obtain ⟨c,d,hd,he⟩ := hw.exists_inv (x := b) hb
  apply ha'
  have he' : a = c * (a*b) + a*d := by
    calc
      a = a * (c*b+d) := by rw [he,mul_one]
      _ = _ := by ring
  rw [he']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₂) (by
    rw [pow_two]; exact Ideal.mul_mem_mul ha hd)

theorem adjusted {w : Place E} (x : 𝓞 E)
    (ha : ∃ a : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) a ∈ w.val ∧
      algebraMap (𝓞 F) (𝓞 E) a ∉ w.val^2)
    (hb : ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) b - x ∈ w.val) :
    ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) b - x ∈ w.val ∧
      algebraMap (𝓞 F) (𝓞 E) b - x ∉ w.val^2 := by
  obtain ⟨b,hb⟩ := hb
  by_cases h : algebraMap (𝓞 F) (𝓞 E) b - x ∈ w.val^2
  · obtain ⟨a,ha,ha'⟩ := ha
    refine ⟨a+b,?_⟩
    rw [map_add,add_sub_assoc]
    exact ⟨w.val.add_mem ha hb,fun h' ↦ ha' (by
      simpa only [add_sub_cancel_right] using (w.val^2).sub_mem h' h)⟩
  exact ⟨b,hb,h⟩

theorem separate [IsGalois F E] (c : InfiniteFrobenius F)
    (r : ι → 𝓞 E) (hr : Injective r) (i : ι) :
    ∃ b : 𝓞 F, let t := fun j ↦ algebraMap (𝓞 F) (𝓞 E) b - r j
               (∀ j, t j ≠ 0) ∧ ∀ j, j ≠ i → ∀ y : E, y^2 ≠ (t i:E) * t j := by
  letI := NumberField.of_module_finite F E
  let S := ⋃ j : {j // j ≠ i}, {v : Place E | r i - r j.val ∈ v.val}
  have hs : S.Finite := Set.finite_iUnion fun j ↦
    PositiveBG.PlaceRing.finite_support (sub_ne_zero.mpr (hr.ne j.property.symm))
  obtain ⟨w,hw,ha,hb⟩ := split c S hs
  obtain ⟨b,hb,he⟩ := adjusted (r i) ha (hb _)
  let t := fun j ↦ algebraMap (𝓞 F) (𝓞 E) b - r j
  have hj (j : ι) (h : j ≠ i) : t j ∉ w.val := by
    intro hz
    apply hw
    apply Set.mem_iUnion.mpr
    refine ⟨⟨j,h⟩,?_⟩
    simpa only [t,sub_sub_sub_cancel_left] using w.val.sub_mem hz hb
  refine ⟨b,fun j ↦ ?_,fun j h ↦ nonsquare hb he (hj j h)⟩
  change t j ≠ 0
  by_cases h : j = i
  · subst j
    exact fun hh ↦ he (by change t i ∈ _; rw [hh]; exact (w.val^2).zero_mem)
  exact fun hh ↦ hj j h (by rw [hh]; exact w.val.zero_mem)


end BUFM.SignedAux
end

end


-- SGSigns
section


/-! # Separation of signs on an integral orbit -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
variable {ι : Type u} [Fintype ι]
    {H : Subgroup (GK F)}


structure Signs (H : Subgroup (GK F)) (i : ι) where
  y : ι → AlgebraicClosure F
  ne : ∀ j, y j ≠ 0
  inj : Injective (fun j ↦ y j ^ 2)
  stable : ∀ (g : GK F) j, ∃ l, actOn g (y j ^ 2) = y l ^ 2
  move : ∀ j l, ∃ g ∈ H, actOn g (y j ^ 2) = y l ^ 2
  flip : ∀ j, j ≠ i → ∃ g ∈ H, (∀ l, actOn g (y l ^ 2) = y l ^ 2) ∧
    actOn g (y i * y j) ≠ y i * y j

theorem changes {v : AlgebraicClosure F} (h : v ∉ E) :
    ∃ g ∈ E.fixingSubgroup, actOn g v ≠ v := by
  by_contra! h'
  apply h
  rw [← fixedField_fixingSubgroup E,mem_fixedField_iff]
  exact h'

theorem signs (c : InfiniteFrobenius F) (hH : IsOpen (H : Set (GK F))) (i : ι) :
    Nonempty (Signs H i) := by
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨o⟩ := integral_orbit c hH ι
  obtain ⟨B,hb,hg,hs,hB⟩ := layerFor hH _ (Set.finite_range o.root)
  let u (j : ι) : B := ⟨o.root j,hB (Set.mem_range_self j)⟩
  let t (j : ι) : 𝓞 B := ⟨u j,(isIntegral_algebraMap_iff
    (algebraMap B (AlgebraicClosure F)).injective).mp (o.integral j)⟩
  have hi : Injective t := fun j l h ↦
    o.inj (congrArg (fun a : 𝓞 B ↦ ((a:B) : AlgebraicClosure F)) h)
  obtain ⟨b,hn,he⟩ := separate c t hi i
  let f := algebraMap F (AlgebraicClosure F)
  let w := f (b:F)
  choose y hy using fun j ↦ IsAlgClosed.exists_pow_nat_eq (w-o.root j) (n:=2) (by decide)
  have val (j) : ((algebraMap (𝓞 F) (𝓞 B) b - t j : 𝓞 B) : B) =
      algebraMap F B (b:F) - u j := rfl

  have val' (j) : algebraMap B (AlgebraicClosure F)
      ((algebraMap (𝓞 F) (𝓞 B) b - t j : 𝓞 B) : B) = y j ^ 2 := by
    rw [val,map_sub,← IsScalarTower.algebraMap_apply,hy]; rfl
  refine ⟨⟨y,?_,?_,?_,?_,?_⟩⟩
  · intro j hz
    apply hn j
    apply RingOfIntegers.coe_injective
    apply (algebraMap B (AlgebraicClosure F)).injective
    rw [map_zero,map_zero]
    exact (val' j).trans (by rw [hz];simp)
  · intro j l hj
    simp only [hy,sub_right_inj] at hj
    exact o.inj hj
  · intro g j
    obtain ⟨l,h⟩ := o.stable g j
    refine ⟨l,?_⟩
    rw [hy,map_sub,h,hy]
    exact congrArg (· - o.root l) ((actOn g).commutes (b:F))
  · intro j l
    obtain ⟨g,hg,h⟩ := o.move j l
    refine ⟨g,hg,?_⟩
    rw [hy,map_sub,h,hy]
    exact congrArg (· - o.root l) ((actOn g).commutes (b:F))

  · intro j hj
    have hn' : y i * y j ∉ B := by
      intro h
      let a : B := ⟨y i * y j,h⟩
      apply he j hj a
      apply (algebraMap B (AlgebraicClosure F)).injective
      dsimp only
      rw [map_mul,val',val',map_pow,← mul_pow]
      rfl
    obtain ⟨g,hg,h⟩ := changes hn'
    refine ⟨g,hs hg,fun l ↦ ?_,h⟩
    rw [← val']
    exact (mem_fixingSubgroup_iff _ _).mp hg _ ((algebraMap (𝓞 F) (𝓞 B) b - t l : 𝓞 B) : B).property


end BUFM.SignedAux
end

end
