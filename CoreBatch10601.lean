import CoreBatch10560
import RedEMultiplier
import CoreBatch10593
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic


-- RedECriterion
section



/-! # A trace-interval criterion for full symplectic monodromy -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

variable [Fintype k] [NeZero (2:k)]

open Module
variable [FiniteDimensional k V] {p : ℕ} [Fact p.Prime] [CharP k p]
  {A B : V ≃ₗ[k] V}

open Spectral
variable {m n a : ℕ} [Fact m.Prime] {E : Type w} [Field E] [CharP E p]
    {z : E} {i : k →+* E} {C : V ≃ₗ[k] V}

theorem RationalAt.sign {r : ℕ} (h : RationalAt p B r)
    (hz : IsPrimitiveRoot z m) (hm : (m:k) ≠ 0)
    (ha : 2*a+n = m+1) (hn : 1 < n) (hd : n+2 < m)
    (ht : ∀ j : ℕ, i (LinearMap.trace k V (B^j).toLinearMap) =
      ∑ x : Fin n, (z^(a+x.val))^j) :
    ((p^r:ℕ):ZMod m) = 1 ∨ ((p^r:ℕ):ZMod m) = -1 := by
  have hm' : (m:E) ≠ 0 := by rw [← map_natCast i]; exact (map_ne_zero i).mpr hm
  apply multiplier hz hm' ha hn hd
  intro j
  let σ := _root_.iterateFrobenius E p r
  have hh : σ (i (LinearMap.trace k V (B^j).toLinearMap)) =
      i (LinearMap.trace k V (B^j).toLinearMap) := by
    change (i _)^(p^r) = _
    rw [← map_pow]
    exact congrArg i (h j)
  rw [ht j,map_sum] at hh
  exact hh.symm.trans (sum_congr rfl (fun x _ ↦ by rw [map_pow]; rfl))

theorem interval_image [Finite V] (hA : B = C * A)
    (hc : F.Iso C) (hl : OneLine C) (hb : F.Iso B) (hn : ∀ x, B x = x → x = 0)
    (hm : B^m = 1) (hp : ¬ p ∣ m) (hu : (A.toLinearMap-1)^n = 0)
    (hz : IsPrimitiveRoot z m) (ha : 2*a+n = m+1) (hn' : 1 < n) (hd : n+2 < m)
    (ht : ∀ j : ℕ, i (LinearMap.trace k V (B^j).toLinearMap) =
      ∑ x : Fin n, (z^(a+x.val))^j)
    (gen : ∀ r : ℕ, z^(p^r) + (z^(p^r))⁻¹ = z+z⁻¹ → ∀ x : k, x^(p^r) = x) :
    F.symplectic ≤ meridians B C := by
  have he : (m:k) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff k p]; exact hp
  have hcop : p.Coprime m := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp
  refine finite_image hA hc hl hb hn hm hcop hu (fun r h ↦ gen r
    (real_fixed hz (h.sign hz he ha hn' hd ht))) ?_
  intro h₁ h₂
  have hh := h₂.sign hz he ha hn' hd ht
  rw [h₁] at hh
  have := nine (m:=m) (by omega) hh
  omega

#print axioms interval_image

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedESlice
section


/-! # The alternating form on the image of a self-adjoint projector -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Slice
open Matrix Module
variable {k : Type u} [Field k] {W : Type v} [Fintype W] [DecidableEq W]
  {Q P D A B C : Matrix W W k}
abbrev Space (P : Matrix W W k) := LinearMap.range P.toLin'

structure Valid (Q P : Matrix W W k) : Prop where
  unit : IsUnit Q
  skew : Qᵀ = -Q
  idem : P * P = P
  adjoint : Pᵀ * Q = Q * P

theorem fix (hp : P * P = P) (x : Space P) : P *ᵥ x.val = x.val := by
  obtain ⟨y,hy⟩ := x.property
  rw [← hy,Matrix.toLin'_apply,mulVec_mulVec,hp]

def bilinear (Q P : Matrix W W k) : LinearMap.BilinForm k (Space P) where
  toFun x :=
    { toFun := fun y ↦ x.val ⬝ᵥ Q *ᵥ y.val
      map_add' := fun y z ↦ by simp only [Submodule.coe_add,mulVec_add,dotProduct_add]
      map_smul' := fun a y ↦ by
        simp only [Submodule.coe_smul,mulVec_smul,dotProduct_smul,RingHom.id_apply] }
  map_add' x y := by ext z; exact add_dotProduct _ _ _
  map_smul' a x := by ext z; exact smul_dotProduct _ _ _

theorem Valid.anti (h : Valid Q P) (x y : W → k) :
    x ⬝ᵥ Q *ᵥ y = -(y ⬝ᵥ Q *ᵥ x) := by
  calc
    _ = y ⬝ᵥ Qᵀ *ᵥ x := by rw [Matrix.dotProduct_mulVec y, vecMul_transpose, dotProduct_comm]
    _ = _ := by rw [h.skew,neg_mulVec,dotProduct_neg]

def Valid.form [NeZero (2:k)] (h : Valid Q P) : Form k (Space P) where
  B := bilinear Q P
  alt := by
    intro x
    have e := h.anti x.val x.val
    apply (mul_eq_zero.mp (show (2:k) * (x.val ⬝ᵥ Q *ᵥ x.val) = 0 from by
      rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e)).resolve_left (NeZero.ne _)
  nd := by
    intro x hx
    have hy (y : W → k) : y ⬝ᵥ Q *ᵥ x.val = 0 := by
      have e : x.val ⬝ᵥ Q *ᵥ (P *ᵥ y) = 0 := hx ⟨_,y,rfl⟩
      rw [h.anti, neg_eq_zero] at e
      rw [← fix h.idem x, mulVec_mulVec,← h.adjoint,← mulVec_mulVec,
        Matrix.dotProduct_mulVec,vecMul_transpose,e]
    apply Subtype.ext
    apply mulVec_injective_of_isUnit h.unit
    rw [Submodule.coe_zero, mulVec_zero]
    funext i
    simpa using hy (Pi.single i 1)

end Slice

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEAction
section


/-! # Restricting matrix identities to the image of a projector -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Slice
open Matrix Module
variable {k : Type u} [Field k] {W : Type v} [Fintype W] [DecidableEq W]
  {Q P D A B C : Matrix W W k}
  {g h : Space P ≃ₗ[k] Space P}

def Action (P D : Matrix W W k) (g : Space P ≃ₗ[k] Space P) : Prop :=
  ∀ x : Space P, (g x).val = D *ᵥ x.val

theorem Action.one (P : Matrix W W k) : Action P 1 1 := by
  intro x
  exact (one_mulVec _).symm

theorem Action.mul (hg : Action P D g) (hh : Action P A h) : Action P (D*A) (g*h) := by
  intro x
  rw [LinearEquiv.mul_apply,hg,hh,mulVec_mulVec]

theorem Action.inv (hg : Action P D g) (hh : A * D = 1) : Action P A g⁻¹ := by
  intro x
  have e : (g (g⁻¹ x)).val = x.val := congrArg Subtype.val (g.apply_symm_apply x)
  rw [hg] at e
  conv_rhs => rw [← e, mulVec_mulVec, hh, one_mulVec]

theorem Action.pow (hg : Action P D g) (j : ℕ) : Action P (D^j) (g^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact one _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hg

theorem Action.isometry [NeZero (2:k)] (hg : Action P D g)
    (hQ : Valid Q P) (hD : Dᵀ * Q * D = Q) : hQ.form.Iso g := by
  intro x y
  change (g x).val ⬝ᵥ Q *ᵥ (g y).val = x.val ⬝ᵥ Q *ᵥ y.val
  rw [hg,hg]
  conv_rhs =>
    rw [← hD,Matrix.mul_assoc,← mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose,
      ← mulVec_mulVec]

theorem exists_action (hQ : Valid Q P) (hP : Commute P D)
    (hD : Dᵀ * Q * D = Q) : ∃ g, Action P D g := by
  let f : Space P →ₗ[k] Space P :=
    (D.toLin'.domRestrict (Space P)).codRestrict (Space P) (fun x ↦ by
      refine ⟨D *ᵥ x.val,?_⟩
      rw [Matrix.toLin'_apply,mulVec_mulVec,hP.eq,← mulVec_mulVec,fix hQ.idem]
      rfl)
  have hi : Function.Injective f := by
    intro x y h
    have hh : D *ᵥ x.val = D *ᵥ y.val := congrArg Subtype.val h
    have he := congrArg ((Dᵀ*Q).mulVec) hh
    rw [mulVec_mulVec, mulVec_mulVec, hD] at he
    exact Subtype.ext (mulVec_injective_of_isUnit hQ.unit he)
  exact ⟨LinearEquiv.ofInjectiveEndo f hi, fun x ↦ rfl⟩

theorem Action.order {m : ℕ} (hg : Action P D g) (hD : D^m = 1) : g^m = 1 := by
  ext x
  have hh := hg.pow m x
  rw [hD,one_mulVec] at hh
  exact congrFun hh _

theorem Action.nil {n : ℕ} (hg : Action P D g) (h : P*P = P) (hD : (D-1)^n * P = 0) :
    (g.toLinearMap - 1)^n = 0 := by
  have he (i : ℕ) (x : Space P) :
      (((g.toLinearMap - 1)^i) x).val = (D-1)^i *ᵥ x.val := by
    induction i with
    | zero => rw [pow_zero,pow_zero,one_mulVec]; rfl
    | succ i ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,LinearMap.sub_apply,Submodule.coe_sub,
        LinearEquiv.coe_coe, hg,Module.End.one_apply, ih,← mulVec_mulVec,sub_mulVec,one_mulVec]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [he,← fix h x,mulVec_mulVec,hD,zero_mulVec]
  rfl

end Slice

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEMinors
section


/-! # The two-by-two minor test for a one-dimensional variation -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Slice
open Matrix Module
variable {k : Type u} [Field k] {W : Type v} [Fintype W] [DecidableEq W]
  {Q P D A B C : Matrix W W k}
  {g h : Space P ≃ₗ[k] Space P}

def Minors {R : Type z} [CommRing R] (D : Matrix W W R) : Prop :=
  ∀ i j a b, D i a * D j b = D j a * D i b

omit [DecidableEq W] in
theorem Minors.cross (h : Minors D) (x y : W → k) (i j : W) :
    (D *ᵥ x) i * (D *ᵥ y) j = (D *ᵥ x) j * (D *ᵥ y) i := by
  simp only [mulVec, dotProduct, sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_mul_mul_comm, h i j a b,mul_mul_mul_comm]

theorem Action.oneLine (hg : Action P D g) (hp : P*P=P) (h : Minors ((D-1)*P)) :
    Form.OneLine g := by
  let N := (D-1)*P
  have hn (x : Space P) : (g x - x).val = N *ᵥ x.val := by
    rw [Submodule.coe_sub,hg]
    dsimp [N]
    rw [← mulVec_mulVec,fix hp,sub_mulVec,one_mulVec]
  intro x y hx
  obtain ⟨i,hi⟩ : ∃ i, (N *ᵥ x.val) i ≠ 0 := by
    by_contra! he
    exact sub_ne_zero.mpr hx (Subtype.ext ((hn x).trans (funext he)))
  refine ⟨(N *ᵥ y.val) i / (N *ᵥ x.val) i, Subtype.ext ?_⟩
  rw [Submodule.coe_smul,hn,hn]
  funext j
  rw [Pi.smul_apply, smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm,mul_comm _ ((N *ᵥ x.val) j)]
  exact h.cross _ _ _ _

end Slice

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEPowerTrace
section


/-! # The trace and geometric sum on a projected space -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Slice
open Matrix Module
variable {k : Type u} [Field k] {W : Type v} [Fintype W] [DecidableEq W]
  {Q P D A B C : Matrix W W k}
  {g h : Space P ≃ₗ[k] Space P}

theorem Action.trace (hg : Action P D g) (hp : P * P = P) :
    LinearMap.trace k (Space P) g.toLinearMap = (D * P).trace := by
  let f := (Space P).subtype.comp g.toLinearMap
  let z := P.toLin'.rangeRestrict
  have he : z.comp f = g.toLinearMap :=
    LinearMap.ext (fun x ↦ Subtype.ext (fix hp (g x)))
  have hf : f.comp z = (D*P).toLin' := by
    apply LinearMap.ext
    intro x
    change (g (z x)).val = (D*P) *ᵥ x
    rw [hg]
    exact mulVec_mulVec _ _ _
  rw [← he,LinearMap.trace_comp_comm',hf,LinearMap.trace_eq_matrix_trace k
    (Pi.basisFun k W),LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_toLin']

theorem Action.no_fixed {m : ℕ} (hg : Action P D g) (hm : (m:k) ≠ 0)
    (hD : ∑ j ∈ range m, D^j = 0) (x : Space P) (hx : g x = x) : x = 0 := by
  have hp (j : ℕ) : (D^j).toLin' x.val = x.val := by
    have hh : (g^j) x = x := by
      induction j with
      | zero => rw [pow_zero]; rfl
      | succ n ih => rw [pow_succ,LinearEquiv.mul_apply,hx,ih]
    exact (hg.pow j x).symm.trans (congrArg Subtype.val hh)
  have he := congrArg (fun M : Matrix W W k ↦ M.toLin' x.val) hD
  dsimp only at he
  rw [map_sum,LinearMap.sum_apply,map_zero,LinearMap.zero_apply] at he
  simp only [hp,sum_const,card_range,← Nat.cast_smul_eq_nsmul k] at he
  exact Subtype.ext ((smul_eq_zero.mp he).resolve_left hm)

end Slice

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEData
section



/-! # Matrix equations stable under any specialization of the coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Slice
open Matrix Module
variable {R : Type u} [CommRing R] {W : Type v} [Fintype W] [DecidableEq W]
  {Q P D B C : Matrix W W R} {m n : ℕ}

structure Data (Q P B C D : Matrix W W R) (m n : ℕ) : Prop where
  skew : Qᵀ = -Q
  idem : P * P = P
  adjoint : Pᵀ * Q = Q * P
  deck : Commute P B
  loop : Commute P C
  deck_form : Bᵀ * Q * B = Q
  loop_form : Cᵀ * Q * C = Q
  left_inv : D * C = 1
  one_line : Minors ((C-1)*P)
  unipotent : (D*B - 1)^n * P = 0
  order : B^m = 1
  sum : ∑ j ∈ range m, B^j = 0

variable {S : Type w} [CommRing S] (f : R →+* S)

theorem swap (A : Matrix W W R) :
    f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := rfl

theorem Data.map (h : Data Q P B C D m n) :
    Data (f.mapMatrix Q) (f.mapMatrix P) (f.mapMatrix B)
      (f.mapMatrix C) (f.mapMatrix D) m n where
  skew := by rw [← swap, h.skew, map_neg]
  idem := by rw [← map_mul, h.idem]
  adjoint := by rw [← swap,← map_mul,← map_mul,h.adjoint]
  deck := h.deck.map f.mapMatrix
  loop := h.loop.map f.mapMatrix
  deck_form := by rw [← swap,← map_mul,← map_mul,h.deck_form]
  loop_form := by rw [← swap,← map_mul,← map_mul,h.loop_form]
  left_inv := by rw [← map_mul,h.left_inv,map_one]
  one_line := by
    rw [← map_one f.mapMatrix,← map_sub,← map_mul]
    intro i j a b
    have e := congrArg f (h.one_line i j a b)
    rw [map_mul,map_mul] at e
    exact e
  unipotent := by
    rw [← map_one f.mapMatrix, ← map_mul, ← map_sub, ← map_pow, ← map_mul, h.unipotent, map_zero]
  order := by rw [← map_pow,h.order,map_one]
  sum := by
    simpa only [map_sum,map_pow,map_zero] using congrArg f.mapMatrix h.sum

theorem Data.reflect (hi : Function.Injective f)
    (h : Data (f.mapMatrix Q) (f.mapMatrix P) (f.mapMatrix B)
      (f.mapMatrix C) (f.mapMatrix D) m n) : Data Q P B C D m n := by
  have hf : Function.Injective (f.mapMatrix : Matrix W W R →+* Matrix W W S) :=
    fun _ _ e ↦ Matrix.ext (fun i j ↦ hi (congrArg (fun A : Matrix W W S ↦ A i j) e))
  refine ⟨hf ?_,hf ?_,hf ?_,hf ?_,hf ?_,hf ?_,hf ?_,hf ?_,?_,hf ?_,hf ?_,hf ?_⟩
  · rw [swap,map_neg,h.skew]
  · rw [map_mul,h.idem]
  · rw [map_mul,map_mul,swap,h.adjoint]
  · rw [map_mul,map_mul,h.deck.eq]
  · rw [map_mul,map_mul,h.loop.eq]
  · rw [map_mul,map_mul,swap,h.deck_form]
  · rw [map_mul,map_mul,swap,h.loop_form]
  · rw [map_mul,map_one,h.left_inv]
  · intro i j a b
    apply hi
    rw [map_mul,map_mul]
    have hh := h.one_line
    rw [← map_one f.mapMatrix,← map_sub,← map_mul] at hh
    exact hh i j a b
  · rw [map_mul,map_pow,map_sub,map_mul,map_one,map_zero,h.unipotent]
  · rw [map_pow,h.order,map_one]
  · simp only [map_sum,map_pow,map_zero,h.sum]

end Slice

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEGeneration
section


/-! # Projected matrix generation from equations, power traces and the residue field -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Slice
open Matrix Module
variable {k : Type u} [Field k] {W : Type v} [Fintype W] [DecidableEq W]
  {Q P D A B C : Matrix W W k}
  {g h : Space P ≃ₗ[k] Space P}

variable [Fintype k] [NeZero (2:k)] {p : ℕ} [Fact p.Prime] [CharP k p]
  {m n a : ℕ} [Fact m.Prime] {E : Type w} [Field E] [CharP E p]
  {z : E} {i : k →+* E}

theorem Data.generate (d : Data Q P B C D m n) (q : IsUnit Q)
    (hp : ¬ p ∣ m) (hz : IsPrimitiveRoot z m)
    (ha : 2*a+n = m+1) (hn : 1 < n) (hd : n+2 < m)
    (ht : ∀ j : ℕ, i (B^j * P).trace = ∑ x : Fin n, (z^(a+x.val))^j)
    (gen : ∀ r : ℕ, z^(p^r) + (z^(p^r))⁻¹ = z+z⁻¹ → ∀ x : k, x^(p^r) = x)
    (f : Space P ≃ₗ[k] Space P)
    (hf : ∀ x y, (f x).val ⬝ᵥ Q *ᵥ (f y).val = x.val ⬝ᵥ Q *ᵥ y.val) :
    ∃ b c, Action P B b ∧ Action P C c ∧ f ∈ meridians b c := by
  have v : Valid Q P := ⟨q,d.skew,d.idem,d.adjoint⟩
  obtain ⟨b,hb⟩ := exists_action v d.deck d.deck_form
  obtain ⟨c,hc⟩ := exists_action v d.loop d.loop_form
  have he : (m:k) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff k p]; exact hp
  refine ⟨b,c,hb,hc,Form.interval_image
    (show b = c*(c⁻¹*b) by rw [mul_inv_cancel_left])
    (hc.isometry v d.loop_form) (hc.oneLine d.idem d.one_line)
    (hb.isometry v d.deck_form) (hb.no_fixed he d.sum) (hb.order d.order)
    hp (((hc.inv d.left_inv).mul hb).nil d.idem d.unipotent)
    hz ha hn hd (i:=i) (fun j ↦ ?_) gen ?_⟩
  · rw [(hb.pow j).trace d.idem,ht]
  · exact hf

#print axioms Data.generate
end Slice

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedSTerm
section


/-! # Coordinates and cyclic homogeneous components in a root extension -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}

def term (d : ℕ) [NeZero d] (x : R) (i : ZMod d) (a : R) : Root d x :=
  a • basis d x i

def coord (d : ℕ) [NeZero d] (x : R) (i : ZMod d) : Root d x →ₗ[R] R :=
  (basis d x).coord i

def cut (d : ℕ) [NeZero d] (x : R) (i : ZMod d) : Root d x →ₗ[R] Root d x :=
  (coord d x i).smulRight (basis d x i)

theorem term_mul (d : ℕ) [NeZero d] (x : R) (i : ZMod d) (a : R) :
    term d x i a = algebraMap R (Root d x) a * rad d x ^ i.val := by
  rw [term,basis_apply,Algebra.smul_def]

@[simp] theorem term_at_zero (d : ℕ) [NeZero d] (x a : R) :
    term d x 0 a = algebraMap R (Root d x) a := by
  rw [term_mul,ZMod.val_zero,pow_zero,mul_one]

@[simp] theorem term_zero (d : ℕ) [NeZero d] (x : R) (i : ZMod d) :
    term d x i 0 = 0 := zero_smul _ _

theorem coord_term (i j : ZMod d) (a : R) :
    coord d x i (term d x j a) = if j=i then a else 0 := by
  change (basis d x).repr (a • basis d x j) i = _
  rw [map_smul,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply]
  split <;> simp

@[simp] theorem coord_self (i : ZMod d) (a : R) :
    coord d x i (term d x i a) = a := (coord_term _ _ _).trans (if_pos rfl)

theorem cut_apply (i : ZMod d) (a : Root d x) :
    cut d x i a = term d x i (coord d x i a) := rfl

theorem cut_term (i j : ZMod d) (a : R) :
    cut d x i (term d x j a) = if j=i then term d x j a else 0 := by
  rw [cut_apply,coord_term]
  split
  · next hi => rw [hi]
  · rw [term_zero]

@[simp] theorem cut_self (i : ZMod d) (a : R) :
    cut d x i (term d x i a) = term d x i a :=
  (cut_term _ _ _).trans (if_pos rfl)

theorem sum_cut (a : Root d x) : ∑ i, cut d x i a = a := (basis d x).sum_repr a

theorem root_inj (d : ℕ) [NeZero d] (x : R) :
    Function.Injective (algebraMap R (Root d x)) := by
  intro a b h
  rw [← term_at_zero,← term_at_zero] at h
  have e := congrArg (coord d x 0) h
  rwa [coord_self,coord_self] at e

theorem root_nontrivial (d : ℕ) [NeZero d] (x : R) : Nontrivial (Root d x) :=
  (root_inj d x).nontrivial

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSPure
section


/-! # Homogeneous elements of a root extension -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}

def Pure (i : ZMod d) (z : Root d x) : Prop := ∃ a : R, z = term d x i a

variable {i j : ZMod d} {a b : Root d x}

theorem pure_cut (i : ZMod d) (a : Root d x) : Pure i (cut d x i a) :=
  ⟨_,cut_apply i a⟩

theorem pure_const (d : ℕ) [NeZero d] (x v : R) :
    Pure (0:ZMod d) (algebraMap R (Root d x) v) := ⟨_,(term_at_zero d x v).symm⟩

theorem pure_term (i : ZMod d) (a : R) : Pure i (term d x i a) := ⟨_,rfl⟩

theorem Pure.same (ha : Pure i a) : cut d x i a = a := by
  obtain ⟨v,rfl⟩ := ha
  exact cut_self i v

theorem Pure.other (ha : Pure i a) (h : i ≠ j) : cut d x j a = 0 := by
  obtain ⟨v,rfl⟩ := ha
  exact (cut_term j i v).trans (if_neg h)

theorem pure_of_cut (ha : cut d x i a = a) : Pure i a := ⟨_,ha.symm⟩

theorem Pure.add (ha : Pure i a) (hb : Pure i b) : Pure i (a+b) :=
  pure_of_cut (by rw [map_add,ha.same,hb.same])

theorem pure_sum {ι : Type w} (s : Finset ι) {f : ι → Root d x}
    (h : ∀ k ∈ s, Pure i (f k)) : Pure i (∑ k ∈ s, f k) :=
  pure_of_cut (by rw [map_sum]; exact sum_congr rfl fun k hk ↦ (h k hk).same)

theorem pure_zero (i : ZMod d) : Pure i (0 : Root d x) := pure_of_cut (map_zero _)

theorem pure_one : Pure (0:ZMod d) (1 : Root d x) :=
  (map_one (algebraMap R (Root d x))) ▸ pure_const d x 1

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSMul
section


/-! # Multiplication and reduction of monomials -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}

theorem rad_remainder (d : ℕ) [NeZero d] (x : R) (n : ℕ) :
    rad d x ^ n = term d x (n:ZMod d) (x^(n/d)) := by
  rw [term_mul,map_pow,← rad_pow,← pow_mul,← pow_add,ZMod.val_natCast,Nat.div_add_mod]

theorem term_product (i j : ZMod d) (a b : R) :
    term d x i a * term d x j b = term d x (i+j) (a*b*x^((i.val+j.val)/d)) := by
  rw [term_mul,term_mul,mul_mul_mul_comm,← map_mul,← pow_add,rad_remainder,term_mul,
    Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,← mul_assoc,← map_mul,
    term_mul]

theorem Pure.mul {i j : ZMod d} {a b : Root d x} (ha : Pure i a) (hb : Pure j b) :
    Pure (i+j) (a*b) := by
  obtain ⟨v,rfl⟩ := ha
  obtain ⟨w,rfl⟩ := hb
  exact ⟨_,term_product i j v w⟩

theorem Pure.pow {i : ZMod d} {a : Root d x} (ha : Pure i a) (n : ℕ) :
    Pure (n • i) (a^n) := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; exact pure_one
  | succ n ih => rw [succ_nsmul,pow_succ]; exact ih.mul ha

theorem pure_rad (d : ℕ) [NeZero d] (x : R) : Pure (1:ZMod d) (rad d x) := by
  simpa using (show Pure ((1:ℕ):ZMod d) (rad d x ^ 1) from ⟨_,rad_remainder d x 1⟩)

theorem term_pow (i : ZMod d) (a : R) :
    term d x i a ^ d = algebraMap R (Root d x) (a^d * x^i.val) := by
  rw [term_mul,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,rad_pow,map_mul,map_pow,map_pow]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSExt
section


/-! # The canonical map on adjoining roots over a base algebra -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

abbrev Ext (d : ℕ) (x : R) (V : Type u) [CommRing V] [Algebra R V] :=
  Root d (algebraMap R V x)

def extend (d : ℕ) (x : R) (V : Type u) [CommRing V] [Algebra R V] :
    Root d x →ₐ[R] Ext d x V :=
  AdjoinRoot.liftHom (equation d x) (rad d (algebraMap R V x)) (by
    change aeval (rad d (algebraMap R V x)) (X^d - C x) = 0
    rw [map_sub,map_pow,aeval_X,aeval_C,rad_pow,
      IsScalarTower.algebraMap_apply R V (Ext d x V),sub_self])

omit [Nontrivial R] [Nontrivial V] in
theorem extend_rad (d : ℕ) (x : R) :
    extend d x V (rad d x) = rad d (algebraMap R V x) := AdjoinRoot.liftHom_root _ _

scoped instance extAlgebra (d : ℕ) (x : R) (V : Type u) [CommRing V] [Algebra R V] :
    Algebra (Root d x) (Ext d x V) := (extend d x V).toRingHom.toAlgebra

scoped instance extTower (d : ℕ) (x : R) (V : Type u) [CommRing V] [Algebra R V] :
    IsScalarTower R (Root d x) (Ext d x V) :=
  IsScalarTower.of_algebraMap_eq' (extend d x V).comp_algebraMap.symm

omit [Nontrivial R] [Nontrivial V] [NeZero d] in
theorem ext_map (a : Root d x) :
    algebraMap (Root d x) (Ext d x V) a = extend d x V a := rfl

theorem extend_term (i : ZMod d) (v : R) :
    extend d x V (term d x i v) = term d (algebraMap R V x) i (algebraMap R V v) := by
  rw [term_mul,term_mul,map_mul,map_pow,extend_rad,AlgHom.commutes,
    IsScalarTower.algebraMap_apply R V (Ext d x V)]

theorem Pure.extend {i : ZMod d} {z : Root d x} (h : Pure i z) :
    Pure i (Surface.extend d x V z) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,extend_term _ _⟩

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSGood
section



/-! # Integral homogeneous components define a multiplicative lattice -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {R V : Type u} [CommRing R] [CommRing V] [Nontrivial V] [Algebra R V]
  {d : ℕ} [NeZero d] {X : V} {a b : Root d X} {i j : ZMod d}

def Good (R : Type u) [CommRing R] [Algebra R V] (a : Root d X) : Prop :=
  ∀ i, IsIntegral R (cut d X i a)

theorem Good.of_pure (ha : Pure i a) (h : IsIntegral R a) : Good R a := by
  intro j
  by_cases e : i = j
  · rw [← e,ha.same]
    exact h
  · rw [ha.other e]
    exact isIntegral_zero

theorem Good.integral (ha : Good R a) : IsIntegral R a := by
  rw [← sum_cut a]
  exact IsIntegral.sum _ fun i _ ↦ ha i

theorem Good.cut (ha : Good R a) (i : ZMod d) : Good R (Surface.cut d X i a) :=
  of_pure (pure_cut i a) (ha i)

theorem Good.add (ha : Good R a) (hb : Good R b) : Good R (a+b) := by
  intro i
  rw [map_add]
  exact (ha i).add (hb i)

theorem Good.sum {ι : Type w} (s : Finset ι) {f : ι → Root d X}
    (h : ∀ k ∈ s, Good R (f k)) : Good R (∑ k ∈ s, f k) := by
  intro i
  rw [map_sum]
  exact IsIntegral.sum _ fun k hk ↦ h k hk i

theorem Good.mul (ha : Good R a) (hb : Good R b) : Good R (a*b) := by
  rw [← sum_cut a,← sum_cut b,Finset.sum_mul]
  apply Good.sum
  intro i _
  rw [Finset.mul_sum]
  apply Good.sum
  intro j _
  exact Good.of_pure ((pure_cut i a).mul (pure_cut j b)) ((ha i).mul (hb j))

theorem good_const {v : V} (hv : IsIntegral R v) :
    Good R (algebraMap V (Root d X) v) :=
  Good.of_pure (pure_const d X v) hv.algebraMap

theorem good_zero : Good R (0 : Root d X) :=
  Good.of_pure (pure_zero 0) isIntegral_zero

theorem good_one : Good R (1 : Root d X) :=
  Good.of_pure pure_one isIntegral_one

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSLattice
section




/-! # The graded integral model as a subalgebra over the root ring -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

theorem good_extend (a : Root d x) : Good R (extend d x V a) := by
  rw [← sum_cut a,map_sum]
  apply Good.sum
  intro i _
  haveI : Module.Finite R (Root d x) := root_finite _ _
  exact Good.of_pure (pure_cut i a).extend
    ((Algebra.IsIntegral.isIntegral (cut d x i a)).map (extend d x V))

def lattice (d : ℕ) [NeZero d] (x : R) (V : Type u) [CommRing V] [Nontrivial V]
    [Algebra R V] : Subalgebra (Root d x) (Ext d x V) where
  carrier := {a | Good R a}
  zero_mem' := good_zero
  one_mem' := good_one
  add_mem' := fun ha hb ↦ Good.add ha hb
  mul_mem' := fun ha hb ↦ Good.mul ha hb
  algebraMap_mem' := fun a ↦ good_extend a

abbrev Lat (d : ℕ) [NeZero d] (x : R) (V : Type u) [CommRing V] [Nontrivial V]
    [Algebra R V] := ↥(lattice d x V)

theorem lat_good (z : Lat d x V) : Good R z.val := z.property

theorem lat_smul (z : Lat d x V) (a : Root d x) :
    (a • z : Lat d x V).val = extend d x V a * z.val := by
  change a • z.val = _
  rw [Algebra.smul_def,ext_map]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSVanish
section


/-! # Reduction along the divisor and the constant component -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}

variable {A : Type u} [CommRing A] {f : R →+* A}

def vanish (d : ℕ) [NeZero d] (x : R) (f : R →+* A) (h : f x = 0) :
    Root d x →+* A :=
  AdjoinRoot.lift (f:=equation d x) f (0:A)
    (by rw [equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,zero_pow (NeZero.ne d),h,sub_self])

omit [Nontrivial R] in
theorem vanish_rad (h : f x = 0) : vanish d x f h (rad d x) = 0 := AdjoinRoot.lift_root _

omit [Nontrivial R] in
theorem vanish_const (h : f x = 0) (r : R) :
    vanish d x f h (algebraMap R (Root d x) r) = f r := AdjoinRoot.lift_of _

theorem rad_dvd_term {i : ZMod d} (hi : i ≠ 0) (r : R) :
    rad d x ∣ term d x i r := by
  rw [term_mul]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (fun e ↦ hi ((ZMod.val_eq_zero i).mp e))) _

theorem const_remainder (a : Root d x) :
    rad d x ∣ a - algebraMap R (Root d x) (coord d x 0 a) := by
  conv_rhs => lhs; rw [← sum_cut a]
  rw [← term_at_zero,← cut_apply,← Finset.sum_erase_eq_sub (mem_univ (0 : ZMod d))]
  apply Finset.dvd_sum
  intro i hi
  exact rad_dvd_term (mem_erase.mp hi).1 _

theorem vanish_apply (h : f x = 0) (a : Root d x) :
    vanish d x f h a = f (coord d x 0 a) := by
  obtain ⟨b,hb⟩ := const_remainder a
  have e := congrArg (vanish d x f h) hb
  rwa [map_sub,vanish_const,map_mul,vanish_rad,zero_mul,sub_eq_zero] at e

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSQuot
section


/-! # The canonical quotient by the radical parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}

abbrev Closed (x : R) := R ⧸ Ideal.span ({x}:Set R)

def quotient (x : R) : R →+* Closed x := Ideal.Quotient.mk _

omit [Nontrivial R] in
theorem quotient_zero (x a : R) : quotient x a = 0 ↔ x ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def reduce (d : ℕ) [NeZero d] (x : R) : Root d x →+* Closed x :=
  vanish d x (quotient x) ((quotient_zero x x).mpr (dvd_refl _))

omit [Nontrivial R] in
theorem reduce_const (r : R) :
    reduce d x (algebraMap R (Root d x) r) = quotient x r := vanish_const _ _

omit [Nontrivial R] in
theorem reduce_rad (d : ℕ) [NeZero d] (x : R) :
    reduce d x (rad d x) = 0 := vanish_rad _

omit [Nontrivial R] in
theorem reduce_surj (d : ℕ) [NeZero d] (x : R) :
    Function.Surjective (reduce d x) := by
  intro a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨algebraMap R (Root d x) r,reduce_const r⟩

theorem reduce_apply (a : Root d x) :
    reduce d x a = quotient x (coord d x 0 a) := vanish_apply _ _

theorem reduce_zero (a : Root d x) : reduce d x a = 0 ↔ rad d x ∣ a := by
  constructor
  · rw [reduce_apply,quotient_zero]
    intro h
    have hd := map_dvd (algebraMap R (Root d x)) h
    rw [← rad_pow] at hd
    simpa using dvd_add (const_remainder a)
      ((dvd_pow_self (rad d x) (NeZero.ne d)).trans hd)
  · rintro ⟨b,rfl⟩
    rw [map_mul,reduce_rad,zero_mul]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSCutDvd
section


/-! # The factorial index forces divisibility in the chosen homogeneous component -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}

theorem val_dvd {j : ℕ} (hj : j ∣ d) (s : ZMod d) : j ∣ (j • s).val := by
  have e : j • s = ((j*s.val:ℕ):ZMod d) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul]
  rw [e,ZMod.val_natCast,Nat.mod_eq_sub_mul_div]
  exact Nat.dvd_sub (dvd_mul_right j _) (dvd_mul_of_dvd_left hj _)

theorem cut_dvd {j : ℕ} (hj : j ∣ d) (s : ZMod d) (a : Root d x) (ha : reduce d x a = 0) :
    rad d x ^ j ∣ cut d x (j • s) a := by
  by_cases h : j • s = 0
  · rw [h,cut_apply,term_at_zero]
    rw [reduce_apply,quotient_zero] at ha
    have hd := map_dvd (algebraMap R (Root d x)) ha
    rw [← rad_pow] at hd
    exact (pow_dvd_pow _ (Nat.le_of_dvd (NeZero.pos d) hj)).trans hd
  · rw [cut_apply,term_mul]
    have ht : 0 < (j • s).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp h)
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_dvd ht (val_dvd hj s))) _

end BUFM.PositiveBG.Specialization.Surface
end

end
