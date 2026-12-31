import CapCycles
import CoreBatch00707
import CoreBatch00699
import Mathlib.Data.ZMod.Basic


-- CapHomology
section


/-! # The cap product on integral homology and cohomology -/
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

theorem cap_fill (h : p+1+(q+1)=r+1) (c : Chain X (r+2)) (a : closed X p) :
    capCycles h (fill r c) a ∈ boundaries X q := by
  refine ⟨sign (p+1) • capChain (lastStep h) a.val c,Subtype.ext ?_⟩
  change boundary (q+1) _ = capChain h a.val (boundary (r+1) c)
  rw [map_zsmul,cap_boundary,vanishes,cap_vanish,zero_add]

def contraction (h : p+1+(q+1)=r+1) : cycles X r →+ (Coh X p →+ H X q) where
  toFun := capClass h
  map_zero' := by
    apply AddMonoidHom.ext
    intro u
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) p).range u
    change cl q (capCycles h 0 a) = 0
    have hz : capCycles h 0 a = 0 := Subtype.ext ((capChain h a.val).map_zero)
    rw [hz,map_zero]
  map_add' z w := by
    apply AddMonoidHom.ext
    intro u
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) p).range u
    change cl q (capCycles h (z+w) a) = cl q (capCycles h z a) + cl q (capCycles h w a)
    rw [←map_add]
    exact congrArg (cl q) (Subtype.ext (map_add (capChain h a.val) z.val w.val))

def cap (h : p+1+(q+1)=r+1) : H X r →+ (Coh X p →+ H X q) :=
  QuotientAddGroup.lift _ (contraction h) (by
    rintro _ ⟨c,rfl⟩
    change contraction h (fill r c) = 0
    apply AddMonoidHom.ext
    intro u
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) p).range u
    change QuotientAddGroup.mk' (boundaries X q) (capCycles h (fill r c) a) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (cap_fill h c a))

theorem cap_classes (h : p+1+(q+1)=r+1) (z : cycles X r) (a : closed X p) :
    cap h (cl r z) (cls p a) = cl q (capCycles h z a) := rfl


end BUFM.Singular.Integral
end

end


-- CapNaturality
section



/-! # Naturality and the evaluation identity for the integral cap product -/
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

theorem cap_chain_natural (h : p+q=r) (f : C(X,Y)) (a : Chain Y p →+ ℤ) (c : Chain X r) :
    capChain h a (chains r f c) =
      chains q f (capChain h (a.comp (chains p f)) c) := by
  have e : (capChain h a).comp (chains r f) =
      (chains q f).comp (capChain h (a.comp (chains p f))) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    simp only [AddMonoidHom.comp_apply,chains_simplex,cap_of,map_zsmul,ContinuousMap.comp_assoc]
  exact DFunLike.congr_fun e c

theorem cap_push (h : p+1+(q+1)=r+1) (f : C(X,Y)) (u : Coh Y p) (x : H X r) :
    cap h (push r f x) u = push q f (cap h x (pullCoh p f u)) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X r) x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=Y) p).range u
  exact congrArg (cl q) (show capCycles h (pushCycle r f z) a =
      pushCycle q f (capCycles h z (inverseCochain p f a)) from
        Subtype.ext (cap_chain_natural h f a.val z.val))

def cup (h : p+1+(q+1)=r+1) (a : closed X p) (b : closed X q) : closed X r :=
  ⟨b.val.comp (capChain h a.val),by
    intro c
    rw [AddMonoidHom.comp_apply,cap_boundary,vanishes,cap_vanish,zero_add,map_zsmul,
      show b.val (boundary (q+1) _) = 0 from b.prop _,smul_zero]⟩

theorem cup_of (h : p+1+(q+1)=r+1) (a : closed X p) (b : closed X q)
    (s : C(Simplex (r+1),X)) :
    (cup h a b).val (of s) =
      a.val (of (s.comp (front h))) * b.val (of (s.comp (back h))) := by
  change b.val (capChain h _ _) = _
  rw [cap_of,map_zsmul,zsmul_eq_mul,Int.cast_id]

theorem dual_cap (h : p+1+(q+1)=r+1) (a : closed X p) (b : closed X q)
    (z : cycles X r) :
    kronecker q (cls q b) (cap h (cl r z) (cls p a)) = (cup h a b).val z.val := rfl


end BUFM.Singular.Integral
end

end


-- FlipCup
section



/-! # Flipping the two halves of an even-dimensional simplex -/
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

theorem reverse_front (h : p+p=r) :
    (flipOrder r).comp (front h) = (back h).comp (flipOrder p) := by
  rw [front,back,flipOrder,flipOrder,affine_comp,affine_comp]
  congr 1
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,Fin.val_rev]
  omega

theorem reverse_back (h : p+p=r) :
    (flipOrder r).comp (back h) = (front h).comp (flipOrder p) := by
  rw [front,back,flipOrder,flipOrder,affine_comp,affine_comp]
  congr 1
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,Fin.val_rev]
  omega

theorem smooth_flip (a : closed X p) (s : C(Simplex (p+1),X)) :
    (smooth a).val (of (s.comp (flipOrder (p+1)))) =
      parity (p+1) * (smooth a).val (of s) := by
  have ha := smooth_turn a (of s)
  rw [turn_of,map_zsmul,zsmul_eq_mul,Int.cast_id] at ha
  rw [←ha,←mul_assoc,parity_sq,one_mul]

theorem flip_cup (h : p+1+(p+1)=r+1) (a b : closed X p) (c : Chain X (r+1)) :
    (cup h (smooth a) (smooth b)).val (turn (r+1) c) =
      sign (p+1) * (cup h (smooth b) (smooth a)).val c := by
  have e : (cup h (smooth a) (smooth b)).val.comp (turn (r+1)) =
      sign (p+1) • (cup h (smooth b) (smooth a)).val := by
    apply FreeAbelianGroup.lift.ext
    intro s
    have ht : parity (r+1) = sign (p+1) := h ▸ parity_twice (p+1)
    rw [AddMonoidHom.comp_apply,turn_of,map_zsmul,ht,AddMonoidHom.smul_apply,cup_of,cup_of,
      ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,reverse_front h,reverse_back h,
      ← ContinuousMap.comp_assoc,← ContinuousMap.comp_assoc,
      smooth_flip,smooth_flip,mul_mul_mul_comm,parity_sq,one_mul]
    rw [mul_comm]
  have u := DFunLike.congr_fun e c
  rw [AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id] at u
  exact u


end BUFM.Singular.Integral
end

end


-- CapSymmetry
section


/-! # Graded symmetry of middle-dimensional integral evaluation -/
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

theorem cap_symmetry (h : p+1+(p+1)=r+1) (e : LowerFree X p)
    (u : H X r) (x y : Coh X p) :
    kronecker p y (cap h u x) = sign (p+1) * kronecker p x (cap h u y) := by
  obtain ⟨z,hz⟩ : ∃ z, cl r z = u := QuotientAddGroup.mk'_surjective (boundaries X r) u
  obtain ⟨a,ha⟩ : ∃ a, cls p a = x :=
    QuotientAddGroup.mk'_surjective (coboundary (X:=X) p).range x
  obtain ⟨b,hb⟩ : ∃ b, cls p b = y :=
    QuotientAddGroup.mk'_surjective (coboundary (X:=X) p).range y
  rw [←hz,←ha,←hb,←cls_smooth e a,←cls_smooth e b,dual_cap,dual_cap,
      ←turn_eval _ z,flip_cup]

theorem skew_cap (h : p+1+(p+1)=r+1) (e : LowerFree X p) (ho : Odd (p+1))
    (u : H X r) (x y : Coh X p) :
    kronecker p x (cap h u y) = -kronecker p y (cap h u x) := by
  rw [cap_symmetry h e u y x,sign,ho.neg_one_pow,neg_one_mul]


end BUFM.Singular.Integral
end

end


-- PoincareIntersection
section



/-! # The middle lattice from an integral fundamental class -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

abbrev top (n : ℕ) := n+1+n

theorem degree (n : ℕ) : n+1+(n+1) = top n + 1 := rfl

structure Poincare (X : Type u) [TopologicalSpace X] (n : ℕ) where
  fundamental : H X (top n)
  lower : LowerFree X n
  finite : Module.Finite ℤ (H X n)
  iso : Function.Bijective (cap (degree n) fundamental)

namespace Poincare
variable (P : Poincare X n)

def dual : Coh X n ≃+ H X n := AddEquiv.ofBijective _ P.iso

def evaluation : H X n ≃+ (H X n →ₗ[ℤ] ℤ) :=
  (P.dual.symm.trans (universal P.lower)).trans (addMonoidHomLequivInt ℤ).toAddEquiv

theorem evaluation_apply (x y : H X n) :
    P.evaluation x y = kronecker n (P.dual.symm x) y := rfl

theorem evaluation_dual (x y : Coh X n) :
    P.evaluation (P.dual x) (P.dual y) = kronecker n x (cap (degree n) P.fundamental y) := by
  rw [evaluation_apply,P.dual.symm_apply_apply]
  rfl

theorem antisymmetric (ho : Odd (n+1)) (x y : H X n) :
    P.evaluation x y = -P.evaluation y x := by
  obtain ⟨x,rfl⟩ := P.dual.surjective x
  obtain ⟨y,rfl⟩ := P.dual.surjective y
  rw [P.evaluation_dual,P.evaluation_dual]
  exact skew_cap _ P.lower ho _ x y

def lattice (ho : Odd (n+1)) : Central.Duality X n where
  finite := P.finite
  pair := P.evaluation.toAddMonoidHom.toIntLinearMap
  skew := P.antisymmetric ho
  perfect := P.evaluation.bijective

theorem invariant (ho : Odd (n+1)) (f : C(X,X))
    (hf : Function.Injective (push n f))
    (hu : push (top n) f P.fundamental = P.fundamental) :
    (P.lattice ho).intersection.Preserved f := by
  intro x y
  let a := P.dual.symm (push n f x)
  have he : P.dual (pullCoh n f a) = x := by
    apply hf
    change push n f (cap (degree n) P.fundamental (pullCoh n f a)) = _
    rw [←cap_push,hu]
    exact P.dual.apply_symm_apply (push n f x)
  change kronecker n a (push n f y) = kronecker n (P.dual.symm x) y
  rw [←natural_pair,←P.dual.symm_apply_apply (pullCoh n f a),he]

end Poincare

end BUFM.Singular.Integral
end

end


-- CohomologyCokernel
section




/-! # The cokernel of multiplication by N on integral middle cohomology -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} [TopologicalSpace X] {n : ℕ} {W : Type v} [Fintype W]
namespace WithValues

variable (N : ℕ)

abbrev modN : ℤ →+ ZMod N := (Int.castRingHom (ZMod N)).toAddMonoidHom

abbrev red (n : ℕ) : Integral.Coh X n →+ Coh (ZMod N) X n :=
  convertClass n (modN N)

theorem eval_red (x : Integral.Coh X n) (z : H X n) :
    kronecker n (red N n x) z = (Integral.kronecker n x z : ZMod N) :=
  evaluate_change _ _ _

theorem red_onto (h : LowerFree X n) (hf : Module.Free ℤ (H X n)) :
    Function.Surjective (red (X:=X) N n) := by
  intro b
  have hq : Function.Surjective (modN N) := ZMod.intCast_surjective
  obtain ⟨f,hf⟩ := Module.projective_lifting_property (modN N).toIntLinearMap
    (kronecker n b).toIntLinearMap hq
  obtain ⟨x,hx⟩ := Integral.kronecker_surjective X n f.toAddMonoidHom
  refine ⟨x,kronecker_injective h (AddMonoidHom.ext fun y ↦ ?_)⟩
  rw [eval_red,hx]
  exact DFunLike.congr_fun hf y

theorem red_kernel [NeZero N] (h : LowerFree X n) (x : Integral.Coh X n) :
    red N n x = 0 ↔ ∃ y, (N : ℤ) • y = x := by
  constructor
  · intro hx
    have hd (z : H X n) : (N : ℤ) ∣ Integral.kronecker n x z := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← eval_red,hx,map_zero]
      rfl
    choose f he using hd
    have hn : (N : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    let g : H X n →+ ℤ :=
      { toFun := f
        map_zero' := by apply mul_left_cancel₀ hn; rw [← he,map_zero,mul_zero]
        map_add' := fun z w ↦ by apply mul_left_cancel₀ hn; rw [mul_add,← he,← he,← he,map_add] }
    obtain ⟨y,hy⟩ := Integral.kronecker_surjective X n g
    refine ⟨y,Integral.kronecker_injective h (AddMonoidHom.ext fun z ↦ ?_)⟩
    rw [map_zsmul,hy,AddMonoidHom.smul_apply,zsmul_eq_mul]
    exact (he z).symm
  · rintro ⟨y,rfl⟩
    refine kronecker_injective h (AddMonoidHom.ext fun z ↦ ?_)
    rw [eval_red,map_zsmul,AddMonoidHom.smul_apply,zsmul_eq_mul,map_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr ⟨_,rfl⟩

end WithValues
end BUFM.Singular.Integral
end

end
