import CoreBatch16139
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Homotopy.Lifting
import CoreBatch00708
import CoreBatch00672


-- RedFGenerate
section


/-! # Presentation of every nonempty join in the first nonvanishing support degree -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} 
    {S D : Finset J} {d n : ℕ} {i j : J} {a b : Mu m} {c z : J → Mu m}
open Rel
namespace Cells
variable {M : Family m J X} (H : Cells M d)


def step (H : Cells M d) (hi : i ∉ S) (hc : 0 < S.card)
    (hn : 0 < n) (hd : n + S.card = d) (P : Presentation M S (n+1)) :
    Presentation M (insert i S) n where
  gen := P.adjoin hi
  uses := P.adjoin_uses hi
  equiv := P.adjoin_equiv hi
  detect := P.adjoin_detect hi (fun a ↦ H.arm_zero hi a hn (by omega)) (H.lower S hn hd.le)
  rows _ := P.adjoin_rows hi
  rowReach hj a k hk z := ⟨0, (map_zero _).trans (P.adjoin_rows hi k hk z).symm⟩
  lift f hu hb := by
    obtain ⟨F,hF⟩ := P.adjoin_lift hi (fun a ↦ H.arm_zero hi a hn (by omega)) (H.lower S hn hd.le) f hu hb
    refine ⟨F,hF,?_⟩
    intro j hj a w
    rw [H.arm_zero hj a hn (by omega) w,map_zero,map_zero]

include H in
theorem generators (hm : Odd m) (hS : 0 < S.card)
    (hn : 0 < n) (hd : n + S.card = d + 1) : Nonempty (Presentation M S n) := by
  induction S using Finset.induction_on generalizing n with
  | empty => simp at hS
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi] at hd
    by_cases hs : S = ∅
    · subst S
      rw [card_empty] at hd
      have ht : n = d := by omega
      subst n
      exact ⟨start hm hn i (H.orientation i 1).some H⟩
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    exact ⟨H.step hi hp hn (by omega) (ih hp (Nat.succ_pos n) (by omega)).some⟩

end Cells

end BUFM.Singular.Central.Join
end


end


-- RedFInjective
section



/-! # Complex-coefficient duality with no freeness hypothesis -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

theorem extend₀ {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W]
    (b : V →+ W) (L : V →+ ℂ) (h : ∀ x, b x = 0 → L x = 0) :
    ∃ G : W →+ ℂ, ∀ x, G (b x) = L x := by
  let f := Integral.intoRange b
  have hk : f.ker ≤ L.ker := fun x hx ↦ h x (congrArg Subtype.val (show f x = 0 from hx))
  let E := f.liftOfSurjective (G₃:=ℂ) (Integral.range_onto _)
  have e : (E ⟨L,hk⟩).comp f = L :=
    congrArg Subtype.val (E.symm_apply_apply ⟨L,hk⟩)
  obtain ⟨G,hG⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom _
    b.range.subtype_injective (E ⟨L,hk⟩)
  exact ⟨G, fun x ↦ (DFunLike.congr_fun hG (f x)).trans (DFunLike.congr_fun e x)⟩

open Integral.WithValues
variable {X : Type u} [TopologicalSpace X] {n : ℕ}

theorem kronecker_mono :
    Function.Injective (kronecker (X:=X) (R:=ℂ) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) n).range x
  apply (QuotientAddGroup.eq_zero_iff a).mpr
  obtain ⟨G,hG⟩ := extend₀ (boundary n) a.val
    (fun x e ↦ DFunLike.congr_fun hx (cl n ⟨x,e⟩))
  exact ⟨G,Subtype.ext (AddMonoidHom.ext hG)⟩

end BUFM.Singular.Central.Join
end


end


-- RedFPassage
section


/-! # Descent of complex-valued functionals across the orbit map -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} [Fintype J]
    {n : ℕ} {M : Family m J X} {T : Type w} [AddCommGroup T] {W : Type z} [AddCommGroup W]
open Rel

abbrev Family.V (M : Family m J X) [Fintype J] (n : ℕ) := Relative (M.full univ) n

abbrev Family.act (M : Family m J X) [Fintype J] (n : ℕ) (c : J → Mu m) :=
  Rel.map (M.on_full univ c) n

/-- The two elementary transfer identities are recorded separately from the
boundary map of the pair. The sole condition at the kernel of the latter
is pointwise invariance of its elements. -/
structure Passage (M : Family m J X) (n : ℕ) (T : Type w) [AddCommGroup T]
    (g : (J → Mu m) → W →+ W) where
  q : M.V n →+ T
  b : T →+ W
  scalar : ∀ a x, q (M.act n (shift J a) x) = q x
  degree : ∀ y, ∃ x, q x = m • y
  orbit : ∀ x, q x = 0 → (∑ a : Mu m, M.act n (shift J a) x) = 0
  onto : Function.Surjective b
  natural : ∀ c x, b (q (M.act n c x)) = g c (b (q x))
  fixed : ∀ c x, b (q x) = 0 → q (M.act n c x) = q x

theorem scalar_zero {b : ℂ} (h : (∑ _a : Mu m, b) = 0) : b = 0 := by
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))

namespace Passage
variable {g : (J → Mu m) → W →+ W} (D : Passage M n T g)
include D

theorem test (F : W →+ ℂ) (h : ∀ x, F (D.b (D.q x)) = 0) (z : W) : F z = 0 := by
  obtain ⟨y,rfl⟩ := D.onto z
  obtain ⟨x,hx⟩ := D.degree y
  have t := h x
  rw [hx,map_nsmul,map_nsmul,nsmul_eq_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))

theorem descend (L : M.V n →+ ℂ) (h : ∀ a x, L (M.act n (shift J a) x) = L x) :
    ∃ F : T →+ ℂ, ∀ x, F (D.q x) = L x := by
  refine extend₀ D.q L fun x hx ↦ ?_
  have e := congrArg L (D.orbit x hx)
  rw [map_sum,map_zero] at e
  simp only [h] at e
  exact scalar_zero (m:=m) e

end Passage

end BUFM.Singular.Central.Join
end


end


-- RedFConsequence
section


/-! # Vanishing on the ambient term and lifting top cycles -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} [Fintype J]
    {n : ℕ} {M : Family m J X} {T : Type w} [AddCommGroup T] {W : Type z} [AddCommGroup W]
open Rel

namespace Presentation
variable {g : (J → Mu m) → W →+ W}
    (P : Presentation M univ n) (D : Passage M n T g)
include P

theorem recover (F G : M.V n →+ ℂ) (h : ∀ z, F (P.gen z) = G (P.gen z))
    (x : M.V n) : F x = G x := by
  rw [←sub_eq_zero]
  exact P.detect (F-G) (fun z ↦ sub_eq_zero.mpr (h z)) x

theorem row_test (hc : 1 < Fintype.card J) (i : J) (F : M.V n →+ ℂ) (x : M.V n) :
    (∑ a : Mu m, F (M.act n (turn i a) x)) = 0 := by
  let L : M.V n →+ ℂ :=
    { toFun y := ∑ a, F (M.act n (turn i a) y)
      map_zero' := by simp
      map_add' y z := by simp only [map_add,sum_add_distrib] }
  refine P.detect L (fun z ↦ ?_) x
  change (∑ a, F (Rel.map (M.on_full univ (turn i a)) n (P.gen z))) = 0
  simp only [P.equiv]
  rw [←map_sum,P.rows (by rwa [card_univ]) i (mem_univ i) z,map_zero]

include D in
theorem full_lift (hc : 1 < Fintype.card J) (f : topCycles m J) :
    ∃ F : W →+ ℂ, ∀ z, F (D.b (D.q (P.gen z))) = f.val z := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  obtain ⟨L,hL,_⟩ := P.lift f.val
    (fun x y h ↦ congrArg _ (funext fun j ↦ h j (mem_univ j)))
    (fun j _ ↦ f.prop.2 j)
  have hs (a : Mu m) (x : M.V n) : L (M.act n (shift J a) x) = L x := by
    refine P.recover (L.comp (M.act n (shift J a))) L ?_ x
    intro z
    rw [AddMonoidHom.comp_apply,Family.act,P.equiv,hL,hL,f.prop.1]
  obtain ⟨G,hG⟩ := D.descend L hs
  have hk (x : M.V n) (hx : D.b (D.q x) = 0) : L x = 0 := by
    have he (a : Mu m) : L (M.act n (turn i a) x) = L x := by
      rw [← hG,← hG x,D.fixed _ _ hx]
    have e := P.row_test hc i L x
    simp only [he] at e
    exact scalar_zero (m:=m) e
  obtain ⟨F,hF⟩ := extend₀ (D.b.comp D.q) L hk
  exact ⟨F,fun z ↦ (hF _).trans (hL z)⟩

include D in
theorem full_detect (F : W →+ ℂ) (h : ∀ z, F (D.b (D.q (P.gen z))) = 0)
    (x : W) : F x = 0 := D.test F (P.detect (F.comp (D.b.comp D.q)) h) x

end Presentation

end BUFM.Singular.Central.Join
end


end


-- RedFTrace
section


/-! # Evaluation of the matrix trace on the top cycle space -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Module Finset
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

theorem back (c : J → Mu m) :
    onto ∘ₗ ((move c).comp (topCycles m J).subtype) = action c := by
  apply LinearMap.ext
  intro f
  exact project_id (action c f)

theorem trace (c : J → Mu m) :
    LinearMap.trace ℂ _ (action c) = ∑ x, coeff (c * x) x := by
  rw [←back,LinearMap.trace_comp_comm',LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _),
    LinearMap.toMatrix_eq_toMatrix',Matrix.trace]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix'_apply]
  change (∑ y, coeff (c * x) y * (if y = x then 1 else 0)) = coeff (c * x) x
  simp only [mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq']

open Fourier

omit [Fintype J] in
theorem local_entry (c x : J → Mu m) (a : Mu m) (i : J) :
    reduced ((shift J a⁻¹ * (c*x)) i) (x i) =
      (m:ℂ)⁻¹ * (if c i = a then (m:ℂ)-1 else -1) := by
  unfold reduced delta
  have h : (shift J a⁻¹ * (c*x)) i = x i ↔ c i = a := by
    change a⁻¹ * (c i * x i) = x i ↔ _
    rw [inv_mul_eq_iff_eq_mul,mul_left_inj]
  rw [if_congr h rfl rfl]
  by_cases ha : c i = a
  · simp only [if_pos ha,mul_sub,inv_mul_cancel₀ (nz m),mul_one]
  · simp [ha]

end BUFM.Singular.Central.Join
end


end


-- RedFDiagonal
section


/-! # Top-cycle character under the coordinate action -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Module Finset
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

open Fourier

theorem row_diagonal (c x : J → Mu m) (a : Mu m) :
    row (shift J a⁻¹ * (c*x)) x =
    (Fintype.card (J → Mu m):ℂ)⁻¹ * ((-1:ℂ)^Fintype.card J *
      (1-(m:ℂ)) ^ finrank ℂ (Module.End.eigenspace (diagonalMap c) a.val.val)) := by
  have e (i : J) : (if c i = a then (m:ℂ)-1 else -1) =
      -(if c i = a then (1-(m:ℂ)) else 1) := by
    by_cases h : c i = a <;> simp [h]
  simp only [row,local_entry,e,prod_mul_distrib,prod_const,card_univ,prod_neg,
    Fintype.card_fun,card,Nat.cast_pow,inv_pow]
  rw [(LinearEquiv.ofBijective _ (restriction c a)).finrank_eq,finrank_pi,
    Fintype.card_subtype,← prod_filter, prod_const]

theorem count_nonzero (m : ℕ) [NeZero m] (J : Type u) [Fintype J] :
    (Fintype.card (J → Mu m):ℂ) ≠ 0 := by
  rw [Fintype.card_fun,card,Nat.cast_pow]
  exact pow_ne_zero _ (nz m)

theorem formula (c : J → Mu m) :
    LinearMap.trace ℂ _ (action c) =
      ((-1:ℂ)^Fintype.card J/(m:ℂ)) * ∑ a : Mu m,
        (1-(m:ℂ)) ^ finrank ℂ (Module.End.eigenspace (diagonalMap c) a.val.val) := by
  rw [trace]
  have eq (x : J → Mu m) : coeff (c*x) x =
      (Fintype.card (J → Mu m):ℂ)⁻¹ *
        (((-1:ℂ)^Fintype.card J/(m:ℂ)) * ∑ a : Mu m,
          (1-(m:ℂ)) ^ finrank ℂ (Module.End.eigenspace (diagonalMap c) a.val.val)) := by
    unfold coeff
    rw [← Equiv.sum_comp (Equiv.inv (Mu m))]
    simp only [Equiv.inv_apply,row_diagonal,← mul_sum]
    rw [div_eq_mul_inv,mul_assoc, mul_left_comm (m:ℂ)⁻¹, mul_left_comm (m:ℂ)⁻¹]
  simp only [eq, sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel_left₀ (count_nonzero m J)]

end BUFM.Singular.Central.Join
end


end


-- RedFBridge
section


/-! # Trace of a projective diagonal transformation from an equivariant join comparison -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Module Finset
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

open Fermat Integral Integral.WithValues.ComplexCoefficients Fourier
attribute [local instance] Integral.WithValues.ComplexCoefficients.coefficients

/-- The cohomological comparison targeted below, stated independently of traces. -/
def ComparesJoin : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 < m → Odd m → ∀ {J : Type u} [Fintype J], Fintype.card J = m →
  ∃ e : WithValues.Coh ℂ (Fibre m J) (m-3) ≃ₗ[ℂ] topCycles m J,
    ∀ (c : J → Mu m) x,
      e (pull _ (transform (representation c) (Equiv.refl J)) x) = action c (e x)

theorem from_join (H : ComparesJoin.{u}) : ComplexTrace.{u} := by
  intro m _ hm ho J _ hc _ c _ _
  obtain ⟨e,he⟩ := H hm ho hc
  rw [←LinearMap.trace_conj' _ e]
  have hs : e.conj (pull (m-3) (transform (representation c) (Equiv.refl _))) =
      action c := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,he]
  have hp : (-1:ℂ)^m = (-1:ℂ)^(m-2) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ m by omega),pow_add]
    norm_num
  rw [hs,formula,hc,hp]

end BUFM.Singular.Central.Join
end


end


-- RedFDual
section



/-! # Equivariant comparison with complex singular cohomology -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} [Fintype J]
    {n k : ℕ} {M : Family m J X} {T : Type w} [AddCommGroup T]
    {Y : Type z} [TopologicalSpace Y] {g : (J → Mu m) → C(Y,Y)}
open Integral.WithValues Integral.WithValues.ComplexCoefficients
attribute [local instance] Integral.WithValues.ComplexCoefficients.coefficients

namespace Presentation
variable (P : Presentation M univ n) (D : Passage M n T (fun c ↦ push k (g c)))

variable (hc : 1 < Fintype.card J)
include P D hc

def eval : Coh ℂ Y k →ₗ[ℂ] ((J → Mu m) → ℂ) where
  toFun a z := kronecker k a (D.b (D.q (P.gen z)))
  map_add' a b := by funext z; simp
  map_smul' c a := by funext z; exact evaluation_smul c a _

theorem eval_mem (a : Coh ℂ Y k) : P.eval D a ∈ topCycles m J := by
  constructor
  · intro s z
    change kronecker _ a (D.b (D.q (P.gen (shift J s * z)))) = kronecker _ a (D.b (D.q (P.gen z)))
    rw [← P.equiv,D.scalar]
  · intro j z
    change (∑ a' : Mu m, kronecker _ a (D.b (D.q (P.gen (turn j a' * z))))) = 0
    rw [←map_sum,←map_sum,←map_sum,P.rows (by rwa [card_univ]) j (mem_univ j) z,
      map_zero,map_zero,map_zero]

def toCycles (hc : 1 < Fintype.card J) : Coh ℂ Y k →ₗ[ℂ] topCycles m J :=
  (P.eval D).codRestrict _ (P.eval_mem D hc)

theorem bijective : Function.Bijective (P.toCycles D hc) := by
  constructor
  · intro a b e
    apply kronecker_mono
    apply AddMonoidHom.ext
    intro x
    rw [←sub_eq_zero]
    refine P.full_detect D (kronecker k a - kronecker k b) ?_ x
    intro z
    exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val e) z)
  · intro f
    obtain ⟨F,hF⟩ := P.full_lift D hc f
    obtain ⟨a,ha⟩ := kronecker_surjective Y k F
    exact ⟨a,Subtype.ext (funext fun z ↦ (DFunLike.congr_fun ha _).trans (hF z))⟩

def iso (hc : 1 < Fintype.card J) : Coh ℂ Y k ≃ₗ[ℂ] topCycles m J :=
  LinearEquiv.ofBijective _ (P.bijective D hc)

theorem intertwine (c : J → Mu m) (a : Coh ℂ Y k) :
    P.iso D hc (pull _ (g c) a) = action c (P.iso D hc a) := by
  apply Subtype.ext
  funext z
  change kronecker _ (pullCoh k (g c) a) (D.b (D.q (P.gen z))) =
    kronecker _ a (D.b (D.q (P.gen (c*z))))
  rw [natural_pair,←P.equiv,D.natural]

end Presentation

end BUFM.Singular.Central.Join
end


end


-- RedFLifts
section



/-! # Lifts of continuous singular simplices through the finite cover -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] 
    {m n : ℕ} [NeZero m] {f : C(X,Y)} {l : Mu m → C(X,X)}
open Rel FreeAbelianGroup

structure Sheets (f : C(X,Y)) (l : Mu m → C(X,X)) : Prop where
  cover : IsCoveringMap f
  onto : Function.Surjective f
  multiply : ∀ a b x, l (a*b) x = l a (l b x)
  deck : ∀ a x, f (l a x) = f x
  runs : ∀ x y, f x = f y → ∃ a, l a x = y

namespace Sheets
variable (h : Sheets f l)
include h

def corner (n : ℕ) : Simplex n := ⟨_,single_mem_stdSimplex ℝ 0⟩

def stretch (n : ℕ) : C(unitInterval × Simplex n, Simplex n) where
  toFun x := ⟨(1 - x.1.val) • (corner n).val + x.1.val • x.2.val,
    convex_stdSimplex _ _ (corner n).prop x.2.prop
      (sub_nonneg.mpr x.1.prop.2) x.1.prop.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const |>.add ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))

theorem lift (s : C(Simplex n,Y)) : ∃ t : C(Simplex n,X), f.comp t = s := by
  obtain ⟨x,hx⟩ := h.onto (s (corner n))
  have e₀ (w : Simplex n) : (s.comp (stretch n)) (0,w) = f ((ContinuousMap.const _ x) w) := by
    have e : stretch n (0,w) = corner n := Subtype.ext (by simp [stretch])
    rw [ContinuousMap.comp_apply,e]
    exact hx.symm
  let a := h.cover.liftHomotopy (s.comp (stretch n)) _ e₀
  refine ⟨a.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)),ContinuousMap.ext fun w ↦ ?_⟩
  have e : stretch n (1,w) = w := Subtype.ext (by simp [stretch])
  exact (congrFun (h.cover.liftHomotopy_lifts _ _ e₀) (1,w)).trans (congrArg s e)

theorem compare {s t : C(Simplex n,X)} (e : f.comp s = f.comp t) :
    ∃ a, (l a).comp s = t := by
  letI : PreconnectedSpace (Simplex n) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex _ _).isPreconnected
  obtain ⟨a,ha⟩ := h.runs _ _ (DFunLike.congr_fun e (corner n))
  refine ⟨a,ContinuousMap.ext ?_⟩
  apply congrFun (h.cover.eq_of_comp_eq ((l a).comp s).continuous t.continuous ?_ (corner n) ha)
  funext w
  exact (h.deck a (s w)).trans (DFunLike.congr_fun e w)
end Sheets

end BUFM.Singular.Central.Join
end


end


-- RedFTransfer
section


/-! # The transfer on integral singular chains -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] 
    {m n : ℕ} [NeZero m] {f : C(X,Y)} {l : Mu m → C(X,X)}
open Rel FreeAbelianGroup

namespace Sheets
variable (h : Sheets f l)
include h

def up (n : ℕ) : Chain Y n →+ Chain X n := FreeAbelianGroup.lift fun s ↦
  ∑ a, of ((l a).comp (h.lift s).choose)

theorem up_of (s : C(Simplex n,X)) :
    h.up n (of (f.comp s)) = ∑ a, of ((l a).comp s) := by
  obtain ⟨b,hb⟩ := h.compare (h.lift (f.comp s)).choose_spec.symm
  rw [up,FreeAbelianGroup.lift.of,← hb]
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro a
  exact congrArg FreeAbelianGroup.of (ContinuousMap.ext fun w ↦ (h.multiply a b (s w)).symm)

theorem norm (c : Chain X n) : h.up n (chains n f c) = ∑ a, chains n (l a) c := by
  let g : Chain X n →+ Chain X n :=
    { toFun u := ∑ a, chains n (l a) u
      map_zero' := by simp
      map_add' x y := by simp only [map_add,sum_add_distrib] }
  have E : (h.up n).comp (chains n f) = g := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.comp_apply,chains_simplex,h.up_of]
    rfl
  exact DFunLike.congr_fun E c

theorem degree (c : Chain Y n) : chains n f (h.up n c) = m • c := by
  have E : (chains n f).comp (h.up n) = m • AddMonoidHom.id (Chain Y n) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    obtain ⟨t,rfl⟩ := h.lift s
    have eq (a : Mu m) : f.comp ((l a).comp t) = f.comp t :=
      ContinuousMap.ext fun w ↦ h.deck a (t w)
    simp only [AddMonoidHom.comp_apply,h.up_of,map_sum,chains_simplex,eq,
      sum_const,card_univ,card,AddMonoidHom.smul_apply,AddMonoidHom.id_apply]
  exact DFunLike.congr_fun E c

theorem commute (c : Chain Y (n+1)) :
    boundary n (h.up (n+1) c) = h.up n (boundary n c) := by
  have E : (boundary n).comp (h.up (n+1)) = (h.up n).comp (boundary n) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    obtain ⟨t,rfl⟩ := h.lift s
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← chains_simplex,h.norm,
      map_sum,natural,h.norm]
    exact sum_congr rfl fun a _ ↦ natural _ _
  exact DFunLike.congr_fun E c

end Sheets

end BUFM.Singular.Central.Join
end


end


-- RedFPull
section


/-! # Two transfer identities in relative singular homology -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] 
    {m n : ℕ} [NeZero m] {f : C(X,Y)} {l : Mu m → C(X,X)}
open Rel FreeAbelianGroup

namespace Sheets
variable (h : Sheets f l)
include h

variable {A : Set X} {B : Set Y}

theorem up_supp (hf : ∀ x, f x ∈ B → x ∈ A) {c : Chain Y n} (hc : c ∈ supported B n) :
    h.up n c ∈ supported A n := by
  refine support_test _ _ ?_ hc
  intro s hs
  obtain ⟨t,rfl⟩ := h.lift s
  rw [h.up_of]
  apply AddSubgroup.sum_mem
  intro a _
  exact support_of fun x ↦ hf _ (by rw [ContinuousMap.comp_apply,h.deck]; exact hs x)

theorem up_null (hf : ∀ x, f x ∈ B → x ∈ A) {c : Chain Y n} (hc : c ∈ nulls B n) :
    h.up n c ∈ nulls A n := by
  obtain ⟨_,⟨b,rfl⟩,a,ha,rfl⟩ := AddSubgroup.mem_sup.mp hc
  rw [map_add,← h.commute]
  exact (nulls _ _).add_mem (trivial_bdy _ _) (trivial_support (h.up_supp hf ha))

theorem up_good (hf : ∀ x, f x ∈ B → x ∈ A) {c : Chain Y (n+1)} (hc : Good B c) :
    Good A (h.up (n+1) c) := by
  rw [Good,h.commute]
  exact h.up_supp hf hc

def pull (hf : ∀ x, f x ∈ B → x ∈ A) (n : ℕ) : Relative B n →+ Relative A n :=
  QuotientAddGroup.map _ _
    (((h.up (n+1)).comp (Pair.Z B n).subtype).codRestrict (Pair.Z A n)
      fun z ↦ h.up_good hf z.prop)
    fun _ hz ↦ h.up_null hf hz

theorem pull_map (hf : ∀ x, f x ∈ B → x ∈ A) (k : Set.MapsTo f A B)
    (g : ∀ a, Set.MapsTo (l a) A A) (x : Relative A n) :
    h.pull hf n (Rel.map k n x) = ∑ a, Rel.map (g a) n x := by
  obtain ⟨c,hc,rfl⟩ := rep x
  let z (a : Mu m) : Pair.Z A n := ⟨_,valid_maps (g a) hc⟩
  change proj A n ⟨_,h.up_good hf (valid_maps k hc)⟩ = ∑ a, proj A n (z a)
  rw [←map_sum]
  apply congrArg (proj A n)
  apply Subtype.ext
  change _ = (Pair.Z A n).subtype (∑ x, z x)
  rw [map_sum]
  exact h.norm c

theorem map_pull (hf : ∀ x, f x ∈ B → x ∈ A) (k : Set.MapsTo f A B)
    (y : Relative B n) : Rel.map k n (h.pull hf n y) = m • y := by
  obtain ⟨c,hc,rfl⟩ := rep y
  change proj B n ⟨_,valid_maps k (h.up_good hf hc)⟩ = m • proj B n ⟨c,hc⟩
  rw [←map_nsmul]
  apply congrArg (proj B n)
  apply Subtype.ext
  exact h.degree c

theorem scalar (k : Set.MapsTo f A B)
    (a : Mu m) (g : Set.MapsTo (l a) A A) (x : Relative A n) :
    Rel.map k n (Rel.map g n x) = Rel.map k n x :=
  Rel.map_comp g k k (ContinuousMap.ext fun y ↦ (h.deck a y).symm) x

end Sheets

end BUFM.Singular.Central.Join
end


end


-- RedFAmbient
section


/-! # Ambient homology, restriction and connecting homomorphism -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel

theorem into_pair {f : C(X,Y)} (h : Set.MapsTo f A U) (x : H X n) :
    Rel.map h n (Pair.restrict A n x) = Pair.restrict U n (push n f x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  rfl

theorem delta_natural {f : C(X,Y)} (h : Set.MapsTo f A U) (x : Relative A (n+1)) :
    push n (restrictTo h) (deltaB A n x) = deltaB U n (Rel.map h (n+1) x) := by
  obtain ⟨c,hc,rfl⟩ := rep x
  let b := edgeCycle A n ⟨c,hc⟩
  have he : chains (n+1) (inclusion U) (pushCycle n (restrictTo h) b).val =
      boundary (n+1) (chains (n+2) f c) := by
    change chains _ _ (chains _ _ b.val) = _
    rw [←chains_comp,natural,←show chains _ _ b.val = _ from edge_formula ⟨c,hc⟩,
      ←chains_comp]
    rfl
  exact (delta_box (valid_maps h hc) he).symm

theorem delta_onto (h : ∀ x : H X n, x = 0) : Function.Surjective (deltaB A n) := by
  intro x
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries A n) x
  have t := h (cl n (pushCycle n (inclusion A) c))
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff _).mp t
  have e : chains (n+1) (inclusion A) c.val = boundary (n+1) b :=
    congrArg Subtype.val hb.symm
  exact ⟨box (A:=A) (c:=b) ⟨_,e⟩,delta_box _ e⟩

theorem delta_kernel (x : Relative A (n+1)) (hx : deltaB A n x = 0) :
    ∃ y, Pair.restrict A (n+1) y = x := by
  obtain ⟨c,hc,rfl⟩ := rep x
  let a := edgeCycle A n ⟨c,hc⟩
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff a).mp hx
  have hy : boundary (n+1) (c - chains _ (inclusion A) b) = 0 := by
    rw [map_sub,natural,←show chains _ _ a.val = _ from edge_formula ⟨c,hc⟩,
      show boundary (n+1) b = a.val from congrArg Subtype.val hb,sub_self]
  let z : cycles X (n+1) := ⟨_,hy⟩
  refine ⟨cl _ z,?_⟩
  change box (A:=A) (c:=z.val) (incl A _ z).prop = _
  rw [same]
  change c - _ - c ∈ _
  rw [sub_right_comm,sub_self,zero_sub]
  exact (nulls _ _).neg_mem (trivial_support ⟨b,rfl⟩)

theorem ambient_fixed {f : C(X,X)} (h : Set.MapsTo f A A)
    (e : ∀ z : H X (n+1), push (n+1) f z = z)
    {x : Relative A (n+1)} (hx : deltaB A n x = 0) : Rel.map h _ x = x := by
  obtain ⟨y,rfl⟩ := delta_kernel x hx
  rw [into_pair,e]
end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFGeometry
section


/-! # Factoring the projection through the excision window -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} [Fintype J]
    {k : ℕ} {M : Family m J X} {P : Type w} [TopologicalSpace P]
    {Y : Type z} [TopologicalSpace Y] {g : (J → Mu m) → C(Y,Y)}
open Rel

/-- A closed hypersurface as an equivariant deformation retract of A.
U is the complement of the hypersurface, covered by X. -/
structure Geometry (M : Family m J X) (P : Type w) [TopologicalSpace P]
    (g : (J → Mu m) → C(Y,Y)) where
  U : Set P
  A : Set P
  f : C(X,U)
  deck : Sheets f (fun a ↦ M.shiftMap (shift J a))
  u_open : IsOpen U
  a_open : IsOpen A
  cover : ∀ x, x ∈ A ∨ x ∈ U
  matchA : ∀ x, (f x).val ∈ A ↔ x ∈ M.full univ
  move : (J → Mu m) → C(P,P)
  preserves : ∀ c, Set.MapsTo (move c) A A
  projects : ∀ c x, (f (M.shiftMap c x)).val = move c (f x).val
  homotopy : ∀ c, (move c).Homotopic (ContinuousMap.id P)
  retract : C(A,Y)
  sectionMap : C(Y,A)
  left : ∀ x, retract (sectionMap x) = x
  right : (sectionMap.comp retract).Homotopic (ContinuousMap.id A)
  intertwine : ∀ c x, retract (restrictTo (preserves c) x) = g c (retract x)

namespace Geometry
variable (G : Geometry M P g)

abbrev j : C(X,P) := (inclusion G.U).comp G.f

include G

theorem esc : Set.MapsTo (inclusion G.U) (part G.U G.A) G.A := fun _ h ↦ h

theorem via : Set.MapsTo G.f (M.full univ) (part G.U G.A) := fun _ h ↦ (G.matchA _).mpr h

theorem jump : Set.MapsTo G.j (M.full univ) G.A := fun _ h ↦ (G.matchA _).mpr h

theorem factors (x : M.V k) :
    Rel.map G.jump k x = Rel.map G.esc k (Rel.map G.via k x) :=
  (Rel.map_comp G.via G.esc G.jump rfl x).symm

theorem window (n : ℕ) : Function.Bijective (Rel.map G.esc n) := by
  let W : Window G.A (inclusion G.U) :=
    ⟨G.U,Homeomorph.refl _,fun _ ↦ rfl,G.a_open,fun x ↦ by
      rw [G.u_open.interior_eq]
      exact G.cover x⟩
  exact equip _ (W.excise n)

theorem turn (c : J → Mu m) (x : M.V k) :
    Rel.map G.jump k (M.act k c x) = Rel.map (G.preserves c) k (Rel.map G.jump k x) := by
  have h : Set.MapsTo ((G.move c).comp G.j) (M.full univ) G.A :=
    (G.preserves c).comp G.jump
  rw [Family.act,Rel.map_comp (M.on_full univ c) G.jump h (ContinuousMap.ext fun x ↦ (G.projects c x).symm),
    Rel.map_comp G.jump (G.preserves c) h rfl]

theorem scalar (a : Mu m) (x : M.V k) :
    Rel.map G.jump k (M.act k (shift J a) x) = Rel.map G.jump k x :=
  Rel.map_comp _ _ _ (ContinuousMap.ext fun x ↦ congrArg Subtype.val (G.deck.deck a x).symm) x

theorem degree (y : Relative G.A k) : ∃ x, Rel.map G.jump k x = m • y := by
  obtain ⟨z,rfl⟩ := (G.window k).2 y
  refine ⟨G.deck.pull (B:=part G.U G.A) (fun x ↦ (G.matchA x).mp) k z,?_⟩
  rw [G.factors,G.deck.map_pull,map_nsmul]

theorem orbit (x : M.V k) (hx : Rel.map G.jump k x = 0) :
    (∑ a : Mu m, M.act k (shift J a) x) = 0 := by
  rw [G.factors] at hx
  have e : Rel.map G.via k x = 0 := (G.window k).1 (hx.trans (map_zero _).symm)
  have t := G.deck.pull_map (fun x ↦ (G.matchA x).mp) G.via
    (fun a ↦ M.on_full univ (shift J a)) x
  rw [e,map_zero] at t
  exact t.symm

end Geometry

end BUFM.Singular.Central.Join
end


end


-- RedFComparison
section


/-! # The geometric criterion for an equivariant comparison -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} [Fintype J]
    {k : ℕ} {M : Family m J X} {P : Type w} [TopologicalSpace P]
    {Y : Type z} [TopologicalSpace Y] {g : (J → Mu m) → C(Y,Y)}
open Rel

namespace Geometry
variable (G : Geometry M P g)

def edge (n : ℕ) : Relative G.A (n+1) →+ H Y n :=
  (push n G.retract).comp (deltaB G.A n)

include G

theorem push_section (x : H Y k) :
    push k G.retract (push k G.sectionMap x) = x := by
  rw [←push_comp,show G.retract.comp G.sectionMap = ContinuousMap.id _ from
    ContinuousMap.ext G.left,push_id]

theorem push_retract (x : H G.A k) :
    push k G.sectionMap (push k G.retract x) = x := by
  rw [←push_comp,push_homotopic G.right,push_id]

theorem onto (hp : ∀ z : H P k, z = 0) : Function.Surjective (G.edge k) := by
  intro x
  obtain ⟨z,hz⟩ := delta_onto hp (push k G.sectionMap x)
  exact ⟨z,by rw [edge,AddMonoidHom.comp_apply,hz,G.push_section]⟩

theorem equiv (c : J → Mu m) (x : Relative G.A (k+1)) :
    G.edge k (Rel.map (G.preserves c) (k+1) x) = push k (g c) (G.edge k x) := by
  have e : G.retract.comp (restrictTo (G.preserves c)) = (g c).comp G.retract :=
    ContinuousMap.ext (G.intertwine c)
  simp only [edge,AddMonoidHom.comp_apply,←delta_natural,←push_comp,e]

theorem fixed (c : J → Mu m) (x : Relative G.A (k+1)) (hx : G.edge k x = 0) :
    Rel.map (G.preserves c) (k+1) x = x := by
  refine ambient_fixed _ (fun z ↦ (push_homotopic (G.homotopy c) z).trans (push_id _)) ?_
  rw [←G.push_retract (deltaB _ _ x)]
  change push _ _ (G.edge k x) = _
  rw [hx,map_zero]

def passage (hp : ∀ z : H P k, z = 0) :
    Passage M (k+1) (Relative G.A (k+1)) (fun c ↦ push k (g c)) where
  q := Rel.map G.jump (k+1)
  b := G.edge k
  scalar := G.scalar
  degree := G.degree
  orbit := G.orbit
  onto := G.onto hp
  natural c x := by rw [G.turn,G.equiv]
  fixed c x hx := by rw [G.turn,G.fixed c _ hx]

open Integral.WithValues Integral.WithValues.ComplexCoefficients
attribute [local instance] Integral.WithValues.ComplexCoefficients.coefficients

theorem comparison {d : ℕ} (hp : ∀ z : H P k, z = 0)
    (C : Cells M d) (ho : Odd m) (hc : 1 < Fintype.card J)
    (hd : k + Fintype.card J = d) :
    ∃ e : Coh ℂ Y k ≃ₗ[ℂ] topCycles m J,
      ∀ c x, e (pull _ (g c) x) = action c (e x) := by
  obtain ⟨R⟩ := C.generators (S:=univ) ho (by rw [card_univ]; omega) (Nat.succ_pos k)
    (by rw [card_univ]; omega)
  exact ⟨R.iso (G.passage hp) hc,R.intertwine (G.passage hp) hc⟩

end Geometry

end BUFM.Singular.Central.Join
end


end


-- RedFZeroPoint
section





/-! # Positive homology of a point and the two endpoints -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel

theorem no_support {c : Chain X n} (ha : ∀ x, x ∉ A) (hc : c ∈ supported A n) : c = 0 := by
  obtain ⟨a,rfl⟩ := hc
  have z : a = 0 := by
    induction a using FreeAbelianGroup.induction_on with
    | C0 => rfl
    | C1 s => exact False.elim (ha _ (s (centre n)).prop)
    | Cn _ h => rw [h,neg_zero]
    | Cp _ _ h k => rw [h,k,zero_add]
  rw [z,map_zero]

theorem push_const (x : X) (z : H X n) : push n (ContinuousMap.const X x) z = 0 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) z
  exact (point_zero x _).mp (trivial_support (support_image (A:=Set.univ)
    (show a.val ∈ supported Set.univ (n+1) from
      (buildAny (fun _ ↦ True) (fun _ ↦ trivial) a.val).inside (AddMonoidHom.id _) _
        fun s _ ↦ support_of fun _ ↦ Set.mem_univ _)
    _ (fun _ _ ↦ rfl)))

theorem contract_zero {x : X} (h : (ContinuousMap.id X).Homotopic (ContinuousMap.const X x))
    (z : H X n) : z = 0 :=
  (push_id z).symm.trans ((push_homotopic h z).trans (push_const _ _))

theorem sub_zero (x : X) (h : ∀ y, y = x) (ha : ∀ y, y ∉ A) (z : Relative A n) : z = 0 := by
  have e : ContinuousMap.id X = ContinuousMap.const X x := ContinuousMap.ext h
  obtain ⟨c,hc,rfl⟩ := rep z
  let a : cycles X n := ⟨c,no_support ha hc⟩
  have hz : cl n a = 0 := contract_zero (x:=x) (by rw [← e]) _
  exact (congrArg (Pair.restrict A n) hz).trans (map_zero _)

end Rel

namespace Disk
open Cell.Horn Rel
variable {n k : ℕ}

theorem endpoints (z : Relative (rest 0) k) : z = 0 := by
  let E := (rest 0)ᶜ
  let u : E := ⟨front 0 (centre 0),front_out _⟩
  let W : Window (rest 0) (inclusion E) :=
    ⟨E,Homeomorph.refl _,fun _ ↦ rfl,clopen_rest.2,fun x ↦ by
      rw [show interior E = E from clopen_rest.1.isOpen_compl.interior_eq]
      exact Classical.em _⟩
  obtain ⟨x,rfl⟩ := (equip (W.excise k).respects (W.excise k)).2 z
  have h := sub_zero u (fun y ↦ Subtype.ext (only_front y.val y.prop _))
    (fun y e ↦ y.prop e) x
  rw [h,map_zero]

end Disk

end BUFM.Singular.Central.Join
end


end


-- RedFUpper
section


/-! # Vanishing above the dimension of a simplex and integral top class -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Disk
open Cell.Horn Rel Pair.Coordinate Slice QuotientCell
variable {n k : ℕ}

theorem upper (h : n < k) (z : Relative (rim n) k) : z = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨y,rfl⟩ := res_exact (sub_rim 0) z (endpoints _)
      rw [vanishing (fun _ hc ↦ (toHorn 0).null_pos hc) y,map_zero]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have t : edge (horn (n+1)) (rim (n+1)) k z = 0 := by
        obtain ⟨r,hr⟩ := threshold (n+2)
        obtain ⟨w,hw⟩ := (equip ((reduce hr).compares k).respects ((reduce hr).compares k)).2
          (edge (horn (n+1)) (rim (n+1)) k z)
        exact hw.symm.trans (by rw [ih (by omega) w,map_zero])
      obtain ⟨y,rfl⟩ := res_exact (sub_rim _) z t
      rw [vanishing (fun _ hc ↦ (toHorn _).null_pos hc) y,map_zero]

theorem top (n : ℕ) : Nonempty (Relative (rim n) n ≃+ ℤ) := by
  let a := simplex_class n
  obtain ⟨e,_⟩ := integral_iso (box a.1) (by
    intro z
    obtain ⟨c,hc,rfl⟩ := rep z
    obtain ⟨k,hk,hu⟩ := a.2 _ hc
    have eq (j : ℤ) : box hc = j • box a.1 ↔ c - j • topCell (n+1) ∈ nulls (rim n) (n+1) := by
      rw [box,box,←map_zsmul,←sub_eq_zero,←map_sub,Compares.proj_zero]
      rfl
    exact ⟨k,(eq k).mpr hk,fun j hj ↦ hu j ((eq j).mp hj)⟩)
  exact ⟨e.symm⟩

end Disk

end BUFM.Singular.Central.Join
end


end
