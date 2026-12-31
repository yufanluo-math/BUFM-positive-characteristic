import CoreBatch00664
import CoreBatch00642
import CircuitTrip
import CoreBatch00667
import OpenFamily
import CoreBatch00668
import CoreBatch00676
import CoreBatch00672
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


-- RadialAccess
section




/-! # Access from the origin along a radius of a star domain -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
open BUFM.Transport.Hypersurface
variable [NeZero m] (hc : Fintype.card J = m)

local notation "π₀" => parameter t m J
variable {d : B} (ht : Continuous t)

open scoped unitInterval
include hc in
theorem send_self (x : Variety t m J) (h : Edge m (t (π₀ x)) (t (π₀ x))) :
    send hc (π₀ x) x = x := by
  obtain ⟨q,rfl⟩ := (quotient t m J).surjective x
  rw [send_point hc q h]
  apply congrArg point
  have e : t q.val.1 ^ m ≠ 1 := by
    have w := h 0 ⟨le_rfl,zero_le_one⟩
    change travel (t q.val.1 - t q.val.1) (t q.val.1) 0 ^ m ≠ 1 at w
    simpa [travel] using w
  exact Subtype.ext (Prod.ext rfl (relay_refl hc e q.property.1))

variable [T1Space B] {U : Set B}

include ht hc in
theorem along_curve (a : Path b d) (e : ∀ s, Edge m (t b) (t (a s))) :
    Continuous fun x : I × Over π₀ b ↦ send hc (a x.1) x.2.val := by
  apply (slice_quotient (t:=t) (m:=m) (J:=J) (b:=b)).continuous_lift_prod_right
  refine send_continuous hc ht continuous_snd.subtype_val (a.continuous.comp continuous_fst) ?_
  intro x
  rw [show x.2.val.val.1 = b from x.2.prop]
  exact e _

variable {X : Type w} [TopologicalSpace X]

def access (hc : Fintype.card J = m) (ht : Continuous t)
    (θ : X ≃ₜ Over π₀ b) (a : Path b d) (ha : ∀ s, a s ∈ U)
    (e : ∀ s, Edge m (t b) (t (a s))) (ed : Edge m (t b) (t d)) :
    Passage π₀ U (locate θ) (locate (θ.trans (fibreAlong hc ht ed))) where
  path := a
  inside := ha
  move := ⟨fun z ↦ send hc (a z.1) (θ z.2).val,
    (along_curve hc ht a e).comp (continuous_fst.prodMk (θ.continuous.comp continuous_snd))⟩
  above s x := send_parameter hc _ (by
    rw [show π₀ (θ x).val = b from (θ x).prop]
    exact e _)
  beginAt x := by
    have hb : π₀ (θ x).val = b := (θ x).prop
    change send hc (a 0) (θ x).val = (θ x).val
    have u : Edge m (t (π₀ (θ x).val)) (t (π₀ (θ x).val)) := by
      rw [hb]
      simpa only [a.source] using e 0
    have v := send_self hc _ u
    rw [hb] at v
    rw [a.source]
    exact v
  endAt x := by
    change send hc (a 1) (θ x).val = send hc d (θ x).val
    rw [a.target]


end Pencil
end BUFM.Singular
end

end


-- StarAccess
section



/-! # The access homeomorphism at a point of the central star -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
open BUFM.Transport.Hypersurface
variable [NeZero m] (hc : Fintype.card J = m)

open scoped unitInterval
namespace Stars
variable {S A : Set ℂ} {x y : S}
    (hr : ∀ z ∈ S, z ^ m ≠ (1:ℂ)) (ha : A ⊆ S)
    (h₀ : x.val = 0) (hs : StarConvex ℝ 0 A) (hy : y.val ∈ A)

omit [NeZero m] in
include hs hy in
theorem radial_mem (s : I) : s.val • y.val ∈ A := by
  simpa only [smul_zero,zero_add] using hs hy (sub_nonneg.mpr s.prop.2) s.prop.1 (sub_add_cancel _ _)

def radiusPath (h₀ : x.val = 0) (ha : A ⊆ S) (hs : StarConvex ℝ 0 A)
    (hy : y.val ∈ A) : Path x y where
  toFun s := ⟨s.val • y.val,ha (radial_mem hs hy s)⟩
  continuous_toFun := (continuous_subtype_val.smul continuous_const).subtype_mk _
  source' := Subtype.ext (by simp [h₀])
  target' := Subtype.ext (by simp)

omit [NeZero m] in
include hr ha h₀ hs hy in
theorem spoke_edge : Edge m x.val y.val := by
  rw [h₀]
  exact edge hr ha hs hy

local notation "pS" => parameter (Subtype.val : S → ℂ) m J
variable {X : Type w} [TopologicalSpace X]

def atRadius (hc : Fintype.card J = m) (hr : ∀ z ∈ S, z ^ m ≠ (1:ℂ)) (ha : A ⊆ S)
    (h₀ : x.val = 0) (hs : StarConvex ℝ 0 A) (hy : y.val ∈ A)
    (θ : X ≃ₜ Over pS x) : X ≃ₜ Over pS y :=
  θ.trans (fibreAlong hc continuous_subtype_val (spoke_edge hr ha h₀ hs hy))

def alongRadius (hc : Fintype.card J = m) (hr : ∀ z ∈ S, z ^ m ≠ (1:ℂ)) (ha : A ⊆ S)
    (h₀ : x.val = 0) (hs : StarConvex ℝ 0 A) (hy : y.val ∈ A)
    (θ : X ≃ₜ Over pS x) : Passage pS (Subtype.val ⁻¹' A) (locate θ)
    (locate (atRadius hc hr ha h₀ hs hy θ)) :=
  access hc continuous_subtype_val θ (radiusPath h₀ ha hs hy)
    (fun s ↦ radial_mem hs hy s)
    (fun s ↦ spoke_edge hr ha h₀ hs (y:=radiusPath h₀ ha hs hy s) (radial_mem hs hy s))
    (spoke_edge hr ha h₀ hs hy)

end Stars

end Pencil
end BUFM.Singular
end

end


-- NaturalTransport
section





/-! # Transport to a regular fibre respects diagonal symmetries and permutations -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
open BUFM.Transport.Hypersurface
variable [NeZero m] (hc : Fintype.card J = m)
variable (c : Root m J) (s : Equiv.Perm J) (h : ∏ i, c.val i = 1)

def actRaw (c : Root m J) (s : Equiv.Perm J) (h : ∏ i, c.val i = 1) (q : Raw t m J) :
    Raw t m J := by
  refine ⟨(q.val.1,monomial c s q.val.2),monomial_ne c s q.property.1,?_⟩
  simp only [monomial,mul_pow,c.property,one_mul,Finset.prod_mul_distrib,h]
  rw [Equiv.sum_comp s (fun j ↦ q.val.2 j ^ m), Equiv.prod_comp s q.val.2]
  exact q.property.2

omit [TopologicalSpace B] in
theorem act_respects (q y : Raw t m J) (e : similar q y) :
    point (actRaw c s h q) = point (actRaw c s h y) := by
  obtain ⟨e,a,ha,he⟩ := e
  refine Quotient.sound ⟨e,a,ha,fun i ↦ ?_⟩
  change c.val i * y.val.2 (s i) = a * (c.val i * q.val.2 (s i))
  rw [he,mul_left_comm]

def act (t : B → ℂ) (c : Root m J) (s : Equiv.Perm J) (h : ∏ i, c.val i = 1) :
    C(Variety t m J,Variety t m J) where
  toFun := Quotient.lift (fun q ↦ point (actRaw c s h q)) (act_respects c s h)
  continuous_toFun := by
    apply (quotient t m J).continuous_iff.mpr
    refine (quotient t m J).continuous.comp (show Continuous (actRaw (t:=t) c s h) from ?_)
    apply Continuous.subtype_mk
    refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
    exact continuous_pi (fun i ↦ continuous_const.mul
      ((continuous_apply (s i)).comp (continuous_snd.comp continuous_subtype_val)))

theorem act_parameter (x : Variety t m J) :
    parameter t m J (act t c s h x) = parameter t m J x :=
  Quotient.inductionOn x fun _ ↦ rfl

theorem act_send {a : B} (x : Variety t m J)
    (g : Edge m (t (parameter t m J x)) (t a)) :
    act t c s h (send hc a x) = send hc a (act t c s h x) := by
  obtain ⟨q,rfl⟩ := (quotient t m J).surjective x
  rw [send_point hc q g]
  change point (actRaw c s h (carry hc q a g)) = send hc a (point (actRaw c s h q))
  rw [send_point hc (actRaw c s h q) g]
  exact congrArg point (Subtype.ext (Prod.ext rfl (symmetric_relay c s h hc g q.property.1 (raw_form q)).symm))

variable {S : Set ℂ}

theorem act_extend (x : subfamily S m J) : act id c s h (extend S m J x) =
    extend S m J (act (Subtype.val : S → ℂ) c s h x) :=
  Quotient.inductionOn x fun _ ↦ rfl

omit [NeZero m] in
theorem extend_injective : Function.Injective (extend S m J) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (quotient _ m J).surjective x
  obtain ⟨y,rfl⟩ := (quotient _ m J).surjective y
  have u : similar (extendRaw x) (extendRaw y) := Quotient.exact e
  exact Quotient.sound ⟨Subtype.ext u.1,u.2⟩

theorem centre_natural [T1Space B] (h₀ : t b = 0) (x : Fibre m J) :
    act t c s h (centralFibre h₀ x).val =
      (centralFibre h₀ (auto c s x)).val := by
  refine Quot.inductionOn x (fun q ↦ ?_)
  change act t c s h (centralFibre h₀ (line q)).val =
    (centralFibre h₀ (transform c s (line q))).val
  rw [transform_line,centre_line,centre_line]
  change point (actRaw c s h (central h₀ q)) = point (central h₀ (rep c s q))
  exact congrArg point (Subtype.ext (Prod.ext rfl (funext fun i ↦ rfl)))


end Pencil
end BUFM.Singular
end

end


-- DiagonalAction
section


/-! # Diagonal coordinate changes of the full projective pencil -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
open BUFM.Transport.Hypersurface
variable [NeZero m] (hc : Fintype.card J = m)

variable (c : Root m J) (h : ∏ i, c.val i = 1)

def undo (c : Root m J) : Root m J :=
  ⟨fun i ↦ (c.val i)⁻¹,fun i ↦ by rw [inv_pow,c.property,inv_one]⟩

include h in
theorem undo_prod : ∏ i, (undo c).val i = 1 := by
  change ∏ i, (c.val i)⁻¹ = 1
  rw [Finset.prod_inv_distrib,h,inv_one]

def diagonalAction (t : B → ℂ) (c : Root m J) (h : ∏ i, c.val i = 1) :
    Variety t m J ≃ₜ Variety t m J where
  toFun := act t c (Equiv.refl _) h
  invFun := act t (undo c) (Equiv.refl _) (undo_prod c h)
  left_inv := by
    intro x
    obtain ⟨q,rfl⟩ := (quotient t m J).surjective x
    change point (actRaw (undo c) (Equiv.refl _) (undo_prod c h) (actRaw c (Equiv.refl _) h q)) = point q
    apply congrArg point
    refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
    exact inv_mul_cancel_left₀ (c.nonzero j) _
  right_inv := by
    intro x
    obtain ⟨q,rfl⟩ := (quotient t m J).surjective x
    change point (actRaw c (Equiv.refl _) h (actRaw (undo c) (Equiv.refl _) (undo_prod c h) q)) = point q
    apply congrArg point
    refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
    exact mul_inv_cancel_left₀ (c.nonzero j) _
  continuous_toFun := (act _ _ _ _).continuous
  continuous_invFun := (act _ _ _ _).continuous


end Pencil
end BUFM.Singular
end

end


-- PencilAdvance
section




/-! # Short horizontal paths on the projective pencil -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
open BUFM.Transport.Hypersurface
variable [NeZero m] (hc : Fintype.card J = m)
variable {w : ℂ}

def feasible (hc : Fintype.card J = m) (w : ℂ) : Variety id m J → Prop :=
  Quotient.lift (fun q ↦ Short m q.val.1 w q.val.2) (by
    intro q y e
    apply propext
    suffices ∀ r s : Raw id m J, similar r s → Short m r.val.1 w r.val.2 →
        Short m s.val.1 w s.val.2 from
      ⟨this q y e,this y q ((scaling id m J).symm e)⟩
    rintro r s ⟨f,c,hn,k⟩ h
    rw [← f,show s.val.2 = c • r.val.2 from funext k]
    exact (h.scaled hc hn).1)

def allowed (hc : Fintype.card J = m) : Set (ℂ × Variety id m J) :=
  {p | feasible hc p.1 p.2}

theorem allowed_open : IsOpen (allowed hc) := by
  apply (IsOpenQuotientMap.id.prodMap (open_point hc id)).isQuotientMap.isOpen_preimage.mp
  let f : ℂ × Raw id m J → ℂ × ℂ × (J → ℂ) := fun p ↦
    (p.2.val.1,p.1,p.2.val.2)
  have hf : Continuous f := continuous_snd.subtype_val.fst.prodMk
    (continuous_fst.prodMk continuous_snd.subtype_val.snd)
  exact (short_open m J).preimage hf

theorem feasible_self (q : Raw id m J) (hg : partials m q.val.1 q.val.2 ≠ 0) :
    feasible hc q.val.1 (point q) := (short_self hg q.property.1).1

def advance (q : Raw id m J) (w : ℂ) (h : Short m q.val.1 w q.val.2) : Raw id m J :=
  let e := h.values (raw_form q)
  ⟨(w,relay m q.val.1 w q.val.2),e.2,sub_eq_zero.mp e.1⟩

def localSend (hc : Fintype.card J = m) (w : ℂ) : Variety id m J → Variety id m J :=
  Quotient.lift (fun q ↦ if h : feasible hc w (point q) then point (advance q w h) else point q)
    (by
      intro q y e
      have f : point q = point y := Quotient.sound e
      dsimp only
      by_cases h : feasible hc w (point q)
      · have h' : feasible hc w (point y) := f ▸ h
        rw [dif_pos h,dif_pos h']
        obtain ⟨he,c,hn,k⟩ : similar q y := e
        apply Quotient.sound
        refine show similar (advance q w h) (advance y w h') from ⟨rfl,c,hn,fun i ↦ ?_⟩
        change relay m y.val.1 w y.val.2 i = c * relay m q.val.1 w q.val.2 i
        rw [← he,show y.val.2 = c • q.val.2 from funext k]
        exact congrFun (Short.scaled hc h hn).2 i
      · have h' : ¬ feasible hc w (point y) := f ▸ h
        rw [dif_neg h,dif_neg h']
        exact f)

theorem localSend_point (q : Raw id m J) (h : Short m q.val.1 w q.val.2) :
    localSend hc w (point q) = point (advance q w h) := dif_pos h

theorem localSend_over (x : Variety id m J) (h : feasible hc w x) :
    parameter id m J (localSend hc w x) = w := by
  obtain ⟨q,rfl⟩ := (quotient id m J).surjective x
  rw [localSend_point hc q h]
  rfl

theorem localSend_self (x : Variety id m J) (h : feasible hc (parameter id m J x) x) :
    localSend hc (parameter id m J x) x = x := by
  obtain ⟨q,rfl⟩ := (quotient id m J).surjective x
  have hg : partials m q.val.1 q.val.2 ≠ 0 := by
    obtain ⟨g,r,k⟩ := (show Short m q.val.1 q.val.1 q.val.2 from h)
    have H := k (show (0:ℝ) ∈ BUFM.Transport.times from ⟨le_rfl,zero_le_one⟩)
    rw [r.init] at H
    exact H.2
  rw [localSend_point hc q h]
  exact congrArg point (Subtype.ext (Prod.ext rfl (short_self hg q.property.1).2))


end Pencil
end BUFM.Singular
end

end


-- ContinuousAdvance
section


/-! # Continuity of the partial transport -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
open BUFM.Transport.Hypersurface
variable [NeZero m] (hc : Fintype.card J = m)
variable {w : ℂ}

theorem localSend_continuous :
    ContinuousOn (fun p : ℂ × Variety id m J ↦ localSend hc p.1 p.2) (allowed hc) := by
  rw [continuousOn_iff_continuous_restrict]
  let F := Prod.map (id : ℂ → ℂ) (point (m:=m) (J:=J) (t:=id))
  have hF : IsQuotientMap F :=
    (IsOpenQuotientMap.id.prodMap (open_point hc id)).isQuotientMap
  apply (hF.restrictPreimage_isOpen (allowed_open hc)).continuous_iff.mpr
  let A := ↥(F ⁻¹' allowed hc)
  let g : A → Raw id m J := fun x ↦ x.val.2
  let f : A → ℂ := fun x ↦ x.val.1
  have hg : Continuous g := continuous_subtype_val.snd
  have hf : Continuous f := continuous_subtype_val.fst
  have he : ∀ x : A, Short m (g x).val.1 (f x) (g x).val.2 := fun x ↦ x.property
  change Continuous (fun x : A ↦ localSend hc (f x) (point (g x)))
  simp only [localSend_point hc _ (he _)]
  apply (quotient id m J).continuous.comp (f:=fun x : A ↦ advance (g x) (f x) (he x))
  apply Continuous.subtype_mk
  apply hf.prodMk
  let k := fun x : A ↦ ((g x).val.1,f x,(g x).val.2)
  have hk : Continuous k := hg.subtype_val.fst.prodMk (hf.prodMk hg.subtype_val.snd)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  exact (he x).continuous.comp (f:=k) (hk.continuousAt (x:=x))


end Pencil
end BUFM.Singular
end

end


-- SeparatedPencil
section


/-! # Separation by homogeneous two by two minors -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}

omit [TopologicalSpace B] in
theorem same_point (q y : Raw t m J) : point q = point y ↔
    q.val.1 = y.val.1 ∧ ∀ i j, y.val.2 j * q.val.2 i = y.val.2 i * q.val.2 j := by
  constructor
  · intro h
    obtain ⟨e,c,_,f⟩ : similar q y := Quotient.exact h
    exact ⟨e,fun i j ↦ by rw [f i,f j];ring⟩
  rintro ⟨e,h⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp q.property.1
  have hi' : q.val.2 i ≠ 0 := hi
  have hy : y.val.2 i ≠ 0 := by
    intro hn
    apply y.property.1
    ext1 j
    exact (mul_eq_zero.mp ((h i j).trans (by rw [hn,zero_mul]))).resolve_right hi'
  apply Quotient.sound
  refine show similar q y from ⟨e,y.val.2 i / q.val.2 i,div_ne_zero hy hi',fun j ↦ ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hi']
  exact h i j

theorem separated [T2Space B] (hc : Fintype.card J = m) : T2Space (Variety t m J) := by
  apply t2_iff_isClosed_diagonal.mpr
  have hp := open_point hc t
  rw [← (hp.prodMap hp).isQuotientMap.isClosed_preimage]
  change IsClosed {q : Raw t m J × Raw t m J | point q.1 = point q.2}
  simp_rw [same_point,setOf_and,setOf_forall]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop))


end Pencil
end BUFM.Singular
end

end


-- ProperPencil
section


/-! # Compactness over compact parameter sets -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}

open Metric
theorem compact_over (hc : Fintype.card J = m) {K : Set ℂ} (hk : IsCompact K) :
    IsCompact (parameter id m J ⁻¹' K) := by
  let V := {q : Raw id m J | q.val.1 ∈ K ∧ ‖q.val.2‖ = 1}
  have hV : IsCompact V := by
    rw [Subtype.isCompact_iff]
    let S := {q : ℂ × (J → ℂ) |
      (∑ j, q.2 j ^ m) = (m:ℂ) * q.1 * ∏ j, q.2 j}
    have hs : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
    have e : Subtype.val '' V = (K ×ˢ sphere (0:J → ℂ) 1) ∩ S := by
      ext q
      constructor
      · rintro ⟨x,⟨hx,h⟩,rfl⟩
        exact ⟨⟨hx,by rw [mem_sphere,dist_zero_right];exact h⟩,x.property.2⟩
      rintro ⟨⟨hx,h⟩,he⟩
      rw [mem_sphere, dist_zero_right] at h
      have hn : q.2 ≠ 0 := by intro e;rw [e,norm_zero] at h;exact zero_ne_one h
      exact ⟨⟨q,hn,he⟩,⟨hx,h⟩,rfl⟩
    rw [e]
    exact (hk.prod (isCompact_sphere _ _)).inter_right hs
  have e : point '' V = parameter id m J ⁻¹' K := by
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩; exact h.1
    obtain ⟨x,rfl⟩ := (quotient id m J).surjective y
    intro h
    have hn := norm_pos_iff.mpr x.property.1
    have hc' : (↑‖x.val.2‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
    refine ⟨rescale hc hc' x,⟨h,?_⟩,point_rescale hc hc' x⟩
    change ‖(↑‖x.val.2‖ : ℂ)⁻¹ • x.val.2‖ = 1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  rw [←e]
  exact hV.image (quotient id m J).continuous


end Pencil
end BUFM.Singular
end

end


-- UniformAdvance
section



/-! # Uniform horizontal transport outside any neighbourhood of the nodes -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
open BUFM.Transport.Hypersurface
variable [NeZero m] (hc : Fintype.card J = m)
variable {w : ℂ}

open Metric
def CoversCritical (m : ℕ) (J : Type v) [Fintype J] (W : Set (Variety id m J)) : Prop :=
  ∀ q : Raw id m J, q.val.1 = 1 → partials m q.val.1 q.val.2 = 0 → point q ∈ W

def SmallEnough (hc : Fintype.card J = m) (W : Set (Variety id m J)) (ε : ℝ) : Prop :=
  ∀ y ∉ W, ‖parameter id m J y - 1‖ ≤ ε → ∀ w : ℂ, ‖w - 1‖ ≤ ε → feasible hc w y

theorem uniform_advance {W : Set (Variety id m J)} (hW : IsOpen W)
    (hn : CoversCritical m J W) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), SmallEnough hc W ε := by
  let K := closedBall (1:ℂ) 1
  let S := K ×ˢ ((parameter id m J ⁻¹' K) ∩ Wᶜ)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hs : IsCompact S := hk.prod ((compact_over hc hk).inter_right hW.isClosed_compl)
  let p : ℂ × Variety id m J → ℂ × ℂ := fun x ↦ (x.1,parameter id m J x.2)
  have hp : Continuous p := continuous_fst.prodMk (continuous_parameter.comp continuous_snd)
  let D := p '' (S ∩ (allowed hc)ᶜ)
  have hd : IsClosed D := ((hs.inter_right (allowed_open hc).isClosed_compl).image hp).isClosed
  have h₀ : ((1:ℂ), (1:ℂ)) ∈ Dᶜ := by
    rintro ⟨⟨w,y⟩,⟨⟨_,_,ho⟩,hnf⟩,e⟩
    obtain ⟨q,rfl⟩ := (quotient id m J).surjective y
    have e₁ : w = 1 := congrArg Prod.fst e
    have e₂ : q.val.1 = 1 := congrArg Prod.snd e
    apply hnf
    change feasible hc w (point q)
    rw [e₁,←e₂]
    exact feasible_self hc q (fun h ↦ ho (hn q e₂ h))
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hd.isOpen_compl.mem_nhds h₀)
  have hsmall : ∀ᶠ ε in 𝓝 (0:ℝ), ε < min 1 r := gt_mem_nhds (lt_min zero_lt_one hr)
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds] with ε hε
  intro y hy hp' w hw
  have hw' : dist w 1 ≤ ε := by rwa [dist_eq_norm]
  have hy' : dist (parameter id m J y) 1 ≤ ε := by rwa [dist_eq_norm]
  have e := (lt_min_iff.mp hε)
  have h₁ : p (w,y) ∈ closedBall ((1:ℂ),(1:ℂ)) r :=
    max_le (hw'.trans e.2.le) (hy'.trans e.2.le)
  by_contra h
  exact hr' h₁ ⟨(w,y),⟨⟨hw'.trans e.1.le,hy'.trans e.1.le,hy⟩,h⟩,rfl⟩


end Pencil
end BUFM.Singular
end

end


-- AffineTorus
section



/-! # The dense torus in affine coordinates of the projective pencil -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] (o : J)

abbrev Off (o : J) := {j : J // j ≠ o}

def insertAt (o : J) (u : Off o → ℂ) (j : J) :=
  if h : j = o then 1 else u ⟨j,h⟩

theorem anchor (u : Off o → ℂ) : insertAt o u o = 1 := dif_pos rfl

theorem entry (u : Off o → ℂ) (j : Off o) : insertAt o u j.val = u j := dif_neg j.prop

theorem insert_ne (u : Off o → ℂ) : insertAt o u ≠ 0 := by
  intro h
  exact one_ne_zero ((anchor o u).symm.trans (congrFun h o))

theorem total_power (m : ℕ) (u : Off o → ℂ) :
    ∑ j, insertAt o u j ^ m = 1 + ∑ j, (u j)^m := by
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ insertAt o u j ^ m) o,anchor,one_pow]
  simp only [entry]

theorem product (u : Off o → ℂ) : ∏ j, insertAt o u j = ∏ i, u i := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne (insertAt o u) o,anchor,one_mul]
  simp only [entry]

def torus (D : Type u) := {u : D → ℂ | ∀ i, u i ≠ 0}

theorem torus_open (D : Type u) [Fintype D] : IsOpen (torus D) := by
  simp only [torus,setOf_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun (continuous_apply _) continuous_const

theorem dense_chart {u : Off o → ℂ} (hu : u ∈ torus (Off o)) (a : ℂ) :
    (∑ j, insertAt o u j ^ m) = (m:ℂ) * a * ∏ j, insertAt o u j ↔ height m u = a := by
  have h : (m:ℂ) * ∏ i, u i ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))
      (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hu i))
  rw [total_power,product,height,div_eq_iff h,mul_comm (m:ℂ) a,mul_assoc]

def graph (m : ℕ) [NeZero m] (u : Off o → ℂ) (hu : u ∈ torus (Off o)) : Raw id m J :=
  ⟨(height m u,insertAt o u),insert_ne o u,(dense_chart o hu _).mpr rfl⟩

def affine (m : ℕ) [NeZero m] (u : Off o → ℂ) : Variety id m J :=
  if h : u ∈ torus (Off o) then point (graph o m u h)
  else point (graph o m (fun _ ↦ 1) (fun _ ↦ one_ne_zero))

theorem affine_on (m : ℕ) [NeZero m] {u : Off o → ℂ} (hu : u ∈ torus (Off o)) :
    affine o m u = point (graph o m u hu) := dif_pos hu

def ratios (q : Raw id m J) (i : Off o) : ℂ := q.val.2 i.val / q.val.2 o

theorem ratios_similar {q y : Raw id m J} (h : similar q y) : ratios o q = ratios o y := by
  obtain ⟨_,c,hn,e⟩ := h
  ext1 i
  rw [ratios,ratios,e,e,mul_div_mul_left _ _ hn]

theorem ratios_graph {u : Off o → ℂ} (hu : u ∈ torus (Off o)) :
    ratios o (graph o m u hu) = u := by
  ext1 i
  change insertAt o u i.val / insertAt o u o = _
  rw [anchor,entry,div_one]

theorem affine_inj (m : ℕ) [NeZero m] : InjOn (affine o m) (torus (Off o)) := by
  intro u hu v hv e
  rw [affine_on o m hu,affine_on o m hv] at e
  exact (ratios_graph (m:=m) o hu).symm.trans
    ((ratios_similar o (Quotient.exact e)).trans (ratios_graph o hv))


end BUFM.Singular.Pencil.LogChart
end

end


-- AffineTopology
section


/-! # The affine torus is an open subspace in the quotient topology -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] (o : J)

theorem insert_cont : Continuous (insertAt o) := by
  apply continuous_pi
  intro j
  by_cases he : j = o
  · simp only [he,anchor]
    exact continuous_const
  simp only [insertAt,dif_neg he]
  exact continuous_apply _

theorem height_cont (m : ℕ) [NeZero m] :
    ContinuousOn (height (D:=Off o) m) (torus (Off o)) := by
  unfold height
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  exact fun u hu ↦ mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))
    (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hu i))

theorem affine_cont (m : ℕ) [NeZero m] : ContinuousOn (affine o m) (torus (Off o)) := by
  rw [continuousOn_iff_continuous_restrict]
  let f : ↥(torus (Off o)) → Raw id m J := fun u ↦ graph o m u.val u.prop
  have hf : Continuous f :=
    ((continuousOn_iff_continuous_restrict.mp (height_cont o m)).prodMk
      ((insert_cont o).comp continuous_subtype_val)).subtype_mk _
  exact ((quotient id m J).continuous.comp hf).congr (fun x ↦ (affine_on o m x.prop).symm)

theorem according (hc : Fintype.card J = m) (q : Raw id m J) (ha : q.val.2 o ≠ 0)
    (hu : ratios o q ∈ torus (Off o)) : affine o m (ratios o q) = point q := by
  let y := rescale hc (inv_ne_zero ha) q
  have hy : insertAt o (ratios o q) = y.val.2 := by
    ext1 j
    change _ = (q.val.2 o)⁻¹ * q.val.2 j
    by_cases he : j = o
    · rw [he,anchor,inv_mul_cancel₀ ha]
    simp only [insertAt,dif_neg he,ratios,div_eq_inv_mul]
  have ht : height m (ratios o q) = y.val.1 :=
    (dense_chart o hu y.val.1).mp (by rw [hy];exact y.prop.2)
  rw [affine_on o m hu,← point_rescale hc (inv_ne_zero ha) q]
  exact congrArg point (Subtype.ext (Prod.ext ht hy))

theorem preimage (hc : Fintype.card J = m) {V : Set (Off o → ℂ)}
    (hV : V ⊆ torus (Off o)) :
    point ⁻¹' (affine o m '' V) = {q : Raw id m J | q.val.2 o ≠ 0 ∧ ratios o q ∈ V} := by
  ext q
  constructor
  · rintro ⟨u,hu,e⟩
    rw [affine_on o m (hV hu)] at e
    have f : similar (graph o m u (hV hu)) q := Quotient.exact e
    have h := ratios_similar o f
    rw [ratios_graph] at h
    refine ⟨?_,h ▸ hu⟩
    obtain ⟨_,c,hn,hc⟩ := f
    change q.val.2 o ≠ 0
    rw [hc]
    exact mul_ne_zero hn (by change insertAt o u o ≠ 0;rw [anchor];norm_num)
  exact fun h ↦ ⟨_,h.2,according o hc q h.1 (hV h.2)⟩

theorem affine_open (hc : Fintype.card J = m) {V : Set (Off o → ℂ)}
    (ho : IsOpen V) (hV : V ⊆ torus (Off o)) : IsOpen (affine o m '' V) := by
  rw [← (quotient id m J).isOpen_preimage,preimage o hc hV]
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨h,h'⟩
  have hf (i : J) : ContinuousAt (fun x : Raw id m J ↦ x.val.2 i) q :=
    ((continuous_apply i).comp continuous_subtype_val.snd).continuousAt
  have hg : ContinuousAt (ratios o (m:=m)) q :=
    continuousAt_pi.mpr (fun i ↦ (hf i.val).div (hf o) h)
  exact ((hf o).eventually_ne h).and (hg.eventually (ho.eventually_mem h'))


end BUFM.Singular.Pencil.LogChart
end

end


-- ExtendedStretch
section



/-! # Extension of the radial homotopy across the complement of the chart -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type v} [TopologicalSpace X] {U : Set X} {n : ℕ}
namespace NormalChart
open Tube
variable (P : NormalChart E U n)
open unitInterval

def coord (x : P.outside) (h : x.val ∈ U) : puncture E P.radius :=
  ⟨P.chart.symm ⟨x.val,h⟩,by
    apply (P.test _).mp
    change (P.chart (P.chart.symm ⟨x.val,h⟩)).val ∈ _
    rw [P.chart.apply_symm_apply]
    exact x.prop⟩

def point (z : puncture E P.radius) : P.outside :=
  ⟨P.into z.val,(P.test z.val).mpr z.prop⟩

theorem chart_point (x : P.outside) (h : x.val ∈ U) : P.point (P.coord x h) = x := by
  apply Subtype.ext
  change (P.chart (P.chart.symm ⟨x.val,h⟩)).val = x.val
  rw [P.chart.apply_symm_apply]

def expand (t : I) (x : P.outside) : P.outside :=
  if h : x.val ∈ U then P.point (stretch t (P.coord x h)) else x

theorem expand_zero (x : P.outside) : P.expand 0 x = x := by
  unfold expand
  split
  · rw [stretch_zero,P.chart_point]
  rfl

theorem expand_one (x : P.outside) : (P.expand 1 x).val ∉ interior U := by
  unfold expand
  split
  · exact P.edge _ (stretch_one _)
  exact fun h ↦ by rename_i hn; exact hn (interior_subset h)

theorem expand_constant (hP : P.ExactEdge) (t : I) (x : P.outside)
    (hx : x.val ∉ interior U) : P.expand t x = x := by
  unfold expand
  split
  · rename_i h
    rw [stretch_fixed t (P.coord x h) (hP ⟨x.val,h⟩ hx),P.chart_point]
  rfl

theorem expand_on : ContinuousOn (fun q : I × P.outside ↦ P.expand q.1 q.2)
    {q | q.2.val ∈ U} := by
  rw [continuousOn_iff_continuous_restrict]
  let S := {q : I × P.outside | q.2.val ∈ U}
  let j : S → U := fun q ↦ ⟨q.val.2.val,q.prop⟩
  have hj : Continuous j := continuous_subtype_val.snd.subtype_val.subtype_mk _
  have hc : Continuous (fun q : S ↦ P.coord q.val.2 q.prop) :=
    (P.chart.symm.continuous.comp hj).subtype_mk _
  have ht := continuous_stretch.comp (continuous_subtype_val.fst.prodMk hc)
  have he : Continuous P.point := (P.into.continuous.comp continuous_subtype_val).subtype_mk _
  refine (he.comp ht).congr (fun q ↦ ?_)
  change P.point (stretch q.val.1 (P.coord q.val.2 q.prop)) = P.expand q.val.1 q.val.2
  rw [expand,dif_pos (show q.val.2.val ∈ U from q.prop)]

end NormalChart

end Pair

end BUFM.Singular

end
end


-- IntegralMatrices
section


/-! # Matrices of actual maps on the marked integral homology -/

noncomputable section
namespace BUFM.Singular.Central
open Matrix Fermat
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 440000
universe u v w

variable {X : Type u} [TopologicalSpace X] {W : Type v} [Fintype W] [DecidableEq W]
  {d : ℕ} (B : (W → ℤ) ≃+ H X d)

def linear (f : C(X,X)) : (W → ℤ) →ₗ[ℤ] (W → ℤ) :=
  (B.symm.toAddMonoidHom.comp ((push d f).comp B.toAddMonoidHom)).toIntLinearMap

def matrix (f : C(X,X)) : Matrix W W ℤ :=
  LinearMap.toMatrix' (linear B f)

theorem matrix_apply (f : C(X,X)) (x : W → ℤ) :
    push d f (B x) = B (matrix B f *ᵥ x) := by
  rw [matrix,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  exact (B.apply_symm_apply _).symm

theorem matrix_id : matrix B (ContinuousMap.id X) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply B.injective
  rw [← matrix_apply,push_id,one_mulVec]

theorem matrix_comp (f g : C(X,X)) :
    matrix B (f.comp g) = matrix B f * matrix B g := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply B.injective
  rw [← matrix_apply,push_comp,matrix_apply B g,matrix_apply B f,mulVec_mulVec]

end BUFM.Singular.Central
end

end


-- HomologyDiagonal
section



/-! # The diagonal action on the Fermat homology -/

noncomputable section
namespace BUFM.Singular.Central
open Matrix Fermat
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 440000
universe u v w

open Pencil.Lattice
variable {J W : Type u} [Fintype J] [Fintype W] [DecidableEq W] {m : ℕ} [NeZero m]
  {R : Type w} [Field R] (B : (W → ℤ) ≃+ H (Fibre m J) (m-3))
  (j : R →+* ℂ)

def geometric (z : J → rootsOfUnity m R) : C(Fibre m J,Fibre m J) :=
  transform (diagonal j z) (Equiv.refl _)

theorem scalar_trivial (a : rootsOfUnity m R) :
    geometric (m:=m) (J:=J) j (fun _ ↦ a) = ContinuousMap.id _ := by
  ext x
  induction x using Quot.inductionOn with
  | _ x =>
    change line (rep (diagonal j (fun _ ↦ a)) (Equiv.refl _) x) = line x
    symm
    exact same (inv_ne_zero ((map_ne_zero_iff j j.injective).mpr a.val.ne_zero)) (fun _ ↦ rfl)

theorem diagonal_mul (z t : J → rootsOfUnity m R) :
    geometric j (z*t) = (geometric j z).comp (geometric j t) := by
  ext x
  symm
  refine diag_mul (c:=diagonal j z) (d:=diagonal j t) (e:=diagonal j (z*t))
    one_ne_zero (fun i ↦ ?_) x
  change (j (z i).val.val)⁻¹ * (j (t i).val.val)⁻¹ =
    1 * (j ((z i).val.val * (t i).val.val))⁻¹
  rw [map_mul,mul_inv,one_mul]

def diagonalAction : (J → rootsOfUnity m R) →* Matrix W W ℤ where
  toFun z := matrix B (geometric j z)
  map_one' := by
    change matrix B (geometric j (fun _ ↦ (1 : rootsOfUnity m R))) = 1
    rw [scalar_trivial,matrix_id]
  map_mul' z t := by rw [diagonal_mul,matrix_comp]

theorem constant_matrix (a : rootsOfUnity m R) :
    diagonalAction B j (fun _ ↦ a) = 1 := by
  change matrix B (geometric j (fun _ ↦ a)) = _
  rw [scalar_trivial,matrix_id]

end BUFM.Singular.Central
end

end


-- HomologyPermutations
section


/-! # Involutions on the integral Fermat homology -/

noncomputable section
namespace BUFM.Singular.Central
open Matrix Fermat
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 440000
universe u v w

open Pencil.Lattice
variable {J W : Type u} [Fintype J] [Fintype W] [DecidableEq W] {m : ℕ} [NeZero m]
  {R : Type w} [Field R] (B : (W → ℤ) ≃+ H (Fibre m J) (m-3))
  (j : R →+* ℂ)

def symmetryMap (m : ℕ) [NeZero m] (s : Equiv.Perm J) :
    C(Fibre m J,Fibre m J) := ⟨Fermat.perm m s,(Fermat.perm m s).continuous⟩

variable (s : Equiv.Perm J) (hs : ∀ i, s (s i) = i)
include hs in
theorem symmetry_sq (m : ℕ) [NeZero m] :
    (symmetryMap m s).comp (symmetryMap m s) = ContinuousMap.id _ := by
  ext x
  induction x using Quot.inductionOn with
  | _ x =>
    let b : Root m J := ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩
    change transform b s (transform b s (line x)) = line x
    rw [transform_line,transform_line]
    change line (rep b s (rep b s x)) = line x
    symm
    refine same (x:=x) (y:=rep b s (rep b s x)) one_ne_zero fun i ↦ ?_
    change 1 * (1 * coord x (s (s i))) = 1 * coord x i
    rw [hs,one_mul]

def reverseMatrix : Matrix W W ℤ := matrix B (symmetryMap m s)

include hs in
theorem reverseMatrix_involution : reverseMatrix B s * reverseMatrix B s = 1 := by
  rw [reverseMatrix,←matrix_comp,symmetry_sq s hs,matrix_id]

include hs in
theorem reverseMatrix_flip (z : J → rootsOfUnity m R) :
    diagonalAction B j z * reverseMatrix B s =
      reverseMatrix B s * diagonalAction B j (z ∘ s) := by
  change matrix B (geometric j z) * matrix B (symmetryMap m s) =
    matrix B (symmetryMap m s) * matrix B (geometric j (z ∘ s))
  rw [←matrix_comp,←matrix_comp]
  apply congrArg (matrix B)
  ext x
  symm
  refine Fermat.perm_diag (c:=diagonal j (z ∘ s)) (d:=diagonal j z) s (fun i ↦ ?_) x
  change (j (z (s (s i))).val.val)⁻¹ = (j (z i).val.val)⁻¹
  rw [hs]

end BUFM.Singular.Central
end

end


-- IntersectionMatrices
section




/-! # The integral matrix of a perfect alternating pairing -/

noncomputable section
namespace BUFM.Singular.Central
open Matrix Fermat
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 440000
universe u v w

open LinearMap (BilinForm)
variable {X : Type u} [TopologicalSpace X] {W : Type v} [Fintype W] [DecidableEq W]
  {d : ℕ} (B : (W → ℤ) ≃+ H X d)

structure Intersection (X : Type u) [TopologicalSpace X] (d : ℕ) where
  pair : BilinForm ℤ (H X d)
  skew : ∀ x y, pair x y = -pair y x
  perfect : ∀ f : H X d →ₗ[ℤ] ℤ, ∃ y, ∀ x, pair x y = f x

namespace Intersection
variable (P : Intersection X d)

def coordinates : BilinForm ℤ (W → ℤ) :=
  P.pair.comp B.toIntLinearEquiv.toLinearMap B.toIntLinearEquiv.toLinearMap

def gram : Matrix W W ℤ := (P.coordinates B).toMatrix'

theorem gram_pair (x y : W → ℤ) :
    (P.gram B).toBilin' x y = P.pair (B x) (B y) := by
  rw [gram,Matrix.toBilin'_toMatrix']
  rfl

theorem gram_skew : (P.gram B)ᵀ = -P.gram B := by
  ext i j
  rw [Matrix.transpose_apply,Matrix.neg_apply,gram,LinearMap.BilinForm.toMatrix'_apply,
    LinearMap.BilinForm.toMatrix'_apply]
  exact P.skew _ _

theorem gram_isUnit : IsUnit (P.gram B) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  let f : H X d →+ ℤ :=
    { toFun := fun x ↦ B.symm x ⬝ᵥ v
      map_zero' := by rw [map_zero,zero_dotProduct]
      map_add' := by intro x y; rw [map_add,add_dotProduct] }
  obtain ⟨y,hy⟩ := P.perfect f.toIntLinearMap
  refine ⟨B.symm y,?_⟩
  funext i
  have h := P.gram_pair B (Pi.single i 1) (B.symm y)
  rw [Matrix.toBilin'_apply',single_dotProduct,one_mul,B.apply_symm_apply,hy] at h
  rw [h]
  change B.symm (B (Pi.single i 1)) ⬝ᵥ v = v i
  rw [B.symm_apply_apply,single_dotProduct,one_mul]

def unitGram : GL W ℤ := (P.gram_isUnit B).unit

def Preserved (f : C(X,X)) : Prop :=
  ∀ x y, P.pair (push d f x) (push d f y) = P.pair x y

theorem gram_preserved (f : C(X,X)) (h : P.Preserved f) :
    (matrix B f)ᵀ * (P.gram B) * matrix B f = P.gram B := by
  rw [matrix,gram,← LinearMap.BilinForm.toMatrix'_comp]
  apply congrArg LinearMap.BilinForm.toMatrix'
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change P.pair (B (B.symm (push d f (B x)))) (B (B.symm (push d f (B y)))) =
      P.pair (B x) (B y)
  rw [B.apply_symm_apply,B.apply_symm_apply,h]

end Intersection

end BUFM.Singular.Central
end

end
