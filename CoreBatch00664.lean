import CoreBatch00621
import CoreBatch00642
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Convex.Star
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import CircuitReturn
import CoreBatch00638


-- ProjectivePencil
section



/-! # The projective total space and the map to the parameter -/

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

abbrev Raw (t : B → ℂ) (m : ℕ) (J : Type v) [Fintype J] :=
  {y : B × (J → ℂ) // y.2 ≠ 0 ∧ (∑ j, y.2 j ^ m) = (m:ℂ) * t y.1 * ∏ j, y.2 j}

def similar (x y : Raw t m J) : Prop :=
  x.val.1 = y.val.1 ∧ ∃ a : ℂ, a ≠ 0 ∧ ∀ j, y.val.2 j = a * x.val.2 j

def scaling (t : B → ℂ) (m : ℕ) (J : Type v) [Fintype J] : Setoid (Raw t m J) where
  r := similar
  iseqv := by
    constructor
    · intro x
      exact ⟨rfl,1,one_ne_zero,fun _ ↦ (one_mul _).symm⟩
    · rintro x y ⟨e,a,ha,h⟩
      refine ⟨e.symm,a⁻¹,inv_ne_zero ha,fun j ↦ ?_⟩
      rw [h,inv_mul_cancel_left₀ ha]
    · rintro x y z ⟨e,a,ha,h⟩ ⟨e',c,hc,h'⟩
      refine ⟨e.trans e',c*a,mul_ne_zero hc ha,fun j ↦ ?_⟩
      rw [h',h,mul_assoc]

abbrev Variety (t : B → ℂ) (m : ℕ) (J : Type v) [Fintype J] := Quotient (scaling t m J)

def point (x : Raw t m J) : Variety t m J := Quotient.mk _ x

theorem quotient (t : B → ℂ) (m : ℕ) (J : Type v) [Fintype J] :
    IsQuotientMap (point (t:=t) (m:=m) (J:=J)) := isQuotientMap_quotient_mk'

def parameter (t : B → ℂ) (m : ℕ) (J : Type v) [Fintype J] : Variety t m J → B :=
  Quotient.lift (fun x ↦ x.val.1) (fun _ _ h ↦ h.1)

theorem continuous_parameter : Continuous (parameter t m J) :=
  (quotient t m J).continuous_iff.mpr (continuous_fst.comp continuous_subtype_val)

theorem closed_restrict {A : Type*} {D : Type*} [TopologicalSpace A] [TopologicalSpace D]
    {f : A → D} (hf : IsQuotientMap f) {s : Set D} (hs : IsClosed s) :
    IsQuotientMap (s.restrictPreimage f) := by
  refine isQuotientMap_iff_isClosed.2 ⟨hf.surjective.restrictPreimage _, fun U ↦ ?_⟩
  rw [hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed, ← hf.isClosed_preimage,
    (hs.preimage hf.continuous).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    image_val_preimage_restrictPreimage]

abbrev Above (t : B → ℂ) (m : ℕ) (J : Type v) [Fintype J] (b : B) :=
  ↥(point ⁻¹' (parameter t m J ⁻¹' {b}))

def slice (t : B → ℂ) (m : ℕ) (J : Type v) [Fintype J] (b : B) :
    Above t m J b → Over (parameter t m J) b :=
  (parameter t m J ⁻¹' {b}).restrictPreimage point

theorem slice_quotient [T1Space B] : IsQuotientMap (slice t m J b) :=
  closed_restrict (quotient t m J) (isClosed_singleton.preimage continuous_parameter)

end Pencil
end BUFM.Singular
end

end


-- CentralFibre
section


/-! # The fibre over zero is canonically homeomorphic to the Fermat quotient -/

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

variable (h : t b = 0)

def central (h : t b = 0) (x : Cone m J) : Raw t m J :=
  ⟨(b,x.val),x.property.1,by simpa only [h,mul_zero,zero_mul] using x.property.2⟩

def forget (h : t b = 0) (x : Above t m J b) : Cone m J := by
  have he : x.val.val.1 = b := x.prop
  refine ⟨x.val.val.2,x.val.property.1,?_⟩
  rw [x.val.property.2,he,h,mul_zero,zero_mul]

omit [TopologicalSpace B] in
theorem central_forget (x : Above t m J b) : central h (forget h x) = x.val := by
  have he : x.val.val.1 = b := x.prop
  exact Subtype.ext (Prod.ext he.symm rfl)

def insert (h : t b = 0) : Fibre m J → Over (parameter t m J) b :=
  Quot.lift (fun x ↦ ⟨point (central h x),rfl⟩)
    (fun _ _ hx ↦ Subtype.ext (Quotient.sound (s:=scaling t m J) ⟨rfl,hx⟩))

theorem central_slice (x : Above t m J b) :
    insert h (line (forget h x)) = slice t m J b x :=
  Subtype.ext (congrArg point (central_forget h x))

theorem bijective : Function.Bijective (insert (m:=m) (J:=J) h) := by
  constructor
  · intro x y
    refine Quot.inductionOn x (fun X ↦ ?_)
    refine Quot.inductionOn y (fun Y ↦ ?_)
    intro he
    have hs : similar (central h X) (central h Y) := Quotient.exact (congrArg Subtype.val he)
    exact Quot.sound hs.2
  intro x
  obtain ⟨q,hq⟩ := (quotient t m J).surjective.restrictPreimage (parameter t m J ⁻¹' {b}) x
  exact ⟨_,(central_slice h q).trans hq⟩

def centralEquiv (h : t b = 0) : Fibre m J ≃ Over (parameter t m J) b :=
  Equiv.ofBijective _ (bijective h)

def centralFibre [T1Space B] (h : t b = 0) : Fibre m J ≃ₜ Over (parameter t m J) b where
  toEquiv := centralEquiv h
  continuous_toFun := by
    have hc : Continuous (central (m:=m) (J:=J) h) :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    change Continuous (insert h : Fibre m J → _)
    apply continuous_quot_lift
    exact ((quotient t m J).continuous.comp hc).subtype_mk _
  continuous_invFun := by
    apply slice_quotient.continuous_iff.mpr
    have hc : Continuous (forget (m:=m) (J:=J) h) :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have he : (centralEquiv (m:=m) (J:=J) h).symm ∘ slice t m J b = line ∘ forget h := by
      funext x
      apply (centralEquiv h).symm_apply_eq.mpr
      exact (central_slice h x).symm
    change Continuous ((centralEquiv (m:=m) (J:=J) h).symm ∘ slice t m J b)
    rw [he]
    exact continuous_quot_mk.comp hc

end Pencil
end BUFM.Singular
end

end


-- PencilRotation
section


/-! # Lifting the rotation of the parameter by diagonal coordinates -/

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

variable [NeZero m] (g : C(B,B)) (c : Root m J)
    (hg : ∀ b, t (g b) * (∏ i, c.val i) = t b)

def moving (hg : ∀ b, t (g b) * (∏ i, c.val i) = t b)
    (x : Raw t m J) : Raw t m J := by
  refine ⟨(g x.val.1,fun i ↦ c.val i * x.val.2 i),?_,?_⟩
  · intro h
    apply x.property.1
    funext i
    exact (mul_eq_zero.mp (congrFun h i)).resolve_left (c.nonzero i)
  · simp only [mul_pow,c.property,one_mul,Finset.prod_mul_distrib]
    rw [x.property.2,← mul_assoc,mul_assoc (m:ℂ) (t (g x.val.1)),hg]

theorem respects (x y : Raw t m J) (h : similar x y) :
    point (moving g c hg x) = point (moving g c hg y) := by
  obtain ⟨e,a,ha,h⟩ := h
  apply Quotient.sound
  refine ⟨congrArg g e,a,ha,fun i ↦ ?_⟩
  change c.val i * y.val.2 i = a * (c.val i * x.val.2 i)
  rw [h,mul_left_comm]

theorem moving_continuous : Continuous (moving g c hg) := by
  apply Continuous.subtype_mk
  refine (g.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk ?_
  exact continuous_pi fun i ↦ continuous_const.mul
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

def rotates (hg : ∀ b, t (g b) * (∏ i, c.val i) = t b) : Lift (parameter t m J) where
  base := g
  total := ⟨Quotient.lift (fun x ↦ point (moving g c hg x)) (respects g c hg),
    (quotient t m J).continuous_iff.mpr
      ((quotient t m J).continuous.comp (moving_continuous g c hg))⟩
  over x := Quotient.inductionOn x (fun _ ↦ rfl)

theorem centre_line [T1Space B] (h : t b = 0) (x : Cone m J) :
    (centralFibre h (line x)).val = point (central h x) := rfl

theorem rotates_point (x : Raw t m J) :
    (rotates g c hg).total (point x) = point (moving g c hg x) := rfl

theorem on_central [T1Space B] (a : g b = b) (h : t b = 0) (x : Fibre m J) :
    (rotates g c hg).total (centralFibre h x).val =
      (centralFibre h (transform c (.refl _) x)).val := by
  refine Quot.inductionOn x (fun y ↦ ?_)
  change (rotates g c hg).total (centralFibre h (line y)).val =
    (centralFibre h (transform c (.refl _) (line y))).val
  rw [transform_line,centre_line,centre_line,rotates_point]
  exact congrArg point (Subtype.ext (Prod.ext a rfl))

end Pencil
end BUFM.Singular
end

end


-- ProjectiveTransport
section



/-! # Descending straight transport to the projective hypersurface -/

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

omit [TopologicalSpace B] [NeZero m] in
theorem raw_form (q : Raw t m J) : form m (t q.val.1) q.val.2 = 0 :=
  sub_eq_zero.mpr q.property.2

def carry (hc : Fintype.card J = m) (q : Raw t m J) (b : B)
    (h : Edge m (t q.val.1) (t b)) : Raw t m J :=
  let e := relay_values hc h q.property.1 (raw_form q)
  ⟨(b,relay m (t q.val.1) (t b) q.val.2),e.2,sub_eq_zero.mp e.1⟩

omit [TopologicalSpace B] in
theorem carry_similar (q r : Raw t m J) (h : Edge m (t q.val.1) (t b))
    (h' : Edge m (t r.val.1) (t b)) (e : similar q r) :
    similar (carry hc q b h) (carry hc r b h') := by
  obtain ⟨f,c,hn,u⟩ := e
  have v : r.val.2 = c • q.val.2 := funext u
  refine ⟨rfl,c,hn,fun i ↦ ?_⟩
  change relay m (t r.val.1) (t b) r.val.2 i = c * relay m (t q.val.1) (t b) q.val.2 i
  rw [← f,v]
  exact congrFun (homogeneous hc h q.property.1 (raw_form q) hn) i

def send (hc : Fintype.card J = m) (b : B) : Variety t m J → Variety t m J :=
  Quotient.lift (fun q ↦ if h : Edge m (t q.val.1) (t b) then point (carry hc q b h) else point q)
    (by
      intro q r e
      dsimp only
      by_cases h : Edge m (t q.val.1) (t b)
      · have h' : Edge m (t r.val.1) (t b) := by rw [← e.1]; exact h
        rw [dif_pos h,dif_pos h']
        exact Quotient.sound (carry_similar hc q r h h' e)
      have h' : ¬ Edge m (t r.val.1) (t b) := by rw [← e.1]; exact h
      rw [dif_neg h,dif_neg h']
      exact Quotient.sound e)

omit [TopologicalSpace B] in
theorem send_point (q : Raw t m J) (h : Edge m (t q.val.1) (t b)) :
    send hc b (point q) = point (carry hc q b h) := dif_pos h

theorem send_parameter (x : Variety t m J) (h : Edge m (t (parameter t m J x)) (t b)) :
    parameter t m J (send hc b x) = b := by
  obtain ⟨q,rfl⟩ := (quotient t m J).surjective x
  rw [send_point hc q h]
  rfl

theorem send_back (x : Variety t m J) (h : Edge m (t (parameter t m J x)) (t b)) :
    send hc (parameter t m J x) (send hc b x) = x := by
  obtain ⟨q,rfl⟩ := (quotient t m J).surjective x
  rw [send_point hc q h,send_point hc _ h.reverse]
  exact congrArg point (Subtype.ext (Prod.ext rfl (relay_back hc h q.property.1 (raw_form q))))

variable {X : Type w} [TopologicalSpace X] {g : X → Raw t m J} {f : X → B}

theorem send_continuous (ht : Continuous t) (hg : Continuous g) (hf : Continuous f)
    (he : ∀ x, Edge m (t (g x).val.1) (t (f x))) :
    Continuous fun x ↦ send hc (f x) (point (g x)) := by
  simp only [send_point hc _ (he _)]
  apply (quotient t m J).continuous.comp (f:=fun x ↦ carry hc (g x) (f x) (he x))
  apply Continuous.subtype_mk
  apply hf.prodMk
  let k := fun x ↦ (t (g x).val.1,t (f x),(g x).val.2)
  have hk : Continuous k := (ht.comp hg.subtype_val.fst).prodMk
    ((ht.comp hf).prodMk hg.subtype_val.snd)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  exact (relay_continuous hc (he x) (g x).property.1 (raw_form (g x))).comp (f:=k)
    (hk.continuousAt (x:=x))

end Pencil
end BUFM.Singular
end

end


-- PencilLattice
section


/-! # The homology covering of the pencil with its marked integral fibre -/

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

def selected (o : J) {z : ℂ} (h : z ^ m = 1) : Root m J := by
  refine ⟨fun i ↦ if i = o then z⁻¹ else 1,fun i ↦ ?_⟩
  by_cases hi : i = o <;> simp [hi,inv_pow,h]

theorem product (o : J) {z : ℂ} (h : z ^ m = 1) :
    (∏ i, (selected o h).val i) = z⁻¹ := by
  simp [selected]

/-- The topological input is local triviality with the indicated model.
The parameter line in the application is connected. -/
def LocallyTrivial (t : B → ℂ) (m : ℕ) (J : Type v) [Fintype J] : Prop :=
  ∀ x, ∃ e : Trivialization (Fibre m J) (parameter t m J), x ∈ e.baseSet

structure Lattice (t : B → ℂ) (m : ℕ) (J : Type v) [Fintype J] (W : Type w) where
  charts : LocallyTrivial t m J
  basis : (W → ℤ) ≃+ H (Fibre m J) (m-3)

namespace Lattice
variable {W : Type w} (D : Lattice t m J W)

def atlas : Atlas (parameter t m J) (Fibre m J) where
  e x := (D.charts x).choose
  covers x := (D.charts x).choose_spec

variable [T1Space B] (h : t b = 0)

def centered (h : t b = 0) := D.atlas.normalize (centralFibre h)

variable [LocPathConnectedSpace B]

abbrev Carrier (h : t b = 0) := (D.centered h).Total (m-3)

def proj (h : t b = 0) : D.Carrier h → B := (D.centered h).π (m-3)

theorem covering : IsCoveringMap (D.proj h) := (D.centered h).isCover _

def identify (h : t b = 0) : (W → ℤ) ≃ Over (D.proj h) b :=
  (D.centered h).marking D.basis.toEquiv b

variable [NeZero m] {z : ℂ} (hz : z ^ m = 1) (o : J)

def matrixAt (o : J) {z : ℂ} (hz : z ^ m = 1) (T : (W → ℤ) → (W → ℤ)) : Prop :=
  ∀ v, push (m-3) (transform (selected o hz) (Equiv.refl _)) (D.basis v) = D.basis (T v)

theorem lifts (g : C(B,B)) (hg : ∀ x, t (g x) = z * t x) (a : g b = b)
    {T : (W → ℤ) → (W → ℤ)} (e : D.matrixAt o hz T) :
    ∃ f : D.Carrier h → D.Carrier h, Continuous f ∧
      (∀ y, D.proj h (f y) = g (D.proj h y)) ∧
      ∀ v, f (D.identify h v).val = (D.identify h (T v)).val := by
  let c := selected o hz
  have hn : z ≠ 0 := by
    intro he
    rw [he,zero_pow (NeZero.ne m)] at hz
    exact zero_ne_one hz
  have eq : ∀ x, t (g x) * (∏ i, c.val i) = t x := by
    intro x
    rw [hg,product o hz,mul_comm z,mul_inv_cancel_right₀ hn]
  let r := rotates g c eq
  refine ⟨(D.centered h).action (m-3) r,(D.centered h).action_continuous _ r,
    fun _ ↦ rfl,?_⟩
  exact (D.centered h).lift_marked r (centralFibre h) (transform c (Equiv.refl _))
    (D.atlas.normalized _) a (on_central g c eq a h) D.basis.toEquiv T e

end Lattice

end Pencil
end BUFM.Singular
end

end


-- IntegralMarking
section




/-! # Extending an integral marking and its operators to a field -/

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
namespace Lattice
open scoped TensorProduct
open Matrix
variable {W : Type v} [Fintype W] [DecidableEq W] (D : Lattice t m J W)

variable (E : Type v) [Field E]

def extended : Betti E (Fibre m J) (m-3) ≃ₗ[E] (W → E) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl E E)
    D.basis.symm.toIntLinearEquiv).trans (TensorProduct.piScalarRight ℤ E E W)

theorem vector (v : W → ℤ) :
    D.extended E (1 ⊗ₜ[ℤ] D.basis v) = (fun i ↦ (v i:E)) := by
  change TensorProduct.piScalarRight ℤ E E W
    ((1:E) ⊗ₜ[ℤ] (D.basis.symm (D.basis v))) = _
  rw [D.basis.symm_apply_apply]
  funext i
  change v i • (1:E) = _
  simp

theorem over_integer (f : C(Fibre m J,Fibre m J)) (A : Matrix W W ℤ)
    (e : ∀ v, push (m-3) f (D.basis v) = D.basis (A *ᵥ v)) (v : W → ℤ) :
    operator (D.extended E) f (D.extended E (1 ⊗ₜ[ℤ] D.basis v)) =
    ((Int.castRingHom E).mapMatrix A).toLin' (D.extended E (1 ⊗ₜ[ℤ] D.basis v)) := by
  change D.extended E (change E _ f ((D.extended E).symm (D.extended E _))) = _
  rw [LinearEquiv.symm_apply_apply]
  change D.extended E (1 ⊗ₜ[ℤ] push (m-3) f (D.basis v)) = _
  rw [e,D.vector,D.vector,Matrix.toLin'_apply]
  exact funext (RingHom.map_mulVec (Int.castRingHom E) A v)

theorem integer_operator (f : C(Fibre m J,Fibre m J)) (A : Matrix W W ℤ)
    (e : ∀ v, push (m-3) f (D.basis v) = D.basis (A *ᵥ v)) :
    operator (D.extended E) f = ((Int.castRingHom E).mapMatrix A).toLin' := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (D.extended E).surjective v
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul a w =>
    obtain ⟨u,rfl⟩ := D.basis.surjective w
    have he : a ⊗ₜ[ℤ] D.basis u = a • ((1:E) ⊗ₜ[ℤ] D.basis u) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul,map_smul,D.over_integer E f A e]

end Lattice

end Pencil
end BUFM.Singular
end

end


-- FibreAlong
section


/-! # Transport between slices and simultaneous motion from a fixed slice -/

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

def across (hc : Fintype.card J = m) (h : Edge m (t b) (t d))
    (x : Over π₀ b) : Over π₀ d :=
  ⟨send hc d x.val,send_parameter hc _ (by rw [show π₀ x.val = b from x.prop];exact h)⟩

theorem across_cancel (h : Edge m (t b) (t d)) (x : Over π₀ b) :
    across hc h.reverse (across hc h x) = x := by
  apply Subtype.ext
  have e : π₀ x.val = b := x.prop
  change send hc b (send hc d x.val) = x.val
  have u := send_back (b:=d) hc x.val (by rw [e]; exact h)
  rw [e] at u
  exact u

variable [T1Space B]
include ht in
theorem continuous_across (h : Edge m (t b) (t d)) :
    Continuous (across hc h) := by
  apply slice_quotient.continuous_iff.mpr
  apply Continuous.subtype_mk
  apply send_continuous hc ht (continuous_subtype_val (p:=fun q : Raw t m J ↦
    point q ∈ π₀ ⁻¹' {b})) (continuous_const (y:=d))
  intro x
  rw [show x.val.val.1 = b from x.prop]
  exact h

def fibreAlong (hc : Fintype.card J = m) (ht : Continuous t) (h : Edge m (t b) (t d)) :
    Over π₀ b ≃ₜ Over π₀ d where
  toFun := across hc h
  invFun := across hc h.reverse
  left_inv := across_cancel hc h
  right_inv := across_cancel hc h.reverse
  continuous_toFun := continuous_across hc ht h
  continuous_invFun := continuous_across hc ht h.reverse

variable {U : Set B} (ho : IsOpen U) (hv : ∀ y ∈ U, Edge m (t b) (t y))
include ht ho hv in
theorem continuous_from [LocallyCompactSpace B] :
    Continuous fun x : U × Over π₀ b ↦ send hc x.1.val x.2.val := by
  haveI := ho.locallyCompactSpace
  apply (slice_quotient (t:=t) (m:=m) (J:=J) (b:=b)).continuous_lift_prod_right
  refine send_continuous hc ht continuous_snd.subtype_val continuous_fst.subtype_val ?_
  intro x
  rw [show x.2.val.val.1 = b from x.2.prop]
  exact hv _ x.1.prop

omit [T1Space B] in
include ht ho hv in
theorem continuous_to :
    Continuous fun x : ↥(π₀ ⁻¹' U) ↦ send hc b x.val := by
  apply ((quotient t m J).restrictPreimage_isOpen (ho.preimage continuous_parameter)).continuous_iff.mpr
  refine send_continuous hc ht continuous_subtype_val continuous_const ?_
  intro x
  exact (hv _ x.prop).reverse

end Pencil
end BUFM.Singular
end

end


-- ReturnMatrix
section




/-! # The integral matrix of a based return map -/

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
namespace Lattice
open scoped TensorProduct
open Matrix
variable {W : Type v} [Fintype W] [DecidableEq W] (D : Lattice t m J W)

variable (f : Fibre m J ≃ₜ Fibre m J)

def underlying : H (Fibre m J) (m-3) ≃+ H (Fibre m J) (m-3) where
  toFun := push _ (asMap f)
  map_add' := map_add _
  invFun := push _ (asMap f.symm)
  left_inv x := by
    have e : (asMap f.symm).comp (asMap f) = .id _ :=
      ContinuousMap.ext (fun _ ↦ f.symm_apply_apply _)
    rw [← push_comp,e,push_id]
  right_inv x := by
    have e : (asMap f).comp (asMap f.symm) = .id _ :=
      ContinuousMap.ext (fun _ ↦ f.apply_symm_apply _)
    rw [← push_comp,e,push_id]

def automorphism : (W → ℤ) ≃ₗ[ℤ] (W → ℤ) :=
  ((D.basis.trans (underlying f)).trans D.basis.symm).toIntLinearEquiv

def matrix : GL W ℤ :=
  GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv (D.automorphism f))

theorem matrix_push (v : W → ℤ) :
    push (m-3) (asMap f) (D.basis v) = D.basis ((D.matrix f).val *ᵥ v) := by
  have he : GeneralLinearGroup.toLin (D.matrix f) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (D.automorphism f) :=
    GeneralLinearGroup.toLin.apply_symm_apply _
  have h : (D.matrix f).val *ᵥ v = D.automorphism f v :=
    congrArg (fun x : LinearMap.GeneralLinearGroup ℤ (W → ℤ) ↦ x.val v) he
  rw [h]
  exact (D.basis.apply_symm_apply _).symm

theorem matrix_extended (E : Type v) [Field E] :
    operator (D.extended E) (asMap f) = ((Int.castRingHom E).mapMatrix (D.matrix f).val).toLin' :=
  D.integer_operator E _ _ (D.matrix_push f)

end Lattice

end Pencil
end BUFM.Singular
end

end


-- StarProduct
section


/-! # An explicit local product over a star of regular segments -/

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

namespace Star
variable {U : Set B} {F : Type w} [TopologicalSpace F]

def label (hc : Fintype.card J = m) (φ : ∀ d, Over π₀ d ≃ₜ F)
    (hv : ∀ y ∈ U, Edge m (t b) (t y)) (x : Variety t m J) : F :=
  if h : π₀ x ∈ U then φ b ⟨send hc b x,send_parameter hc x (hv _ h).reverse⟩
  else φ (π₀ x) ⟨x,rfl⟩

theorem label_eq (φ : ∀ d, Over π₀ d ≃ₜ F) (hv : ∀ y ∈ U, Edge m (t b) (t y))
    (x : Variety t m J) (h : π₀ x ∈ U) :
    label hc φ hv x = φ b ⟨send hc b x,send_parameter hc x (hv _ h).reverse⟩ := dif_pos h

theorem retrace (φ : ∀ d, Over π₀ d ≃ₜ F) (hv : ∀ y ∈ U, Edge m (t b) (t y))
    (x : Variety t m J) (h : π₀ x ∈ U) :
    send hc (π₀ x) ((φ b).symm (label hc φ hv x)).val = x := by
  rw [label_eq hc φ hv x h,Homeomorph.symm_apply_apply]
  exact send_back hc x (hv _ h).reverse

theorem over (φ : ∀ d, Over π₀ d ≃ₜ F) (hv : ∀ y ∈ U, Edge m (t b) (t y))
    (f : F) {y : B} (h : y ∈ U) :
    π₀ (send hc y ((φ b).symm f).val) = y := by
  apply send_parameter
  rw [show π₀ ((φ b).symm f).val = b from ((φ b).symm f).prop]
  exact hv _ h

theorem recover (φ : ∀ d, Over π₀ d ≃ₜ F) (hv : ∀ y ∈ U, Edge m (t b) (t y))
    (f : F) {y : B} (h : y ∈ U) :
    label hc φ hv (send hc y ((φ b).symm f).val) = f := by
  have h' := over hc φ hv f h
  rw [label_eq hc φ hv _ (h'.symm ▸ h)]
  apply (φ b).apply_eq_iff_eq_symm_apply.mpr
  apply Subtype.ext
  let x := (φ b).symm f
  have e : π₀ x.val = b := x.prop
  have h₁ := send_back (b:=y) hc x.val (by rw [e];exact hv _ h)
  rw [e] at h₁
  exact h₁

variable [T1Space B] [LocallyCompactSpace B]

def chart (hc : Fintype.card J = m) (ht : Continuous t) (φ : ∀ d, Over π₀ d ≃ₜ F)
    (ho : IsOpen U) (hv : ∀ y ∈ U, Edge m (t b) (t y)) : Trivialization F π₀ where
  toFun x := (π₀ x, label hc φ hv x)
  invFun z := send hc z.1 ((φ b).symm z.2).val
  source := π₀ ⁻¹' U
  target := U ×ˢ univ
  map_source' _ hx := ⟨hx,mem_univ _⟩
  map_target' z hz := by
    change π₀ (send hc z.1 ((φ b).symm z.2).val) ∈ U
    rw [over hc φ hv z.2 hz.1]
    exact hz.1
  left_inv' x hx := retrace hc φ hv x hx
  right_inv' z hz := Prod.ext (over hc φ hv z.2 hz.1) (recover hc φ hv z.2 hz.1)
  open_source := ho.preimage continuous_parameter
  open_target := ho.prod isOpen_univ
  continuousOn_toFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous fun x : ↥(π₀ ⁻¹' U) ↦ (π₀ x.val,label hc φ hv x.val)
    refine (continuous_parameter.comp continuous_subtype_val).prodMk ?_
    refine Continuous.congr ?_ (fun x ↦ (label_eq hc φ hv x.val x.prop).symm)
    exact (φ b).continuous.comp ((continuous_to hc ht ho hv).subtype_mk _)
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    let g : ↥(U ×ˢ (univ : Set F)) → U × Over π₀ b := fun x ↦
      (⟨x.val.1,x.prop.1⟩,(φ b).symm x.val.2)
    have hg : Continuous g := (continuous_subtype_val.fst.subtype_mk _).prodMk
      ((φ b).symm.continuous.comp continuous_subtype_val.snd)
    exact (continuous_from hc ht ho hv).comp hg
  baseSet := U
  open_baseSet := ho
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

end Star

end Pencil
end BUFM.Singular
end

end


-- DiagonalMarking
section



/-! # One diagonal action for the rotation and the vanishing regions -/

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
namespace Lattice
open scoped TensorProduct
open Matrix
variable {W : Type v} [Fintype W] [DecidableEq W] (D : Lattice t m J W)

variable {R : Type w} [Field R] [NeZero m] {j : R →+* ℂ}
    {a : (J → rootsOfUnity m R) →* Matrix W W ℤ}

def coefficients (j : R →+* ℂ) (z : J → rootsOfUnity m R) : Root m J :=
  ⟨fun i ↦ j (z i).val.val, fun i ↦ by
    rw [←map_pow,(mem_rootsOfUnity' _ _).mp (z i).property, map_one]⟩

def diagonal (j : R →+* ℂ) (z : J → rootsOfUnity m R) :=
  Fermat.inverse (coefficients j z) (Equiv.refl _)

def Matches (j : R →+* ℂ) (a : (J → rootsOfUnity m R) →* Matrix W W ℤ) : Prop :=
  ∀ z v, push (m-3) (transform (diagonal j z) (Equiv.refl _)) (D.basis v) =
    D.basis (a z *ᵥ v)

variable {D}
theorem Matches.one_coordinate (e : D.Matches j a)
    {z : ℂ} (hz : z ^ m = 1) (o : J) {x : J → rootsOfUnity m R}
    (he : j (x o).val.val = z) (h : ∀ i, i ≠ o → x i = 1) :
    D.matrixAt o hz ((a x).mulVec) := by
  have h₁ : selected o hz = diagonal j x := by
    apply Subtype.ext
    funext i
    change (if i = o then z⁻¹ else 1) = (j (x i).val.val)⁻¹
    by_cases hi : i = o
    · subst i; rw [if_pos rfl,he]
    rw [if_neg hi,h i hi]
    change _ = (j 1)⁻¹
    rw [map_one,inv_one]
  intro v
  rw [h₁]
  exact e _ _

theorem Matches.extended (e : D.Matches j a) (E : Type v) [Field E]
    (x : J → rootsOfUnity m R) :
    operator (D.extended E) (transform (diagonal j x) (Equiv.refl _)) =
      ((Int.castRingHom E).mapMatrix (a x)).toLin' :=
  D.integer_operator E _ _ (e x)

theorem find_root (j : R →+* ℂ) {w : R} (hw : IsPrimitiveRoot w m)
    {z : ℂ} (hz : z ^ m = 1) : ∃ x : rootsOfUnity m R, j x.val.val = z := by
  obtain ⟨i,_,he⟩ := (hw.map_of_injective j.injective).eq_pow_of_pow_eq_one hz
  have hc : (w ^ i) ^ m = 1 := by rw [← pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  have hn : w ^ i ≠ 0 := pow_ne_zero i (hw.ne_zero (NeZero.ne _))
  refine ⟨⟨Units.mk0 _ hn,(mem_rootsOfUnity' _ _).mpr hc⟩,?_⟩
  change j (w ^ i) = _
  rw [map_pow,he]

end Lattice

end Pencil
end BUFM.Singular
end

end


-- StarFibres
section




/-! # Straightening the projective family over open star-convex sets -/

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

namespace Stars
variable {S A : Set ℂ} (hr : ∀ z ∈ S, z ^ m ≠ (1:ℂ)) (ha : A ⊆ S)

omit [NeZero m] in
include ha hr in
theorem edge {c z : ℂ} (hs : StarConvex ℝ c A) (hz : z ∈ A) : Edge m c z := by
  intro r h
  have u := hs hz (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _)
  apply hr _ (ha _)
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at u
  rw [show travel (z-c) c r = (1-(r:ℂ))*c + (r:ℂ)*z by unfold travel;ring]
  exact u

local notation "pS" => parameter (Subtype.val : S → ℂ) m J

include ha hr hc in
theorem compare {x y : S} (hc' : ∃ a ∈ A, StarConvex ℝ a A) (hx : x.val ∈ A)
    (hy : y.val ∈ A) : Nonempty (Over pS x ≃ₜ Over pS y) := by
  obtain ⟨c,hc₁,hc₂⟩ := hc'
  let d : S := ⟨c,ha hc₁⟩
  exact ⟨(fibreAlong hc continuous_subtype_val (b:=x) (d:=d)
    (edge hr ha hc₂ hx).reverse).trans
    (fibreAlong hc continuous_subtype_val (b:=d) (d:=y) (edge hr ha hc₂ hy))⟩

include ha hr hc in
theorem chart (ho : IsOpen S) (h : IsOpen A) (h' : ∃ a ∈ A, StarConvex ℝ a A)
    (hi : ∀ x, Nonempty (Over pS x ≃ₜ Fibre m J)) :
    ∃ e : Trivialization (Fibre m J) pS, ∀ x : S, x.val ∈ A → x ∈ e.baseSet := by
  haveI := ho.locallyCompactSpace
  obtain ⟨c,hc₁,hc₂⟩ := h'
  let d : S := ⟨c,ha hc₁⟩
  refine ⟨Star.chart hc continuous_subtype_val (fun x ↦ (hi x).some)
    (h.preimage continuous_subtype_val) (b:=d) (fun y hy ↦ edge hr ha hc₂ hy),?_⟩
  exact fun _ hx ↦ hx

end Stars

end Pencil
end BUFM.Singular
end

end


-- IntegralVariation
section



/-! # Extending the integral variation formula with its intersection matrix -/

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
namespace Lattice
open scoped TensorProduct
open Matrix
variable {W : Type v} [Fintype W] [DecidableEq W] (D : Lattice t m J W)

variable {S : Type} [TopologicalSpace S] (ω : ℤ ≃+ H S (m-3))
    (φ : C(S,Fibre m J)) (Q : Matrix W W ℤ) (f : C(Fibre m J,Fibre m J))
    (ε : ℤ) (E : Type v) [Field E]

def vanishing : W → ℤ := D.basis.symm (push (m-3) φ (ω 1))

def Variation (D : Lattice t m J W) (ω : ℤ ≃+ H S (m-3)) (φ : C(S,Fibre m J))
    (Q : Matrix W W ℤ) (f : C(Fibre m J,Fibre m J)) (ε : ℤ) : Prop :=
  ∀ v, push (m-3) f (D.basis v) = D.basis
    (v + (ε * Q.toBilin' v (D.vanishing ω φ)) • D.vanishing ω φ)

theorem cycle_integer : cycle (D.extended E) ω φ =
    (fun i ↦ (D.vanishing ω φ i : E)) := by
  have h := D.vector E (D.vanishing ω φ)
  unfold vanishing at h
  rw [D.basis.apply_symm_apply] at h
  exact h

theorem pair_integer (v w : W → ℤ) :
    ((Int.castRingHom E).mapMatrix Q).toBilin' (fun i ↦ (v i:E)) (fun i ↦ (w i:E)) =
      (Q.toBilin' v w : E) := by
  rw [toBilin'_apply,toBilin'_apply]
  simp [Int.cast_sum,Int.cast_mul,RingHom.mapMatrix_apply]

theorem variation_integer (h : D.Variation ω φ Q f ε) (v : W → ℤ) :
    operator (D.extended E) f (fun i ↦ (v i : E)) =
      (fun i ↦ (v i:E)) +
        ((ε:E) * ((Int.castRingHom E).mapMatrix Q).toBilin' (fun i ↦ (v i:E))
          (cycle (D.extended E) ω φ)) • cycle (D.extended E) ω φ := by
  rw [D.cycle_integer ω φ E,pair_integer]
  conv => lhs; rw [← D.vector E v]
  change D.extended E (change E _ f ((D.extended E).symm (D.extended E _))) = _
  rw [LinearEquiv.symm_apply_apply]
  change D.extended E (1 ⊗ₜ[ℤ] push (m-3) f (D.basis v)) = _
  rw [h,D.vector]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul]
end Lattice

end Pencil
end BUFM.Singular
end

end


-- MarkedCircuit
section



/-! # Crossing the two strips gives the matrix of the actual return -/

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
namespace Lattice
open scoped TensorProduct
open Matrix
variable {W : Type v} [Fintype W] [DecidableEq W] (D : Lattice t m J W)

variable [T1Space B] [LocPathConnectedSpace B] (h : t b = 0)
  {l r : B} (C : Circuit (parameter t m J) (Fibre m J) b l r)

def circuitMatrix (h : t b = 0) (C : Circuit (parameter t m J) (Fibre m J) b l r) : GL W ℤ :=
  D.matrix (C.returnMap (D.centered h))

theorem continue_across (v : W → ℤ) :
    ∃ x y z : Sheet (Fibre m J) (m-3),
      (D.centered h).plane C.main x b = (D.identify h v).val ∧
      (D.centered h).plane C.main x l = (D.centered h).plane C.side y l ∧
      (D.centered h).plane C.main z r = (D.centered h).plane C.side y r ∧
      (D.centered h).plane C.main z b = (D.identify h ((D.circuitMatrix h C).val *ᵥ v)).val := by
  have h₁ := C.across (D.centered h) (show Sheet (Fibre m J) (m-3) from ⟨D.basis v⟩)
  let τ := C.returnMap (D.centered h)
  have e : act (asMap τ) (show Sheet (Fibre m J) (m-3) from ⟨D.basis v⟩) =
      ⟨D.basis ((D.circuitMatrix h C).val *ᵥ v)⟩ := Sheet.ext (D.matrix_push τ v)
  rw [e] at h₁
  exact h₁

end Lattice

end Pencil
end BUFM.Singular
end

end


-- ExtendedVariation
section


/-! # The Picard–Lefschetz identity after extension of the coefficients -/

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
namespace Lattice
open scoped TensorProduct
open Matrix
variable {W : Type v} [Fintype W] [DecidableEq W] (D : Lattice t m J W)
variable {S : Type} [TopologicalSpace S] (ω : ℤ ≃+ H S (m-3))
    (φ : C(S,Fibre m J)) (Q : Matrix W W ℤ) (f : C(Fibre m J,Fibre m J))
    (ε : ℤ) (E : Type v) [Field E]

theorem variation (h : D.Variation ω φ Q f ε) (v : W → E) :
    operator (D.extended E) f v = v +
      ((ε:E) * ((Int.castRingHom E).mapMatrix Q).toBilin' v
        (cycle (D.extended E) ω φ)) • cycle (D.extended E) ω φ := by
  obtain ⟨w,rfl⟩ := (D.extended E).surjective v
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add,LinearMap.add_apply,mul_add,add_smul,add_add_add_comm]
  | tmul a x =>
    obtain ⟨u,rfl⟩ := D.basis.surjective x
    have he : a ⊗ₜ[ℤ] D.basis u = a • ((1:E) ⊗ₜ[ℤ] D.basis u) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul,D.vector,map_smul,D.variation_integer ω φ Q f ε E h,smul_add,
      map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul,mul_left_comm a]

theorem signed_variation (h : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ D.Variation ω φ Q f s) :
    ∃ e : E, (e = 1 ∨ e = -1) ∧ ∀ v, operator (D.extended E) f v = v +
      (e * ((Int.castRingHom E).mapMatrix Q).toBilin' v
        (cycle (D.extended E) ω φ)) • cycle (D.extended E) ω φ := by
  obtain ⟨s,hs,hh⟩ := h
  exact ⟨(s:E), by rcases hs with rfl|rfl <;> simp, D.variation ω φ Q f s E hh⟩
end Lattice

end Pencil
end BUFM.Singular
end

end


-- IntegralIncidence
section



/-! # The Picard–Lefschetz formula from a normal disk and the Thom pairing -/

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
namespace Lattice
open scoped TensorProduct
open Matrix
variable {W : Type v} [Fintype W] [DecidableEq W] (D : Lattice t m J W)

open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {U : Set (Fibre m J)} {r : C(U,Sphere G)} {f : C(Fibre m J,Fibre m J)}
    (N : Pair.Transverse U f r (m-3)) (ω : ℤ ≃+ H (Sphere G) (m-3))
    (j : C(Sphere G,Fibre m J)) (Q : Matrix W W ℤ)

/-- Thom coordinate on the normal disk bundle. Evaluation of a global
class gives its intersection with the oriented zero section. -/
def Incidence (D : Lattice t m J W) (N : Pair.Transverse U f r (m-3))
    (ω : ℤ ≃+ H (Sphere G) (m-3)) (j : C(Sphere G,Fibre m J)) (Q : Matrix W W ℤ) : Prop :=
  ∃ τ : Pair.Relative (interior U)ᶜ (m-3) ≃+ ℤ,
    (τ N.normal = 1 ∨ τ N.normal = -1) ∧ ∀ v : W → ℤ,
      τ (Pair.restrict (interior U)ᶜ (m-3) (D.basis v)) =
        Q.toBilin' v (D.vanishing ω j)

theorem picard_lefschetz (hs : Pair.SphereClass (m-3)) (hf : Pair.Fixed (interior U)ᶜ f)
    (hj : (Pair.inclusion U).Homotopic (j.comp r)) (hi : D.Incidence N ω j Q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ D.Variation ω j Q f ε := by
  obtain ⟨τ,hτ,e⟩ := hi
  obtain ⟨s,hs',hgen⟩ := N.generator hf hs ω hj
  refine ⟨s * τ N.normal,?_,?_⟩
  · rcases hs' with h|h <;> rcases hτ with q|q <;> simp [h,q]
  intro v
  let k := Q.toBilin' v (D.vanishing ω j)
  have hr : Pair.restrict (interior U)ᶜ (m-3) (D.basis v) = (τ N.normal * k) • N.normal := by
    apply τ.injective
    rw [e,map_zsmul,smul_eq_mul]
    change k = (τ N.normal * k) * τ N.normal
    rcases hτ with q|q <;> simp [q]
  rw [hf.formula hr hgen,map_add,map_zsmul]
  unfold vanishing
  rw [D.basis.apply_symm_apply,mul_assoc]
  rfl
end Lattice

end Pencil
end BUFM.Singular
end

end


-- OpenProjective
section


/-! # Rescaling a projective representative is an open quotient -/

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

variable (hc : Fintype.card J = m) {c : ℂ}

def rescale (hc : Fintype.card J = m) (hn : c ≠ 0) (q : Raw t m J) : Raw t m J :=
  ⟨(q.val.1,c • q.val.2),smul_ne_zero hn q.property.1,by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,hc,←Finset.mul_sum,q.property.2]
    ring⟩

theorem rescale_continuous (hn : c ≠ 0) : Continuous (rescale (t:=t) hc hn) :=
  (continuous_subtype_val.fst.prodMk (continuous_const.smul continuous_subtype_val.snd)).subtype_mk _

omit [TopologicalSpace B] in
theorem point_rescale (hn : c ≠ 0) (q : Raw t m J) : point (rescale hc hn q) = point q :=
  Eq.symm (Quotient.sound (show similar q (rescale hc hn q) from ⟨rfl,c,hn,fun _ ↦ rfl⟩))

include hc in
theorem open_point (t : B → ℂ) : IsOpenQuotientMap (point (t:=t) (m:=m) (J:=J)) := by
  refine ⟨(quotient t m J).surjective,(quotient t m J).continuous,fun s hs ↦ ?_⟩
  apply (quotient t m J).isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨y,hy,e⟩
  obtain ⟨f,c,hc',k⟩ : similar q y := Quotient.exact e.symm
  have he : rescale hc hc' q = y := Subtype.ext (Prod.ext f (funext k).symm)
  have h := (hs.preimage (rescale_continuous (t:=t) hc hc')).mem_nhds
    (x:=q) (show rescale hc hc' q ∈ s from he.symm ▸ hy)
  exact mem_of_superset h fun x hx ↦ ⟨_,hx,point_rescale hc hc' x⟩


end Pencil
end BUFM.Singular
end

end
