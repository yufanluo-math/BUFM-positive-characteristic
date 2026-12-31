import FormalSplitting
import AlgebraicRadius

/-! # The actions on geometric fibres of finite étale algebras over bounded series

We construct a natural path for all finite étale algebras from one embedding
of algebraic closures, together with the marked action on the central fibre.
The path and action commute with arbitrary morphisms of these algebras. -/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
  [Algebra R A] [Algebra.Etale R A]

variable {E M L : Type u} [Field E] [Field M] [Field L]
  [Algebra R E] [Algebra R M]

/-- The base maps of a section and of its formal neighborhood. -/
structure Origin (R E K : Type u) [CommRing R] [Field E] [Algebra R E] [Field K] where
  base : R →+* K⟦X⟧
  embed : E →+* K
  fibre : ∀ r, constantCoeff K (base r) = embed (algebraMap R E r)

namespace Origin
variable (P : Origin R E K)
theorem lift_exists (z : A →ₐ[R] E) :
    ∃! f : A →+* K⟦X⟧, (∀ r, f (algebraMap R A r) = P.base r) ∧
      ∀ a, constantCoeff K (f a) = P.embed (z a) :=
  formal P.base (P.embed.comp z.toRingHom) (fun r ↦ by
    change P.embed (z _) = _
    rw [z.commutes,P.fibre])

def seriesOf (z : A →ₐ[R] E) := (P.lift_exists z).choose
theorem on_ring (z : A →ₐ[R] E) (r : R) :
    P.seriesOf z (algebraMap R A r) = P.base r :=
  (P.lift_exists z).choose_spec.1.1 r

theorem origin (z : A →ₐ[R] E) (a : A) : constantCoeff K (P.seriesOf z a) = P.embed (z a) :=
  (P.lift_exists z).choose_spec.1.2 a

theorem determines {x y : A →ₐ[R] E} (h : ∀ a, P.seriesOf x a = P.seriesOf y a) : x = y :=
  AlgHom.ext fun a ↦ P.embed.injective (by rw [← P.origin,← P.origin,h])

theorem natural [Algebra R B] [Algebra.Etale R B] (f : A →ₐ[R] B) (x : B →ₐ[R] E) (a : A) :
    P.seriesOf (x.comp f) a = P.seriesOf x (f a) := by
  have he : P.seriesOf (x.comp f) = (P.seriesOf x).comp f.toRingHom := by
    refine same_branch P.base (P.on_ring _) ?_ ?_
    · intro r
      change P.seriesOf x (f _) = _
      rw [f.commutes,P.on_ring]
    · intro t
      change _ = constantCoeff K (P.seriesOf x (f t))
      rw [P.origin,P.origin];rfl
  exact DFunLike.congr_fun he a

theorem equivariance {x y : A →ₐ[R] E} (s : K →+* K)
    (h : ∀ r, PowerSeries.map s (P.base r) = P.base r)
    (hy : ∀ a, P.embed (y a) = s (P.embed (x a))) (a : A) :
    P.seriesOf y a = PowerSeries.map s (P.seriesOf x a) := by
  have he : P.seriesOf y = (PowerSeries.map s).comp (P.seriesOf x) := by
    apply same_branch P.base (P.on_ring _)
    · intro r
      rw [RingHom.comp_apply,P.on_ring,h]
    intro t
    rw [RingHom.comp_apply,← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,
      P.origin,P.origin,hy]
  exact DFunLike.congr_fun he a
end Origin

end BUFM.Motion.Etale
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
  [Algebra R A] [Algebra.Etale R A]

variable {E M L : Type u} [Field E] [Field M] [Field L]
  [Algebra R E] [Algebra R M]

structure Window (P : Origin R E K) (M L : Type u) [Field M] [Algebra R M] [Field L] where
  left : M →+* L
  right : K⟦X⟧ →+* L
  inj : Function.Injective right
  above : ∀ r, left (algebraMap R M r) = right (P.base r)

namespace Window
variable {P : Origin R E K} (W : Window P M L)
variable [Module.Finite R A] [IsAlgClosed M]

theorem coord_exists (x : A →ₐ[R] E) :
    ∃ z : A →ₐ[R] M, ∀ a, W.left (z a) = W.right (P.seriesOf x a) := by
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := descend (algebraMap R M) W.left
    (W.right.comp (P.seriesOf x)) (fun r ↦ by rw [RingHom.comp_apply,P.on_ring,W.above])
  exact ⟨⟨g,hg⟩,fun a ↦ (hg' a).symm⟩

def coord (x : A →ₐ[R] E) := (W.coord_exists x).choose
theorem at_mark (x : A →ₐ[R] E) (a : A) :
    W.left (W.coord x a) = W.right (P.seriesOf x a) := (W.coord_exists x).choose_spec a

theorem natural [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (f : A →ₐ[R] B) (x : B →ₐ[R] E) : W.coord (x.comp f) = (W.coord x).comp f := by
  apply AlgHom.ext
  intro a
  apply W.left.injective
  rw [W.at_mark,AlgHom.comp_apply,W.at_mark,P.natural]

theorem bijective [IsAlgClosed K] [IsAlgClosed E] :
    Function.Bijective (W.coord (A:=A)) := by
  constructor
  · intro x y h
    apply P.determines
    intro a
    apply W.inj
    rw [← W.at_mark,← W.at_mark,h]
  intro z
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := split P.base W.right W.inj (W.left.comp z.toRingHom)
    (by intro r; change W.left (z _) = _;rw [z.commutes,W.above])
  obtain ⟨f,⟨hf,hf'⟩,_⟩ := descend (algebraMap R E) P.embed ((constantCoeff K).comp g)
    (by intro r;rw [RingHom.comp_apply,hg,P.fibre])
  let y : A →ₐ[R] E := ⟨f,hf⟩
  have e : P.seriesOf y = g :=
    same_branch P.base (P.on_ring y) hg (fun a ↦ (P.origin y a).trans (hf' a).symm)
  refine ⟨y,AlgHom.ext (fun a ↦ W.left.injective ?_)⟩
  rw [W.at_mark,e]
  exact (hg' a).symm

def equiv [IsAlgClosed K] [IsAlgClosed E] : (A →ₐ[R] E) ≃ (A →ₐ[R] M) :=
  Equiv.ofBijective _ W.bijective
end Window

end BUFM.Motion.Etale
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
  [Algebra R A] [Algebra.Etale R A]

open Disc Local
variable {c a : K} {E : Type u} [Field E] [Algebra R E]

/-- The generic parameter field at any radius. -/
def scaled (t : R →+* Disc.B K) (hc : ‖c‖ ≤ 1) : R →+* Local.A K :=
  (ofF K).comp ((inc K).comp ((scaling hc).comp t))

structure Frame (P : Origin R E K) (t : R →+* Disc.B K) (c : K) where
  bound : ‖c‖ ≤ 1
  nz : c ≠ 0
  anchor : ∀ r, P.base r = ((boundedRing K).subtype) (t r)
  mark : Local.A K →+* T K
  above : ∀ x, mark (ofF K x) = ofW K (centre K x)

namespace Frame
variable {P : Origin R E K} {t : R →+* Disc.B K} (D : Frame P t c)

theorem make (hc : ‖c‖ ≤ 1) (hn : c ≠ 0)
    (ht : ∀ r, P.base r = ((boundedRing K).subtype) (t r)) : Nonempty (Frame P t c) := by
  obtain ⟨j,hj⟩ := extend_over (M:=Local.A K) ((ofW K).comp (centre K))
  exact ⟨⟨hc,hn,ht,j,hj⟩⟩

def alg : Algebra R (Local.A K) := (scaled t D.bound).toAlgebra


def central : letI := D.alg; Window P (Local.A K) (T K) :=
  letI := D.alg
  {
  left := D.mark
  right := (ofW K).comp ((series K).comp (rescale c))
  inj := (ofW K).injective.comp (series_inj.comp (rescale_inj D.nz))
  above r := by
    change D.mark (ofF K (inc K (scaling D.bound (t r)))) =
      ofW K (series K (rescale c (P.base r)))
    rw [D.above,centre_apply,scaling_at,D.anchor];rfl
  }
end Frame

end BUFM.Motion.Etale
end





set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
  [Algebra R A] [Algebra.Etale R A]

open Disc Local
variable {c a : K} {E : Type u} [Field E] [Algebra R E]

namespace Frame
variable {P : Origin R E K} {t : R →+* Disc.B K} (D : Frame P t c)
  [Module.Finite R A] [IsAlgClosed E]

def coordinate (x : A →ₐ[R] E) : A →+* Local.A K :=
  letI := D.alg
  (D.central.coord x).toRingHom

theorem mark_at (x : A →ₐ[R] E) (a : A) :
    D.mark (D.coordinate x a) = ofW K (series K (rescale c (P.seriesOf x a))) := by
  letI := D.alg
  exact D.central.at_mark x a

theorem faithful {x y : A →ₐ[R] E} (h : ∀ a, D.coordinate x a = D.coordinate y a) : x = y := by
  apply P.determines
  intro i
  have hi := congrArg D.mark (h i)
  rw [D.mark_at,D.mark_at] at hi
  exact rescale_inj D.nz (series_inj ((ofW K).injective hi))

theorem over_ring (x : A →ₐ[R] E) (r : R) :
    D.coordinate x (algebraMap R A r) = ofF K (inc K (scaling D.bound (t r))) := by
  letI := D.alg
  exact (D.central.coord x).commutes r

theorem natural [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (f : A →ₐ[R] B) (x : B →ₐ[R] E) (a : A) :
    D.coordinate (x.comp f) a = D.coordinate x (f a) := by
  apply D.mark.injective
  rw [D.mark_at,D.mark_at,P.natural]

theorem stable (g : G K) (x : A →ₐ[R] E) :
    ∃ y : A →ₐ[R] E, ∀ a, D.coordinate y a = g (D.coordinate x a) := by
  letI := D.alg
  let z : A →ₐ[R] Local.A K := ⟨g.toRingHom.comp (D.coordinate x),fun r ↦ by
    change g (D.coordinate x _) = _
    rw [D.over_ring,g.commutes]; rfl⟩
  obtain ⟨y,hy⟩ := D.central.bijective.surjective z
  exact ⟨y,fun a ↦ DFunLike.congr_fun hy a⟩

def permute (g : G K) (x : A →ₐ[R] E) : A →ₐ[R] E := (D.stable g x).choose
theorem move (g : G K) (x : A →ₐ[R] E) (a : A) :
    D.coordinate (D.permute g x) a = g (D.coordinate x a) :=
  (D.stable g x).choose_spec a

theorem permute_one (x : A →ₐ[R] E) : D.permute 1 x = x := D.faithful (D.move 1 x)

theorem permute_mul (g h : G K) (x : A →ₐ[R] E) :
    D.permute (g*h) x = D.permute g (D.permute h x) := by
  apply D.faithful
  intro a
  rw [D.move,D.move,D.move];rfl

theorem permute_natural [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (f : A →ₐ[R] B) (x : B →ₐ[R] E) (g : G K) :
    D.permute g (x.comp f) = (D.permute g x).comp f := by
  apply D.faithful
  intro a
  rw [D.move,D.natural,D.natural,D.move]
end Frame

end BUFM.Motion.Etale
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
  [Algebra R A] [Algebra.Etale R A]

open Disc Local
variable {c a : K} {E : Type u} [Field E] [Algebra R E]

namespace Frame
variable {P : Origin R E K} {t : R →+* Disc.B K} (D : Frame P t c)
  [Module.Finite R A] [IsAlgClosed E]

open Filter Topology IntermediateField
open scoped IntermediateField

theorem loc (y : Local.A K) : IsLocallyConstant (fun g : G K ↦ g y) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  let E' := (F K)⟮y⟯
  haveI : FiniteDimensional (F K) E' := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R:=F K) y)
  have ho := E'.fixingSubgroup_isOpen
  have cont : Continuous (fun h : G K ↦ g⁻¹ * h) := continuous_const.mul continuous_id
  have he : ∀ᶠ h in 𝓝 g, g⁻¹*h ∈ E'.fixingSubgroup :=
    (ho.preimage cont).eventually_mem (by
      change g⁻¹*g ∈ E'.fixingSubgroup
      rw [inv_mul_cancel]; exact Subgroup.one_mem _)
  filter_upwards [he] with h hh
  have eq := (E'.mem_fixingSubgroup_iff _).mp hh y (mem_adjoin_simple_self _ _)
  change g.symm (h y) = y at eq
  exact g.symm_apply_eq.mp eq

theorem local_permutation [Finite (A →ₐ[R] E)] (x : A →ₐ[R] E) :
    IsLocallyConstant (fun g : G K ↦ D.permute g x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  suffices he : ∀ᶠ h in 𝓝 g, ∀ y, D.permute h x = y → D.permute g x = y by
    exact he.mono (fun h hh ↦ (hh _ rfl).symm)
  apply eventually_all.mpr
  intro y
  by_cases ey : D.permute g x = y
  · exact Eventually.of_forall fun _ _ ↦ ey
  have hn : ∃ a, D.coordinate (D.permute g x) a ≠ D.coordinate y a := by
    by_contra! h
    exact ey (D.faithful h)
  obtain ⟨a,ha⟩ := hn
  have hs := (IsLocallyConstant.iff_eventually_eq _).mp (loc (D.coordinate x a)) g
  filter_upwards [hs] with h hh
  intro h'
  exact (ha (by rw [← h',D.move,D.move,hh])).elim
end Frame

end BUFM.Motion.Etale
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
  [Algebra R A] [Algebra.Etale R A]

open Disc Local
variable {c a : K} {E : Type u} [Field E] [Algebra R E]

namespace Frame
variable {P : Origin R E K} {t : R →+* Disc.B K} (D : Frame P t c)
  [Module.Finite R A] [IsAlgClosed E]

theorem splits (ha : ‖a‖ < 1) (j : Local.A K →+* T K)
    (hj : ∀ x, j (ofF K x) = ofW K (chart ha x)) (x : A →ₐ[R] E) (v : A) :
    j (D.coordinate x v) ∈ Set.range (ofW K) := by
  let r := (expansion ha).comp ((scaling D.bound).comp t)
  let i := (ofW K).comp (series K)
  obtain ⟨f,⟨_,hf⟩,_⟩ := Etale.split r i ((ofW K).injective.comp series_inj)
    (j.comp (D.coordinate x)) (by
      intro z
      rw [RingHom.comp_apply,D.over_ring,hj,chart_inc]
      rfl)
  exact ⟨series K (f v),(hf v).symm⟩

variable {E' : Type u} [Field E'] [Algebra R E'] [IsAlgClosed E']
structure Step (D : Frame P t c) (Q : Origin R E' K) (a : K) where
  depth : ‖a‖ < 1
  scaled : ‖c*a‖ < 1
  atPoint : ∀ r, Q.base r = expansion scaled (t r)
  label : Local.A K →+* T K
  action : ∀ x, label (ofF K x) = ofW K (chart depth x)

theorem step_exists {Q : Origin R E' K} (ha : ‖a‖ < 1) (h : ‖c*a‖ < 1)
    (hq : ∀ r, Q.base r = expansion h (t r)) : Nonempty (D.Step Q a) := by
  obtain ⟨j,hj⟩ := extend_over (M:=Local.A K) ((ofW K).comp (chart ha))
  exact ⟨⟨ha,h,hq,j,hj⟩⟩

namespace Step
variable {D} {Q : Origin R E' K} (J : D.Step Q a)

def window : letI := D.alg; Window Q (Local.A K) (T K) :=
  letI := D.alg
  {
  left := J.label
  right := (ofW K).comp ((series K).comp (rescale c))
  inj := (ofW K).injective.comp (series_inj.comp (rescale_inj D.nz))
  above r := by
    change J.label (ofF K (inc K (scaling D.bound (t r)))) =
      ofW K (series K (rescale c (Q.base r)))
    rw [J.action,chart_inc,J.atPoint]
    exact congrArg (ofW K) (congrArg (series K)
      (DFunLike.congr_fun (change_scale J.depth D.bound J.scaled) (t r)))
  }

def slide : (A →ₐ[R] E) ≃ (A →ₐ[R] E') :=
  letI := D.alg
  D.central.equiv.trans J.window.equiv.symm

theorem image (x : A →ₐ[R] E) (v : A) :
    J.label (D.coordinate x v) = ofW K (series K (rescale c (Q.seriesOf (J.slide x) v))) := by
  letI := D.alg
  have hh := J.window.at_mark (J.slide x) v
  have e : J.window.coord (J.slide x) = D.central.coord x :=
    J.window.equiv.apply_symm_apply (D.central.coord x)
  rw [e] at hh
  exact hh
end Step
end Frame

end BUFM.Motion.Etale
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
  [Algebra R A] [Algebra.Etale R A]

open Disc Local
variable {c a : K} {E : Type u} [Field E] [Algebra R E]

namespace Frame
variable {P : Origin R E K} {t : R →+* Disc.B K} (D : Frame P t c)
  [Module.Finite R A] [IsAlgClosed E]

variable {E' : Type u} [Field E'] [Algebra R E'] [IsAlgClosed E']
namespace Step
variable {D} {Q : Origin R E' K} (J : D.Step Q a)

theorem natural [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (f : A →ₐ[R] B) (x : B →ₐ[R] E) :
    J.slide (x.comp f) = (J.slide x).comp f := by
  apply Q.determines
  intro v
  apply rescale_inj D.nz
  apply series_inj
  apply (ofW K).injective
  rw [← J.image,Q.natural,← J.image,D.natural]

end Step

def motion (g : G K) : Equiv.Perm (A →ₐ[R] E) where
  toFun := D.permute g
  invFun := D.permute g⁻¹
  left_inv x := by rw [← D.permute_mul,inv_mul_cancel,D.permute_one]
  right_inv x := by rw [← D.permute_mul,mul_inv_cancel,D.permute_one]
end Frame

end BUFM.Motion.Etale
end



#print axioms BUFM.Motion.Etale.Frame.Step.natural
#print axioms BUFM.Motion.Etale.Frame.local_permutation
#print axioms BUFM.Motion.Etale.Frame.splits

