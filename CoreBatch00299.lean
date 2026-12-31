import CoreBatch00296
import CoreBatch00195


-- Positive.PointwiseSeparation
section


/-! # A simultaneous operator separating a pair of vectors -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

def orbit (r s : G →* Module.End k V) (x y : V) :=
  (joint r s).toSubmodule.map
    ((LinearMap.applyₗ (R := k) (M₂ := V) x).prodMap
      (LinearMap.applyₗ (R := k) (M₂ := V) y))

theorem relation (r s : G →* Module.End k V) (x y : V) :
    IsRelation r s (orbit r s x y) := by
  rintro g v w ⟨Z,hz,he⟩
  change (Z.1 x,Z.2 y) = (v,w) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨_,(joint r s).mul_mem (pair_mem r s g) hz,rfl⟩

theorem separate (hr : Split r) (hs : Split s) (hu : Stable r U) (hw : Stable s W)
    (h₀ : Separated r s U W) (hx : x ∈ U) (hy : y ∈ W) :
    ∃ Z ∈ joint r s, Z.1 x = 0 ∧ Z.2 y = y := by
  have hm : (x,y) ∈ orbit r s x y := ⟨1,(joint r s).one_mem,rfl⟩
  have hxy : ∀ a b, (a,b) ∈ orbit r s x y → b ∈ W := by
    rintro a b ⟨Z,hz,he⟩
    change (Z.1 x,Z.2 y) = (a,b) at he
    exact (Prod.mk.inj he).2 ▸ (preserves hu hw (Z := Z) hz hx hy).2
  obtain ⟨Z,hZ,he⟩ := (relation r s x y).split hr hs h₀ hxy hx hm
  exact ⟨Z,hZ,Prod.mk.inj he⟩

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.MaximalKernel
section


/-! # Passing from vector separation to separation on a whole submodule -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable [FiniteDimensional k V]

theorem maximize {M : Type u} (F : M → Module.End k V) (D : Set M) (hD : D.Nonempty)
    (h : ∀ i ∈ D, ∀ v ∈ U, ∃ j ∈ D, LinearMap.ker (F i) ≤ LinearMap.ker (F j) ∧ F j v = 0) :
    ∃ i ∈ D, ∀ v ∈ U, F i v = 0 := by
  obtain ⟨_,⟨i,hi,rfl⟩,hm⟩ := wellFounded_gt.has_min ((fun i ↦ LinearMap.ker (F i)) '' D)
    (hD.image _)
  refine ⟨i,hi,fun v hv ↦ ?_⟩
  obtain ⟨j,hj,hle,he⟩ := h i hi v hv
  have heq := hle.eq_or_lt.resolve_right (hm _ (Set.mem_image_of_mem _ hj))
  exact (LinearMap.mem_ker.mp (heq.symm ▸ (LinearMap.mem_ker.mpr he : v ∈ LinearMap.ker (F j))))

theorem separate_source (hr : Split r) (hs : Split s) (hu : Stable r U) (hw : Stable s W)
    (h₀ : Separated r s U W) (hy : y ∈ W) :
    ∃ Z ∈ joint r s, Z.2 y = y ∧ ∀ x ∈ U, Z.1 x = 0 := by
  let D := {Z : Module.End k V × Module.End k V | Z ∈ joint r s ∧ Z.2 y = y}
  suffices ∃ Z ∈ D, ∀ x ∈ U, Z.1 x = 0 by
    obtain ⟨Z,⟨hZ,hz⟩,he⟩ := this
    exact ⟨Z,hZ,hz,he⟩
  apply maximize Prod.fst D ⟨1,(joint r s).one_mem,rfl⟩
  rintro Z ⟨hZ,hz⟩ x hx
  obtain ⟨T,hT,ht,h₁⟩ := separate hr hs hu hw h₀ (preserves hu hw hZ hx hy).1 hy
  exact ⟨T*Z,⟨(joint r s).mul_mem hT hZ, by rw [Prod.snd_mul,Module.End.mul_apply,hz,h₁]⟩,
    LinearMap.ker_le_ker_comp Z.1 T.1,ht⟩

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.SeparateSummands
section


/-! # Separating two summands without a common simple constituent -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable [FiniteDimensional k V]

theorem separate_all (hr : Split r) (hs : Split s) (hu : Stable r U) (hw : Stable s W)
    (h₀ : Separated r s U W) :
    ∃ Z ∈ joint r s, (∀ x ∈ U, Z.1 x = 0) ∧ ∀ y ∈ W, Z.2 y = y := by
  let D := {Z : Module.End k V × Module.End k V | Z ∈ joint r s ∧ ∀ x ∈ U, Z.1 x = 0}
  let F := fun Z : Module.End k V × Module.End k V ↦ 1 - Z.2
  suffices ∃ Z ∈ D, ∀ y ∈ W, F Z y = 0 by
    obtain ⟨Z,⟨hZ,hz⟩,he⟩ := this
    exact ⟨Z,hZ,hz,fun y hy ↦ (sub_eq_zero.mp (he _ hy)).symm⟩
  apply maximize F D ⟨0,(joint r s).zero_mem,fun _ _ ↦ rfl⟩
  rintro Z ⟨hZ,hz⟩ y hy
  have hy' : F Z y ∈ W := W.sub_mem hy (preserves hu hw hZ U.zero_mem hy).2
  obtain ⟨T,hT,ht,h₁⟩ := separate_source hr hs hu hw h₀ hy'
  have hid : F (Z+T*(1-Z)) = (1-T.2) * F Z := by
    dsimp [F]
    rw [sub_mul,one_mul,sub_add_eq_sub_sub]
  refine ⟨Z+T*(1-Z),⟨(joint r s).add_mem hZ ((joint r s).mul_mem hT
    ((joint r s).sub_mem (joint r s).one_mem hZ)),fun x hx ↦ ?_⟩,?_,?_⟩
  · change Z.1 x + T.1 (x-Z.1 x) = 0
    rw [hz x hx,sub_zero,h₁ x hx,zero_add]
  · rw [hid]
    exact LinearMap.ker_le_ker_comp (F Z) (1-T.2)
  rw [hid,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,ht,sub_self]

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.MaximalIntertwiner
section


/-! # Maximal image among all intertwiners -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable {T : Module.End k V}

theorem Map.ker (h : Map r s T) : Stable r (LinearMap.ker T) := by
  intro g v hv
  rw [LinearMap.mem_ker,h,LinearMap.mem_ker.mp hv,map_zero]

theorem Map.range (h : Map r s T) : Stable s (LinearMap.range T) := by
  rintro g _ ⟨x,rfl⟩
  exact ⟨_,h g x⟩

def MaxImage (r s : G →* Module.End k V) (T : Module.End k V) :=
  ∀ A, Map r s A → LinearMap.range T ≤ LinearMap.range A → LinearMap.range T = LinearMap.range A

theorem maximal [FiniteDimensional k V] (r s : G →* Module.End k V) :
    ∃ T, Map r s T ∧ MaxImage r s T := by
  let D := {U | ∃ T, Map r s T ∧ U = LinearMap.range T}
  have h₀ : D.Nonempty := ⟨_,0,fun g x ↦ (map_zero (s g)).symm,rfl⟩
  obtain ⟨_,⟨T,hT,rfl⟩,h⟩ := wellFounded_gt.has_min D h₀
  exact ⟨T,hT,fun A hA he ↦ he.eq_or_lt.resolve_right (h _ ⟨A,hA,rfl⟩)⟩

theorem Map.separated (h : Map r s T) (hm : MaxImage r s T) (hr : Split r)
    (hw : IsCompl (LinearMap.range T) W) : Separated r s (LinearMap.ker T) W := by
  intro A hA x hx he
  obtain ⟨P,hP,hp,hp'⟩ := hr.projection h.ker
  let B := T + A * P
  have hB : Map r s B := by
    intro g v
    change T (r g v) + A (P (r g v)) = s g (T v + A (P v))
    rw [map_add,h,hP,hA]
  have hl : LinearMap.range T ≤ LinearMap.range B := by
    rintro _ ⟨v,rfl⟩
    refine ⟨v-P v,?_⟩
    change T (v-P v) + A (P (v-P v)) = T v
    rw [map_sub T,LinearMap.mem_ker.mp (hp v),map_sub P,hp' _ (hp v),
      sub_self,map_zero,add_zero,sub_zero]
  have hy : A x ∈ LinearMap.range B := by
    refine ⟨x,?_⟩
    change T x + A (P x) = A x
    rw [hp' x hx,LinearMap.mem_ker.mp hx,zero_add]
  rw [← hm B hB hl] at hy
  have hb : A x ∈ LinearMap.range T ⊓ W := ⟨hy,he⟩
  rwa [hw.inf_eq_bot,Submodule.mem_bot] at hb

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.TraceOnComplement
section


/-! # The difference of two traces on the cokernel of an intertwiner -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable {Z : Module.End k V × Module.End k V}

variable {T : Module.End k V}

theorem Map.joint (h : Map r s T) (hZ : Z ∈ TraceCriterion.joint r s) :
    ∀ v, T (Z.1 v) = Z.2 (T v) := by
  refine by_span (P := fun Y ↦ ∀ v, T (Y.1 v) = Y.2 (T v)) hZ h
    (fun _ ↦ map_zero T) ?_ ?_
  · intro X Y hx hy v
    change T (X.1 v + Y.1 v) = X.2 (T v) + Y.2 (T v)
    rw [map_add,hx,hy]
  intro a X hx v
  change T (a • X.1 v) = a • X.2 (T v)
  rw [map_smul,hx]

variable [FiniteDimensional k V]
open LinearMap

theorem trace_project (h : IsCompl U W) :
    trace k V (project h) = (finrank k U : k) := by
  rw [project,trace_comp_comm',Submodule.linearProjOfIsCompl_comp_subtype,trace_id]

theorem complement_trace (h : IsCompl (LinearMap.range T) W)
    (he : ∀ v, T (A v) = B (T v)) (ha : ∀ v ∈ LinearMap.ker T, A v = 0)
    (hb : ∀ v ∈ W, B v = v) :
    trace k V B = trace k V A + (finrank k W : k) := by
  obtain ⟨C,hc⟩ := section_to_range T (project h) (projected h)
  have h₁ : A = (A*C)*T := by
    ext v
    have hk : v-C (T v) ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker,map_sub,hc,project_left h (mem_range_self T v),sub_self]
    exact sub_eq_zero.mp ((map_sub A _ _).symm.trans (ha _ hk))
  have h₂ : B = T*(A*C) + project h.symm := by
    ext v
    change B v = T (A (C v)) + project h.symm v
    rw [he,hc,← hb _ (projected h.symm v),← map_add,complementary]
  rw [h₂,map_add,trace_project,trace_mul_comm,← h₁]

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.BrauerNesbittCharZero
section


/-! # The Brauer–Nesbitt trace criterion in characteristic zero -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable [FiniteDimensional k V]

variable [CharZero k]

theorem trace_criterion (hr : Split r) (hs : Split s)
    (he : ∀ g, LinearMap.trace k V (r g) = LinearMap.trace k V (s g)) :
    ∃ T : V ≃ₗ[k] V, ∀ g v, T (r g v) = s g (T v) := by
  obtain ⟨T,hT,hm⟩ := maximal r s
  obtain ⟨W,hw,h⟩ := hs _ hT.range
  obtain ⟨Z,hZ,h₁,h₂⟩ := separate_all hr hs hT.ker hw (hT.separated hm hr h)
  have ht := complement_trace h (hT.joint hZ) h₁ h₂
  rw [same_trace he hZ] at ht
  have hu : (finrank k W : k) = 0 := add_left_cancel (ht.symm.trans (add_zero _).symm)
  have hw' := Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp hu)
  have hrange := h.sup_eq_top
  rw [hw',sup_bot_eq] at hrange
  have hon := LinearMap.range_eq_top.mp hrange
  exact ⟨LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hon,hon⟩,hT⟩

open SingleBlock
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ρ τ : G →* GL ι k}

omit [CharZero k] in
theorem split_action (h : Semisimple ρ.range) : Split (action.comp ρ) := by
  intro U hu
  have hs : Invariant ρ.range U := by
    rintro _ ⟨g,rfl⟩
    exact hu g
  obtain ⟨W,hw,hc⟩ := h U hs
  exact ⟨W,fun g ↦ hw _ ⟨g,rfl⟩,hc⟩

omit [CharZero k] in
theorem trace_action (g : G) :
    LinearMap.trace k (ι → k) ((action.comp ρ) g) = (ρ g).val.trace := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k ι),LinearMap.toMatrix_eq_toMatrix']
  exact congrArg Matrix.trace (LinearMap.toMatrix'_toLin' _)

theorem conjugate (hr : Semisimple ρ.range) (ht : Semisimple τ.range)
    (he : ∀ g, (ρ g).val.trace = (τ g).val.trace) :
    ∃ P : GL ι k, ∀ g, P * ρ g * P⁻¹ = τ g := by
  obtain ⟨T,hT⟩ := trace_criterion (split_action hr) (split_action ht) (fun g ↦ by
    rw [trace_action,trace_action,he])
  obtain ⟨P,hP⟩ := Matrix.GeneralLinearGroup.toLin.surjective
    (LinearMap.GeneralLinearGroup.ofLinearEquiv T)
  have heq : action P = T.toLinearMap := congrArg Units.val hP
  refine ⟨P,fun g ↦ ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply action_injective
  rw [map_mul,map_mul,heq]
  exact LinearMap.ext (hT g)

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.SemilinearSemisimple
section


/-! # Transport of semisimplicity under field and basis changes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open SingleBlock
variable {G E F ι : Type u} [Group G] [Field E] [Field F] [Fintype ι] [DecidableEq ι]
    {ρ : G →* GL ι E} {s : G →* GL ι F}

local instance pair (e : E ≃+* F) :
    RingHomInvPair (e : E →+* F) (e.symm : F →+* E) := RingHomInvPair.of_ringEquiv e
local instance reversePair (e : E ≃+* F) :
    RingHomInvPair (e.symm : F →+* E) (e : E →+* F) :=
  RingHomInvPair.symm (e : E →+* F) (e.symm : F →+* E)

theorem semilinear (σ : E ≃+* F) (f : (ι → E) ≃ₛₗ[(σ : E →+* F)] (ι → F))
    (he : ∀ g v, f (action (ρ g) v) = action (s g) (f v))
    (h : Semisimple s.range) : Semisimple ρ.range := by
  let e := Submodule.orderIsoMapComap f
  intro U hu
  have ht : Invariant s.range (e U) := by
    rintro _ ⟨g,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨_,hu _ ⟨g,rfl⟩ _ hx,he g x⟩
  obtain ⟨W,hw,hc⟩ := h _ ht
  refine ⟨e.symm W,?_,(e.isCompl_iff).mpr (by rw [e.apply_symm_apply]; exact hc)⟩
  rintro _ ⟨g,rfl⟩ x hx
  change f (action (ρ g) x) ∈ W
  rw [he]
  exact hw _ ⟨g,rfl⟩ (f x) hx

def coordinates (σ : E ≃+* F) (ι : Type u) :
    (ι → E) ≃ₛₗ[(σ : E →+* F)] (ι → F) where
  toFun x := σ ∘ x
  invFun y := σ.symm ∘ y
  left_inv x := funext fun i ↦ σ.symm_apply_apply (x i)
  right_inv x := funext fun i ↦ σ.apply_symm_apply (x i)
  map_add' x y := funext fun i ↦ map_add σ (x i) (y i)
  map_smul' a x := funext fun i ↦ map_mul σ a (x i)

theorem apply_coordinates (σ : E ≃+* F) (A : GL ι E) (x : ι → E) :
    coordinates σ ι (action A x) =
      action (GeneralLinearGroup.map σ.toRingHom A) (coordinates σ ι x) := by
  ext i
  change σ ((A.val *ᵥ x) i) = (σ.toRingHom.mapMatrix A.val *ᵥ (σ ∘ x)) i
  simp only [mulVec,dotProduct,map_sum,map_mul,RingHom.mapMatrix_apply,Matrix.map_apply,
    RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,Function.comp_apply]

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.ConjugateScalarCriterion
section


/-! # Descent of semisimplicity to the chosen algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open SingleBlock
variable {G E F ι : Type u} [Group G] [Field E] [Field F] [Fintype ι] [DecidableEq ι]
    {ρ : G →* GL ι E} {s : G →* GL ι F}

attribute [local instance] pair reversePair

theorem transport (σ : E ≃+* F) (B : GL ι F)
    (he : ∀ g, B * GeneralLinearGroup.map σ.toRingHom (ρ g) * B⁻¹ = s g)
    (h : Semisimple s.range) : Semisimple ρ.range := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (GeneralLinearGroup.toLin B)
  apply semilinear σ ((coordinates σ ι).trans e) _ h
  intro g v
  change action B (coordinates σ ι (action (ρ g) v)) = action (s g) (action B (coordinates σ ι v))
  rw [apply_coordinates,← Module.End.mul_apply,← Module.End.mul_apply,
    ← map_mul,← map_mul,mul_inv_eq_iff_eq_mul.mp (he g)]

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.LinearTraceUniqueness
section



/-! # Uniqueness by traces on the matrices of the linear factors -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Module PositiveBG TraceCriterion
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {G F : Type u} [Group G] [Field F] {n : ℕ}
    {r s : G →* Matrix (Fin n) (Fin n) F}

def asEnd (r : G →* Matrix (Fin n) (Fin n) F) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp r

theorem endTrace (r : G →* Matrix (Fin n) (Fin n) F) (g : G) :
    LinearMap.trace F (Fin n → F) (asEnd r g) = (r g).trace := by
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin n)),LinearMap.toMatrix_eq_toMatrix']
  exact congrArg Matrix.trace (LinearMap.toMatrix'_toLin' _)

theorem endSplit (h : CompletelyReducible r) : TraceCriterion.Split (asEnd r) := by
  intro U hU
  obtain ⟨V,hc,hV⟩ := h U hU
  exact ⟨V,hV,hc⟩

theorem change_of_basis [CharZero F] (hr : CompletelyReducible r) (hs : CompletelyReducible s)
    (ht : ∀ g, (r g).trace = (s g).trace) :
    ∃ B : GL (Fin n) F, basis B r = s := by
  obtain ⟨T,hT⟩ := trace_criterion (endSplit hr) (endSplit hs) (fun g ↦ by
    rw [endTrace,endTrace,ht])
  obtain ⟨B,hB⟩ := Matrix.GeneralLinearGroup.toLin.surjective
    (LinearMap.GeneralLinearGroup.ofLinearEquiv T)
  have he : toLinAlgEquiv' B.val = T.toLinearMap := congrArg Units.val hB
  refine ⟨B,MonoidHom.ext fun g ↦ ?_⟩
  have h : B.val * r g = s g * B.val := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul,map_mul,he]
    exact LinearMap.ext (hT g)
  change B.val * r g * B.inv = _
  rw [h,Matrix.mul_assoc,B.val_inv,Matrix.mul_one]

end BUFM.Isobaric

end
end


-- Positive.TraceOnAShortExactSequence
section


/-! # Trace on a short exact sequence of endomorphisms -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module F X] [Module F Y] [Module F Z]
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z]

omit [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z] in
theorem resolve (i : X →ₗ[F] Y) (p : Y →ₗ[F] Z)
    (hi : Function.Injective i) (hx : Function.Exact i p) (hp : Function.Surjective p) :
    ∃ (l : Y →ₗ[F] X) (j : Z →ₗ[F] Y),
      l ∘ₗ i = LinearMap.id ∧ p ∘ₗ j = LinearMap.id ∧ i ∘ₗ l + j ∘ₗ p = LinearMap.id := by
  obtain ⟨t,ht⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨j,hj⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hl (x) : t (i x) = x := LinearMap.congr_fun ht x
  have hr (z) : p (j z) = z := LinearMap.congr_fun hj z
  refine ⟨t ∘ₗ (LinearMap.id - j ∘ₗ p),j,?_,hj,?_⟩
  · ext x
    have h : p (i x) = 0 := (hx _).mpr ⟨x,rfl⟩
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,h,map_zero,
      sub_zero,hl]
  ext y
  have h : p (y - j (p y)) = 0 := by rw [map_sub,hr,sub_self]
  obtain ⟨x,hx'⟩ := (hx _).mp h
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.id_apply,
    ← hx',hl]
  rw [hx',sub_add_cancel]

theorem trace_exact (i : X →ₗ[F] Y) (p : Y →ₗ[F] Z)
    (hi : Function.Injective i) (hx : Function.Exact i p) (hp : Function.Surjective p)
    (a : Module.End F X) (b : Module.End F Y) (c : Module.End F Z)
    (ha : b ∘ₗ i = i ∘ₗ a) (hc : p ∘ₗ b = c ∘ₗ p) :
    LinearMap.trace F Y b = LinearMap.trace F X a + LinearMap.trace F Z c := by
  obtain ⟨l,j,hl,hj,hr⟩ := resolve i p hi hx hp
  have hd : b = (b ∘ₗ i) ∘ₗ l + (b ∘ₗ j) ∘ₗ p := by
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc,← LinearMap.comp_add,hr,LinearMap.comp_id]
  calc
    _ = LinearMap.trace F Y ((b ∘ₗ i) ∘ₗ l + (b ∘ₗ j) ∘ₗ p) := congrArg _ hd
    _ = _ := by
      rw [map_add,LinearMap.trace_comp_comm',LinearMap.trace_comp_comm' p (b ∘ₗ j),
        ha,← LinearMap.comp_assoc,hl,LinearMap.id_comp,← LinearMap.comp_assoc,hc,
        LinearMap.comp_assoc,hj,LinearMap.comp_id]

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.SubquotientsOfAWeilModule
section


/-! # A short exact sequence of finite dimensional representations -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]

structure Object (G F : Type u) [Group G] [Field F] where
  space : Type u
  [add : AddCommGroup space]
  [module : Module F space]
  [finite : FiniteDimensional F space]
  act : G →* Module.End F space

attribute [instance] Object.add Object.module Object.finite
variable {A B C : Object G F}

def Object.character (A : Object G F) (g : G) := LinearMap.trace F A.space (A.act g)

structure Iso (A B : Object G F) where
  e : A.space ≃ₗ[F] B.space
  comm : ∀ g x, e (A.act g x) = B.act g (e x)

theorem Iso.character (f : Iso A B) (g : G) : A.character g = B.character g := by
  have h : f.e.conj (A.act g) = B.act g := by
    ext x
    simp [LinearEquiv.conj_apply,f.comm]
  exact (LinearMap.trace_conj' (A.act g) f.e).symm.trans (congrArg _ h)

structure Sequence (A B C : Object G F) where
  incl : A.space →ₗ[F] B.space
  quot : B.space →ₗ[F] C.space
  inj : Function.Injective incl
  exact : Function.Exact incl quot
  onto : Function.Surjective quot
  sub : ∀ g, B.act g ∘ₗ incl = incl ∘ₗ A.act g
  lift : ∀ g, quot ∘ₗ B.act g = C.act g ∘ₗ quot

def Sequence.Splits (T : Sequence A B C) : Prop :=
  ∃ j : C.space →ₗ[F] B.space, T.quot ∘ₗ j = LinearMap.id ∧
    ∀ g, B.act g ∘ₗ j = j ∘ₗ C.act g

theorem Sequence.character (T : Sequence A B C) (g : G) :
    B.character g = A.character g + C.character g :=
  trace_exact T.incl T.quot T.inj T.exact T.onto _ _ _ (T.sub g) (T.lift g)

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.SemisimplificationBySuccessiveSubquotients
section


/-! # The character is unchanged by passage to an associated graded object -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]

/-- A finite succession of splittings, with arbitrary changes of basis.
The sections on the graded side are equivariant. No section of the
original sequence is required to be equivariant. -/
inductive Graded : Object G F → Object G F → Prop where
  | iso {A B} (e : Iso A B) : Graded A B
  | step {A B C A' B' C'} (T : Sequence A B C) (S : Sequence A' B' C')
      (hs : S.Splits) (l : Graded A A') (r : Graded C C') : Graded B B'

variable {A B C : Object G F}

theorem Graded.character (h : Graded A B) (g : G) : A.character g = B.character g := by
  induction h with
  | iso e => exact e.character g
  | step T S _ _ _ ha hb => rw [T.character,S.character,ha,hb]

def Semisimplifies (A B : Object G F) : Prop :=
  Graded A B ∧ PositiveBG.TraceCriterion.Split B.act

def Same (A B : Object G F) : Prop :=
  ∃ X Y : Object G F, Semisimplifies A X ∧ Semisimplifies B Y ∧ Nonempty (Iso X Y)

theorem Same.character (h : Same A B) (g : G) : A.character g = B.character g := by
  obtain ⟨X,Y,hX,hY,⟨e⟩⟩ := h
  rw [hX.1.character,hY.1.character,e.character]

variable {n : ℕ} {r s : G →* Matrix (Fin n) (Fin n) F}

def ofMatrix (r : G →* Matrix (Fin n) (Fin n) F) : Object G F where
  space := Fin n → F
  act := asEnd r

theorem Same.trace (h : Same (ofMatrix r) (ofMatrix s)) (g : G) :
    (r g).trace = (s g).trace := by
  rw [← endTrace,← endTrace s]
  exact h.character g

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.ACharacterSumGivesASingleBasis
section



/-! # An identity of traces on a group gives a simultaneous diagonalization -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Module
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 305000
variable {G : Type u} [Group G] {F : Type v} [Field F] {J : Type w} [Fintype J] [DecidableEq J]
    {n : ℕ} {r : G →* Matrix J J F}

theorem conjugate_characters {E : Type u} [Field E] [CharZero E]
    (s : G →* Matrix (Fin n) (Fin n) E) (hs : CompletelyReducible s)
    (χ : Fin n → G →* E) (h : ∀ g, (s g).trace = ∑ i, χ i g) :
    ∃ B : GL (Fin n) E, ∀ g, s g = B.val * diagonal (fun i ↦ χ i g) * B.inv := by
  obtain ⟨B,hB⟩ := change_of_basis (charSum.split χ) hs (fun g ↦ by
    change (diagonal _).trace = _
    rw [Matrix.trace_diagonal,h])
  exact ⟨B,fun g ↦ DFunLike.congr_fun hB.symm g⟩

end BUFM.Isobaric

end
end


-- Positive.TheSplitSequenceOfTwoWeilRepresentations
section



/-! # The equivariantly split sequence on the sum of two representations -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]
open PositiveBG.TraceCriterion
variable {A B C : Object G F}
def Object.sum (A B : Object G F) : Object G F where
  space := A.space × B.space
  act :=
    { toFun := fun g ↦ (A.act g).prodMap (B.act g)
      map_one' := by rw [map_one,map_one]; rfl
      map_mul' := by intro a b; rw [map_mul,map_mul]; rfl }

def Object.sum_sequence (A B : Object G F) : Sequence A (A.sum B) B where
  incl := LinearMap.inl _ _ _
  quot := LinearMap.snd _ _ _
  inj := by intro x y h; exact congrArg Prod.fst h
  exact := by
    rintro ⟨x,y⟩
    change y = 0 ↔ ∃ a : A.space, (a,(0:B.space)) = (x,y)
    simp [eq_comm]
  onto := fun y ↦ ⟨(0,y),rfl⟩
  sub := by
    intro g
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (map_zero (B.act g))
  lift := fun _ ↦ rfl

theorem Object.sum_sequence_splits (A B : Object G F) : (A.sum_sequence B).Splits := by
  refine ⟨LinearMap.inr F A.space B.space,rfl,?_⟩
  intro g
  apply LinearMap.ext
  intro y
  exact Prod.ext (map_zero (A.act g)) rfl

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.AComplementFromAnIntersectionAndAProjection
section


/-! # A rectangular complement in a direct sum -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]
open PositiveBG.TraceCriterion
variable {A B C : Object G F}
theorem rectangular_complement {X Y : Type u} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] (U : Submodule F (X × Y)) (S : Submodule F X)
    (T : Submodule F Y) (hS : IsCompl (U.comap (LinearMap.inl F X Y)) S)
    (hT : IsCompl (U.map (LinearMap.snd F X Y)) T) : IsCompl U (S.prod T) := by
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rintro ⟨x,y⟩ hu hm
    obtain ⟨hx,hy⟩ := Submodule.mem_prod.mp hm
    have he : y = 0 := Submodule.disjoint_def.mp hT.disjoint y ⟨_,hu,rfl⟩ hy
    subst y
    exact Prod.ext (Submodule.disjoint_def.mp hS.disjoint x hu hx) rfl
  · rintro ⟨x,y⟩ _
    obtain ⟨_,⟨⟨a,b⟩,hab,rfl⟩,t,ht,he⟩ := Submodule.mem_sup.mp
      (show y ∈ U.map (LinearMap.snd F X Y) ⊔ T by rw [hT.sup_eq_top]; trivial)
    obtain ⟨u,hu,s,hs,hh⟩ := Submodule.mem_sup.mp
      (show x - a ∈ U.comap (LinearMap.inl F X Y) ⊔ S by rw [hS.sup_eq_top]; trivial)
    refine Submodule.mem_sup.mpr ⟨_,U.add_mem hab (show (u,0) ∈ U from hu),
      (s,t),Submodule.mem_prod.mpr ⟨hs,ht⟩,?_⟩
    apply Prod.ext
    · change (a+u)+s = x
      rw [add_assoc,hh,add_sub_cancel]
    · change b + 0 + t = y
      rw [add_zero]
      exact he

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.RestrictingAndQuotientingAWeilObject
section



/-! # The exact sequence defined by an invariant subspace -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]
open PositiveBG.TraceCriterion
variable {A B C : Object G F}
def Object.sub (A : Object G F) (U : Submodule F A.space) (hU : Stable A.act U) :
    Object G F where
  space := U
  act :=
    { toFun := fun g ↦ (A.act g).restrict (p:=U) (q:=U) (hU g)
      map_one' := by
        ext x
        change A.act 1 x.val = x.val
        rw [map_one]
        rfl
      map_mul' := by
        intro a b
        ext x
        change A.act (a*b) x.val = A.act a (A.act b x.val)
        rw [map_mul]
        rfl }

def Object.quotient (A : Object G F) (U : Submodule F A.space) (hU : Stable A.act U) :
    Object G F where
  space := A.space ⧸ U
  act :=
    { toFun := fun g ↦ U.mapQ U (A.act g) (fun _ ↦ hU g _)
      map_one' := by
        apply LinearMap.ext
        intro x
        obtain ⟨v,rfl⟩ := U.mkQ_surjective x
        change U.mkQ (A.act 1 v) = U.mkQ v
        rw [map_one]
        rfl
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro x
        obtain ⟨v,rfl⟩ := U.mkQ_surjective x
        change U.mkQ (A.act (a*b) v) = U.mkQ (A.act a (A.act b v))
        rw [map_mul]
        rfl }

def Object.sequence (A : Object G F) (U : Submodule F A.space) (hU : Stable A.act U) :
    Sequence (A.sub U hU) A (A.quotient U hU) where
  incl := U.subtype
  quot := U.mkQ
  inj := U.subtype_injective
  exact := by
    intro x
    change U.mkQ x = 0 ↔ x ∈ Set.range U.subtype
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx ↦ ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  onto := U.mkQ_surjective
  sub := fun _ ↦ rfl
  lift := fun _ ↦ rfl

end BUFM.Isobaric.WeilFactors

end
end
