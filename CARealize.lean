import CoreBatch00299
import CoreBatch00513
import CoreBatch16182

/- Source CAAnnihilator.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

noncomputable def operators (r : G →* Module.End k V) :=
  Algebra.adjoin k (MonoidHom.mrange r : Set (Module.End k V))

theorem op_g (r : G →* Module.End k V) (g) : r g ∈ operators r :=
  Algebra.subset_adjoin ⟨g,rfl⟩

theorem span_op (r : G →* Module.End k V) :
    (operators r).toSubmodule = Submodule.span k (Set.range r) := by
  rw [operators,Algebra.adjoin_eq_span,Submonoid.closure_eq]
  rfl

theorem sub_op (hu : Stable r U) (ha : A ∈ operators r) (hx : x ∈ U) : A x ∈ U := by
  change A ∈ (operators r).toSubmodule at ha
  rw [span_op] at ha
  exact Submodule.span_induction (p := fun T _ ↦ T x ∈ U)
    (by rintro _ ⟨g,rfl⟩;exact hu g _ hx) (U.zero_mem)
    (fun _ _ _ _ h l ↦ U.add_mem h l) (fun a _ _ h ↦ U.smul_mem a h) ha

variable (D : Submodule k (Module.End k V))

def commonKernel : Submodule k V where
  carrier := {x | ∀ A ∈ D, A x = 0}
  zero_mem' A _ := map_zero A
  add_mem' hx hy A h := by rw [map_add,hx A h,hy A h,add_zero]
  smul_mem' a x hx A h := by rw [map_smul,hx A h,smul_zero]

def onPoint (x : V) : Submodule k V := D.map (LinearMap.applyₗ (R:=k) x)

variable {D}
structure IdealFor (r : G →* Module.End k V) (D : Submodule k (Module.End k V)) : Prop where
  small : D ≤ (operators r).toSubmodule
  left : ∀ A ∈ D, ∀ B ∈ operators r, B*A ∈ D
  right : ∀ A ∈ D, ∀ B ∈ operators r, A*B ∈ D

namespace IdealFor
variable (I : IdealFor r D)
include I

theorem ker_stable : Stable r (commonKernel D) := by
  intro g x hx A ha
  exact hx (A * r g) (I.right _ ha _ (op_g r g))

theorem orbit_stable (x : V) : Stable r (onPoint D x) := by
  rintro g _ ⟨A,ha,rfl⟩
  exact ⟨_,I.left _ ha _ (op_g r g),rfl⟩

theorem inside (hu : Stable r U) (hx : x ∈ U) : onPoint D x ≤ U := by
  rintro _ ⟨A,ha,rfl⟩
  exact sub_op hu (I.small ha) hx

theorem acts (hr : Split r) (hu : Stable r U) (hc : IsCompl U (commonKernel D))
    (hx : x ∈ U) : ∃ A ∈ D, A x = x := by
  obtain ⟨T,ht,hh⟩ := hr _ (I.orbit_stable x)
  have he := complementary hh x
  have hv : project hh.symm x ∈ U := by
    rw [eq_sub_of_add_eq' he]
    exact U.sub_mem hx (I.inside hu hx (projected hh x))
  have hk : project hh.symm x ∈ commonKernel D := by
    intro A ha
    apply Submodule.disjoint_def.mp hh.disjoint
    · rw [eq_sub_of_add_eq' he,map_sub]
      exact (onPoint D x).sub_mem ⟨A,ha,rfl⟩
        (sub_op (I.orbit_stable x) (I.small ha) (projected hh x))
    · exact sub_op ht (I.small ha) (projected hh.symm x)
  rw [Submodule.disjoint_def.mp hc.disjoint _ hv hk,add_zero] at he
  have hx' := projected hh x
  rw [he] at hx'
  exact hx'
end IdealFor

end Attach
end BUFM.LLC
end


/- Source CASeparation.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable [FiniteDimensional k V] {D : Submodule k (Module.End k V)}

namespace IdealFor
variable (I : IdealFor r D)
include I

theorem hasProjection (hr : Split r) (hu : Stable r U)
    (hc : IsCompl U (commonKernel D)) : project hc ∈ D := by
  let F : Module.End k V → Module.End k V := fun z ↦ 1-z
  have hm : ∃ z ∈ D, ∀ v ∈ U, F z v = 0 := by
    apply maximize F (D : Set _) ⟨0,D.zero_mem⟩
    intro z hz v hv
    have hu' : F z v ∈ U := U.sub_mem hv (sub_op hu (I.small hz) hv)
    obtain ⟨a,ha,he⟩ := I.acts hr hu hc hu'
    have hid : F (z+a*(1-z)) = (1-a)*F z := by
      dsimp [F]
      rw [sub_mul,one_mul,sub_add_eq_sub_sub]
    refine ⟨z+a*(1-z),D.add_mem hz (I.right _ ha _
      ((operators r).sub_mem (operators r).one_mem (I.small hz))),?_,?_⟩
    · rw [hid]
      exact LinearMap.ker_le_ker_comp (F z) (1-a)
    rw [hid,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,he,sub_self]
  obtain ⟨z,hz,he⟩ := hm
  have heq : z = project hc := by
    ext v
    have hr' : z (v - project hc v) = 0 := remaining hc v z hz
    rw [map_sub] at hr'
    exact (sub_eq_zero.mp hr').trans (sub_eq_zero.mp (he _ (projected hc v))).symm
  exact heq ▸ hz

theorem vanishes [CharZero k] (hr : Split r) (ht : ∀ z ∈ D, LinearMap.trace k V z = 0) :
    D = ⊥ := by
  obtain ⟨U,hu,hc⟩ := hr _ I.ker_stable
  have ht' := ht _ (I.hasProjection hr hu hc.symm)
  rw [trace_project,Nat.cast_eq_zero,Submodule.finrank_eq_zero] at ht'
  have he := hc.sup_eq_top
  rw [ht',sup_bot_eq] at he
  apply (Submodule.eq_bot_iff D).mpr
  intro z hz
  exact LinearMap.ext fun v ↦ (show v ∈ commonKernel D by rw [he];trivial) z hz

#print axioms vanishes
end IdealFor

noncomputable def radical (r : G →* Module.End k V) : Submodule k (Module.End k V) where
  carrier := {z | z ∈ operators r ∧ ∀ a ∈ operators r, LinearMap.trace k V (z*a) = 0}
  zero_mem' := ⟨(operators r).zero_mem,fun a _ ↦ by rw [zero_mul,map_zero]⟩
  add_mem' hx hy := ⟨(operators r).add_mem hx.1 hy.1,fun a ha ↦ by
    rw [add_mul,map_add,hx.2 a ha,hy.2 a ha,zero_add]⟩
  smul_mem' c x hx := ⟨(operators r).smul_mem hx.1 _,fun a ha ↦ by
    rw [smul_mul_assoc,map_smul,hx.2 a ha,smul_zero]⟩

theorem radical_ideal (r : G →* Module.End k V) : IdealFor r (radical r) where
  small _ hz := hz.1
  left a ha b hb := ⟨(operators r).mul_mem hb ha.1,fun c hc ↦ by
    rw [mul_assoc,LinearMap.trace_mul_comm,mul_assoc]
    exact ha.2 _ ((operators r).mul_mem hc hb)⟩
  right a ha b hb := ⟨(operators r).mul_mem ha.1 hb,fun c hc ↦ by
    rw [mul_assoc]
    exact ha.2 _ ((operators r).mul_mem hb hc)⟩

theorem linear_test [CharZero k] (hr : Split r) (ha : A ∈ operators r)
    (h : ∀ g, LinearMap.trace k V (A * r g) = 0) : A = 0 := by
  have hu := (radical_ideal r).vanishes hr fun z hz ↦ by
    simpa only [mul_one] using hz.2 _ (operators r).one_mem
  have he : A ∈ radical r := by
    refine ⟨ha,?_⟩
    intro B hb
    change B ∈ (operators r).toSubmodule at hb
    rw [span_op] at hb
    induction hb using Submodule.span_induction with
    | mem B hm => obtain ⟨g,rfl⟩ := hm;exact h g
    | zero => rw [mul_zero,map_zero]
    | add _ _ _ _ hx hy => rw [mul_add,map_add,hx,hy,zero_add]
    | smul c _ _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]
  rwa [hu,Submodule.mem_bot] at he

#print axioms linear_test

end Attach
end BUFM.LLC
end


/- Source CATranslates.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable [FiniteDimensional k V] [CharZero k]

noncomputable def traceForm (r : G →* Module.End k V) (g : G) :
    Module.Dual k (operators r).toSubmodule :=
  (LinearMap.trace k V).comp ((LinearMap.mulRight k (r g)).comp (operators r).toSubmodule.subtype)

theorem trace_total (hr : Split r) :
    Submodule.span k (Set.range (traceForm r)) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro φ hφ
  obtain ⟨z,rfl⟩ := (Module.evalEquiv k (operators r).toSubmodule).surjective φ
  have h : z.val = 0 := linear_test hr z.prop fun g ↦
    (Submodule.mem_dualAnnihilator _).mp hφ _ (Submodule.subset_span ⟨g,rfl⟩)
  have hz : z = 0 := Subtype.ext h
  rw [hz,map_zero]

theorem translate_span (hr : Split r) (ℓ : Module.Dual k (Module.End k V)) :
    (fun g ↦ ℓ (r g)) ∈ Submodule.span k (Set.range (fun a : G ↦
        fun g ↦ LinearMap.trace k V (r (g*a)))) := by
  let c : G → (operators r).toSubmodule := fun g ↦ ⟨_,op_g r g⟩
  let S : Set (G → k) := Set.range (fun a : G ↦ fun g ↦ LinearMap.trace k V (r (g*a)))
  have h (φ : Module.Dual k (operators r).toSubmodule)
      (hp : φ ∈ Submodule.span k (Set.range (traceForm r))) :
      (fun g ↦ φ (c g)) ∈ Submodule.span k S := by
    induction hp using Submodule.span_induction with
    | mem φ hm =>
      obtain ⟨a,rfl⟩ := hm
      apply Submodule.subset_span
      refine ⟨a,funext fun g ↦ ?_⟩
      dsimp only
      rw [map_mul]
      rfl
    | zero => exact (Submodule.span k S).zero_mem
    | add _ _ _ _ hx hy => exact (Submodule.span k S).add_mem hx hy
    | smul a _ _ hx => exact (Submodule.span k S).smul_mem a hx
  exact h (ℓ.comp (operators r).toSubmodule.subtype) (by rw [trace_total hr];trivial)

open SingleBlock
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ρ : G →* GL ι k}

theorem entries_in_translates (hr : Semisimple ρ.range) (i j : ι) :
    (fun g ↦ (ρ g).val i j) ∈
      Submodule.span k (Set.range (fun a : G ↦ fun g ↦ (ρ (g*a)).val.trace)) := by
  have h := translate_span (split_action hr)
    ((Matrix.entryLinearMap k k i j).comp Matrix.toLin'.symm.toLinearMap)
  simp only [trace_action] at h
  have he : (fun g ↦ (ρ g).val i j) = (fun g ↦
      ((Matrix.entryLinearMap k k i j).comp Matrix.toLin'.symm.toLinearMap) ((action.comp ρ) g)) := by
    ext g
    change (ρ g).val i j = (Matrix.toLin'.symm (Matrix.toLin' (ρ g).val)) i j
    rw [LinearEquiv.symm_apply_apply]
  rw [he]
  exact h

#print axioms entries_in_translates

end Attach
end BUFM.LLC
end


/- Source CAContinuous.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

open SingleBlock
variable [CharZero k] {ι : Type u} [Fintype ι] [DecidableEq ι] {ρ : G →* GL ι k}

theorem semisimple_iff : Semisimple ρ.range ↔ Split (action.comp ρ) := by
  refine ⟨split_action,?_⟩
  intro h U hu
  obtain ⟨W,hw,hc⟩ := h U (fun g ↦ hu _ ⟨g,rfl⟩)
  refine ⟨W,?_,hc⟩
  rintro _ ⟨g,rfl⟩
  exact hw g

open Isobaric.WeilFactors

theorem split_realization (ρ : G →* GL ι k) :
    ∃ σ : G →* GL ι k, Semisimple σ.range ∧ ∀ g, (σ g).val.trace = (ρ g).val.trace := by
  let X : Object G k := ⟨ι → k,action.comp ρ⟩
  obtain ⟨Y,hY⟩ := X.graded_exists
  have he := hY.1.character 1
  rw [Object.character,Object.character,map_one X.act,map_one Y.act,LinearMap.trace_one,LinearMap.trace_one] at he
  let e := LinearEquiv.ofFinrankEq Y.space X.space (Nat.cast_injective (R:=k) he.symm)
  let i := Iso.move (A:=Y) (B:=X) e
  let f : G →* Module.End k (ι → k) := (Y.moved X e).act
  let σ : G →* GL ι k :=
    Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp f.toHomUnits
  have hm : action.comp σ = f := by
    ext g : 1
    exact congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply (f.toHomUnits g))
  refine ⟨σ,?_,?_⟩
  · rw [semisimple_iff,hm]
    exact i.push_split hY.2
  intro g
  rw [← trace_action,← trace_action (ρ:=ρ),hm]
  exact ((hY.1.character g).trans (i.character g)).symm

variable [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace G] [ContinuousMul G]

theorem continuous_of_trace (hs : Semisimple ρ.range) (h : Continuous fun g ↦ (ρ g).val.trace) :
    Continuous fun g ↦ (ρ g).val := by
  apply continuous_matrix
  intro i j
  have hm := entries_in_translates hs i j
  generalize (fun g ↦ (ρ g).val i j) = f at hm ⊢
  induction hm using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨a,rfl⟩ := hφ
    exact h.comp (continuous_id.mul continuous_const)
  | zero => exact continuous_const
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul c _ _ hx => exact continuous_const.mul hx

theorem continuous_realization (ρ : G →* GL ι k) (h : Continuous fun g ↦ (ρ g).val.trace) :
    ∃ σ : G →* GL ι k, Semisimple σ.range ∧
      (Continuous fun g ↦ (σ g).val) ∧ ∀ g, (σ g).val.trace = (ρ g).val.trace := by
  obtain ⟨σ,hs,he⟩ := split_realization ρ
  exact ⟨σ,hs,continuous_of_trace hs (by simp only [he];exact h),he⟩

#print axioms continuous_realization

end Attach
end BUFM.LLC
end


/- Source CAUltralimit.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

open Filter
namespace Precision
variable {R : Type u} [CommRing R] (I : Ideal R)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {H : Type u} [Group H]

noncomputable def tailLimit : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

instance nontrivial_U : tailLimit.NeBot := by unfold tailLimit;infer_instance

theorem deep (m : ℕ) : ∀ᶠ n in tailLimit, m ≤ n :=
  (Ultrafilter.of_le atTop) (eventually_ge_atTop m)

theorem finite_choice {X : Type u} [Finite X] (f : ℕ → X) :
    ∃ x, ∀ᶠ n in tailLimit, f n = x := by
  by_contra h
  have he : ∀ᶠ n in tailLimit, ∀ x : X, f n ≠ x := by
    rw [eventually_all]
    intro x
    exact not_frequently.mp fun hh ↦ h ⟨x,Ultrafilter.frequently_iff_eventually.mp hh⟩
  obtain ⟨n,hn⟩ := he.exists
  exact hn _ rfl

abbrev q (m : ℕ) := Ideal.Quotient.mk (I^m)
abbrev down {m n : ℕ} (h : m ≤ n) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (I:=I) h)

theorem down_q {m n : ℕ} (h : m ≤ n) (x : R) : down I h (q I n x) = q I m x :=
  Ideal.Quotient.factor_mk _ _

theorem mod_iff (x y : R) (m : ℕ) :
    x ≡ y [SMOD (I^m • ⊤ : Submodule R R)] ↔ q I m x = q I m y := by
  rw [SModEq.sub_mem,Ideal.Quotient.eq]
  change x-y ∈ (I^m • (⊤ : Ideal R)) ↔ _
  rw [Ideal.smul_eq_mul,Ideal.mul_top]

variable [IsAdicComplete I R]

theorem separate {x y : R} (h : ∀ m, q I m x = q I m y) : x = y := by
  apply sub_eq_zero.mp
  refine IsHausdorff.haus (I:=I) inferInstance _ ?_
  intro m
  rw [mod_iff,map_sub,h m,sub_self,map_zero]

theorem ultrapoint (hf : ∀ m : ℕ, Finite (R ⧸ I^m)) (f : ℕ → R) :
    ∃ a : R, ∀ m, ∀ᶠ n in tailLimit, q I m (f n) = q I m a := by
  have ht (m : ℕ) : ∃ a : R, ∀ᶠ n in tailLimit, q I m (f n) = q I m a := by
    haveI := hf m
    obtain ⟨x,hx⟩ := finite_choice fun n ↦ q I m (f n)
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a,hx⟩
  choose b hb using ht
  have hc {i j : ℕ} (h : i ≤ j) : b i ≡ b j [SMOD (I^i • ⊤ : Submodule R R)] := by
    rw [mod_iff]
    obtain ⟨n,hi,hj⟩ := ((hb i).and (hb j)).exists
    rw [← hi,← down_q I h,hj,down_q]
  obtain ⟨a,ha⟩ := IsPrecomplete.prec (I:=I) inferInstance hc
  refine ⟨a,fun m ↦ ?_⟩
  exact (hb m).mono fun n hn ↦ hn.trans ((mod_iff I _ _ m).mp (ha m))

#print axioms ultrapoint

end Precision
end Attach
end BUFM.LLC
end


/- Source CALimit.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

open Filter
namespace Precision
variable {R : Type u} [CommRing R] (I : Ideal R)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {H : Type u} [Group H]

theorem map_trace {L : Type u} [CommRing L] (f : R →+* L) (a : Matrix ι ι R) :
    (f.mapMatrix a).trace = f a.trace := by
  simp only [trace,diag_apply,RingHom.mapMatrix_apply,Matrix.map_apply,map_sum]

theorem down_matrix {n m : ℕ} (h : m ≤ n) (a : Matrix ι ι R) :
    (down I h).mapMatrix ((q I n).mapMatrix a) = (q I m).mapMatrix a := by
  ext i j
  exact down_q I h _

theorem lift_matrix (m : ℕ) (a : Matrix ι ι (R ⧸ I^m)) :
    ∃ b : Matrix ι ι R, (q I m).mapMatrix b = a := by
  choose f hf using fun x : R ⧸ I^m ↦ Ideal.Quotient.mk_surjective x
  exact ⟨a.map f,Matrix.ext fun i j ↦ hf _⟩

variable [IsAdicComplete I R]

theorem sep_matrix {a b : Matrix ι ι R}
    (h : ∀ m, (q I m).mapMatrix a = (q I m).mapMatrix b) : a = b := by
  ext i j
  exact separate I fun m ↦ congrArg (fun z ↦ z i j) (h m)

theorem limits (hf : ∀ m : ℕ, Finite (R ⧸ I^m))
    (s : ∀ m, H →* GL ι (R ⧸ I^m)) :
    ∃ ρ : H →* GL ι R, ∀ g m,
      ∀ᶠ n in tailLimit, ∀ h : m ≤ n,
        (down I h).mapMatrix (s n g).val = (q I m).mapMatrix (ρ g).val := by
  choose X hx using fun (n : ℕ) g ↦ lift_matrix I n (s n g).val
  choose f hf' using fun (g : H) i j ↦ ultrapoint I hf (fun n ↦ X n g i j)
  let a : H → Matrix ι ι R := fun g ↦ Matrix.of (f g)
  have he (g : H) (m : ℕ) :
      ∀ᶠ n in tailLimit, ∀ h : m ≤ n,
        (down I h).mapMatrix (s n g).val = (q I m).mapMatrix (a g) := by
    have ht : ∀ᶠ n in tailLimit, ∀ i j : ι,
        q I m (X n g i j) = q I m (f g i j) :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hf' g i j m
    filter_upwards [ht] with n hn h
    rw [← hx,down_matrix]
    exact Matrix.ext hn
  have h1 : a 1 = 1 := by
    apply sep_matrix I
    intro m
    obtain ⟨n,hn,hh⟩ := ((deep m).and (he 1 m)).exists
    rw [← hh hn,map_one,Units.val_one,map_one,map_one]
  have hmul (g h : H) : a (g*h) = a g * a h := by
    apply sep_matrix I
    intro m
    obtain ⟨n,hn,hh,hg,hk⟩ := ((deep m).and ((he (g*h) m).and ((he g m).and (he h m)))).exists
    rw [← hh hn,map_mul (s n),Units.val_mul,map_mul,hg hn,hk hn,map_mul]
  let X' : H →* Matrix ι ι R := ⟨⟨a,h1⟩,hmul⟩
  exact ⟨X'.toHomUnits,he⟩

#print axioms limits

end Precision
end Attach
end BUFM.LLC
end


/- Source CACheb.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

open Filter
namespace Precision
variable {R : Type u} [CommRing R] (I : Ideal R)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {H : Type u} [Group H]

open Primes Reduction SinglePlace SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {K : Type u} [Field K] [NumberField K]
   {T : Set (Place K)} {a : Place K → R}
   {s : ∀ m, GK K →* GL ι (R ⧸ I ^ m)}

theorem reference_conj (C : Chebotarev K) (hT : T.Finite)
    (f : GK K →* H) (hf : IsLocallyConstant f) (g : GK K) :
    ∃ v : Place K, v ∉ T ∧ ∃ w : H, w * f g * w⁻¹ = f (reference v).φ⁻¹ := by
  haveI := compact_galois (K:=K)
  haveI : Finite f.range := hf.range_finite.to_subtype
  have hm : IsLocallyConstant f.rangeRestrict := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact (hf.eventually_eq x).mono fun y hy ↦ Subtype.ext hy
  obtain ⟨v,hv,_,_,he⟩ := C f.rangeRestrict f.rangeRestrict_surjective hm
    (f.rangeRestrict g⁻¹) T ∅ hT Set.finite_empty
  have hc : IsConj (f.rangeRestrict g⁻¹) (f.rangeRestrict (reference v).φ) := by
    change f.rangeRestrict (reference v).φ ∈ {x | IsConj _ x}
    rw [← he]
    exact ⟨reference v,rfl,rfl⟩
  obtain ⟨z,hz⟩ := isConj_iff.mp hc
  refine ⟨v,hv,z.val,?_⟩
  have hz' : z.val * f g⁻¹ * z.val⁻¹ = f (reference v).φ := congrArg Subtype.val hz
  rw [map_inv,← hz',map_inv]
  simp only [_root_.mul_inv_rev,inv_inv,mul_assoc]

theorem conj_trace (a b c : GL ι R) (h : c * a * c⁻¹ = b) :
    b.val.trace = a.val.trace := by
  rw [← h,Units.val_mul,Units.val_mul,Matrix.trace_mul_cycle,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]

theorem congruence (C : Chebotarev K) (hT : T.Finite)
    {S : Type u} [CommRing S] (j : R →+* S)
    (r : GK K →* GL ι R) (t : GK K →* GL ι S)
    (hr : IsLocallyConstant r) (ht : IsLocallyConstant t)
    (h : ∀ v ∉ T, j (r (reference v).φ⁻¹).val.trace = (t (reference v).φ⁻¹).val.trace)
    (g : GK K) : j (r g).val.trace = (t g).val.trace := by
  obtain ⟨v,hv,z,hz⟩ := reference_conj C hT (r.prod t) (hr.prodMk ht) g
  have hr' : z.1 * r g * z.1⁻¹ = r (reference v).φ⁻¹ := congrArg Prod.fst hz
  have ht' : z.2 * t g * z.2⁻¹ = t (reference v).φ⁻¹ := congrArg Prod.snd hz
  rw [← conj_trace _ _ _ hr',← conj_trace _ _ _ ht']
  exact h v hv

#print axioms congruence

end Precision
end Attach
end BUFM.LLC
end


/- Source CACoherence.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

open Filter
namespace Precision
variable {R : Type u} [CommRing R] (I : Ideal R)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {H : Type u} [Group H]

open Primes Reduction SinglePlace SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {K : Type u} [Field K] [NumberField K]
   {T : Set (Place K)} {a : Place K → R}
   {s : ∀ m, GK K →* GL ι (R ⧸ I ^ m)}

structure Samples (T : Set (Place K)) (a : Place K → R)
    (s : ∀ m, GK K →* GL ι (R ⧸ I^m)) : Prop where
  finite : T.Finite
  lc : ∀ m, IsLocallyConstant (s m)
  sample : ∀ v ∉ T, ∀ m, (s m (reference v).φ⁻¹).val.trace = q I m (a v)

namespace Samples
variable {I} (hs : Samples I T a s) (C : Chebotarev K)
include hs C

theorem coherent {m n : ℕ} (h : m ≤ n) (g : GK K) :
    down I h ((s n g).val.trace) = (s m g).val.trace := by
  refine congruence C hs.finite (down I h) (s n) (s m) (hs.lc n) (hs.lc m) ?_ g
  intro v hv
  rw [hs.sample v hv,hs.sample v hv,down_q]

theorem lift [IsAdicComplete I R] (hf : ∀ m : ℕ, Finite (R ⧸ I^m)) :
    ∃ ρ : GK K →* GL ι R, ∀ g m, q I m ((ρ g).val.trace) = (s m g).val.trace := by
  obtain ⟨ρ,hρ⟩ := limits I hf s
  refine ⟨ρ,fun g m ↦ ?_⟩
  obtain ⟨n,hn,he⟩ := ((deep m).and (hρ g m)).exists
  rw [← map_trace,← he hn,map_trace,hs.coherent C hn]

#print axioms lift
end Samples

theorem continuous_by_levels [TopologicalSpace R] [CompactSpace R] [IsAdicComplete I R]
    [TopologicalSpace H] (ho : ∀ m, IsLocallyConstant (q I m)) {t : H → R}
    (ht : ∀ m, IsLocallyConstant (q I m ∘ t)) : Continuous t := by
  letI (m : ℕ) : TopologicalSpace (R ⧸ I^m) := ⊥
  letI (m : ℕ) : DiscreteTopology (R ⧸ I^m) := ⟨rfl⟩
  let b : R → (∀ m : ℕ, R ⧸ I^m) := fun x m ↦ q I m x
  have hb : Continuous b := continuous_pi fun m ↦ (ho m).continuous
  have hi : Function.Injective b := fun _ _ h ↦ separate I fun m ↦ congrFun h m
  exact (hb.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    (continuous_pi fun m ↦ (ht m).continuous)

end Precision
end Attach
end BUFM.LLC
end


/- Source CARealize.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

open Filter
namespace Precision
variable {R : Type u} [CommRing R] (I : Ideal R)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {H : Type u} [Group H]

open Primes Reduction SinglePlace SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {K : Type u} [Field K] [NumberField K]
   {T : Set (Place K)} {a : Place K → R}
   {s : ∀ m, GK K →* GL ι (R ⧸ I ^ m)}

theorem closed_fiber [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [I.IsPrincipal] (z : R ⧸ I) : IsClosed ((Ideal.Quotient.mk I) ⁻¹' {z}) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  let d := Submodule.IsPrincipal.generator I
  have hd : Ideal.span {d} = I := Submodule.IsPrincipal.span_singleton_generator I
  have he : (Ideal.Quotient.mk I) ⁻¹' {Ideal.Quotient.mk I a} =
      Set.range (fun t ↦ d*t + a) := by
    ext y
    rw [Set.mem_preimage,Set.mem_singleton_iff,Ideal.Quotient.eq]
    constructor
    · intro h
      rw [← hd,Ideal.mem_span_singleton] at h
      obtain ⟨t,ht⟩ := h
      exact ⟨t,by dsimp only;rw [← ht,sub_add_cancel]⟩
    · rintro ⟨t,rfl⟩
      rw [← hd,Ideal.mem_span_singleton,add_sub_cancel_right]
      exact dvd_mul_right _ _
  rw [he]
  exact (isCompact_range ((continuous_const.mul continuous_id).add continuous_const)).isClosed

theorem locally_constant [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [I.IsPrincipal] [Finite (R ⧸ I)] : IsLocallyConstant (Ideal.Quotient.mk I) := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro z
  let T := {w : R ⧸ I // w ≠ z}
  have hc : IsClosed (⋃ w : T, (Ideal.Quotient.mk I) ⁻¹' {w.val}) :=
    isClosed_iUnion_of_finite (fun w ↦ closed_fiber I w.val)
  have he : ⋃ w : T, (Ideal.Quotient.mk I) ⁻¹' {w.val} =
      ((Ideal.Quotient.mk I) ⁻¹' {z})ᶜ := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_compl_iff]
    exact ⟨fun ⟨w,h⟩ ↦ h.symm ▸ w.prop,fun h ↦ ⟨⟨_,h⟩,rfl⟩⟩
  rwa [he,isClosed_compl_iff] at hc

open IsLocalRing SingleBlock
variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero k] [TopologicalSpace k] [IsTopologicalRing k]

theorem all_finite (m : ℕ) : Finite (R ⧸ maximalIdeal R ^ m) :=
  Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) m

theorem realize (C : Chebotarev K) (j : R →+* k) (hj : Continuous j)
    {t : ∀ m, GK K →* GL ι (R ⧸ maximalIdeal R ^ m)}
    (h : Samples (maximalIdeal R) T a t) :
    ∃ σ : GK K →* GL ι k, Semisimple σ.range ∧ (Continuous fun g ↦ (σ g).val) ∧
      (∀ v ∉ T, (σ (reference v).φ⁻¹).val.trace = j (a v)) ∧
      ∀ g, ∃ b : R, (σ g).val.trace = j b ∧
        ∀ m, q (maximalIdeal R) m b = (t m g).val.trace := by
  haveI := top_group (K:=K)
  obtain ⟨r,hr⟩ := h.lift C all_finite
  have ht : Continuous (fun g ↦ (r g).val.trace) := by
    apply continuous_by_levels (maximalIdeal R)
    · intro m
      haveI : Finite (R ⧸ maximalIdeal R ^ m) := all_finite _
      exact locally_constant _
    · intro m
      simp only [Function.comp_def,hr]
      exact (h.lc m).comp (fun z ↦ z.val.trace)
  let r' := (Matrix.GeneralLinearGroup.map j).comp r
  have he (g : GK K) : (r' g).val.trace = j (r g).val.trace := map_trace j (r g).val
  obtain ⟨σ,hs,hc,ht'⟩ := continuous_realization r' (by simp only [he];exact hj.comp ht)
  refine ⟨σ,hs,hc,?_,fun g ↦ ⟨_,(ht' g).trans (he g),hr g⟩⟩
  intro z hz
  rw [ht',he]
  exact congrArg j (separate (maximalIdeal R) (fun m ↦ (hr _ m).trans (h.sample z hz m)))

#print axioms realize

end Precision
end Attach
end BUFM.LLC
end

