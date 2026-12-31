import CARealize
import CoreBatch00299
import CoreBatch00513
import CoreBatch00604
import CoreBatch10105
import CoreBatch10911

/- Source CCPrimitive.lean -/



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
open PositiveBG PositiveBG.DeligneSL.Chains Isobaric.WeilFactors
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
   {G : Type v} [Group G] {r : G →* Module.End k V} {N : Module.End k V}
   {q : G →* kˣ} {j : ℕ}

noncomputable def traceOn (P : Submodule k V) (f : End k V) : k :=
  if h : ∀ x ∈ P, f x ∈ P then LinearMap.trace k P (f.restrict h) else 0

theorem traceOn_eq {P : Submodule k V} {f : End k V} (h : ∀ x ∈ P, f x ∈ P) :
    traceOn P f = LinearMap.trace k P (f.restrict h) := dif_pos h

abbrev kTrace (N : End k V) (j : ℕ) (f : End k V) := traceOn (K N j) f

theorem mem_step {x : V} : N x ∈ K N j ↔ x ∈ K N (j+1) := by
  rw [LinearMap.mem_ker,LinearMap.mem_ker,pow_succ,End.mul_apply]

namespace Prim

variable (P : Primitive N r j)

abbrev Middle := K N j × K N (j+2) × P.U

noncomputable def inject : K N (j+1) →ₗ[k] Middle P where
  toFun z := (⟨-N z,(K N j).neg_mem (mem_step.mpr z.2)⟩,
    ⟨z,K_le N _ z.2⟩,0)
  map_add' z w := by
    ext <;> simp [add_comm]
  map_smul' t z := by
    ext <;> simp

noncomputable def drop : Middle P →ₗ[k] K N (j+1) where
  toFun xyz := ⟨xyz.1.val + N xyz.2.1.val + xyz.2.2.val,
    (K N _).add_mem ((K N _).add_mem (K_le N _ xyz.1.2)
      (mem_step.mpr xyz.2.1.2)) (P.inside xyz.2.2.2)⟩
  map_add' z w := by
    ext
    simp
    abel
  map_smul' t z := by
    ext
    simp [smul_add]

theorem inject_inj : Function.Injective (inject P) := by
  intro x y e
  exact Subtype.ext (congrArg (fun w : Middle P ↦ w.2.1.val) e)

theorem drop_surj : Function.Surjective (drop P) := by
  intro z
  obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp (show z.val ∈ lower N j ⊔ P.U by
    rw [P.span]
    exact z.2)
  obtain ⟨x,hx,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨y,rfl⟩ := hb.1
  exact ⟨(⟨x,hx⟩,⟨y,mem_step.mp hb.2⟩,⟨w,hw⟩),Subtype.ext e⟩

theorem exact_seq : Function.Exact (inject P) (drop P) := by
  rintro ⟨x,y,w⟩
  constructor
  · intro h
    have e : x.val + N y.val + w.val = 0 := congrArg Subtype.val h
    have hw : w.val = 0 := by
      refine Submodule.disjoint_def.mp P.independent _ ?_ w.2
      rw [eq_neg_of_add_eq_zero_right e]
      exact (lower N j).neg_mem
        (Submodule.add_mem_sup x.2 ⟨⟨y.val,rfl⟩,mem_step.mpr y.2⟩)
    rw [hw,add_zero] at e
    have ex := eq_neg_of_add_eq_zero_left e
    have ey : y.val ∈ K N (j+1) := by
      apply mem_step.mp
      rw [eq_neg_of_add_eq_zero_right e]
      exact (K N j).neg_mem x.2
    exact ⟨⟨y.val,ey⟩,Prod.ext (Subtype.ext ex.symm)
      (Prod.ext (Subtype.ext rfl) (Subtype.ext hw.symm))⟩
  · rintro ⟨v,hv⟩
    rw [← hv]
    apply Subtype.ext
    change -N v.val + N v.val + (0:V) = 0
    simp

end Prim

end Attach
end BUFM.LLC
end


/- Source CCCharacter.lean -/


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
open PositiveBG PositiveBG.DeligneSL.Chains Isobaric.WeilFactors
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
   {G : Type v} [Group G] {r : G →* Module.End k V} {N : Module.End k V}
   {q : G →* kˣ} {j : ℕ}

namespace Prim
variable (P : Primitive N r j) (h : covariance r N q) (g : G)

noncomputable def restrictK (h : covariance r N q) (g : G) (i : ℕ) : End k (K N i) :=
  (r g).restrict (h.kernel i g)

noncomputable def left (h : covariance r N q) (g : G) (j : ℕ) : End k (K N (j+1)) :=
  (q g).val ^ 2 • restrictK h g (j+1)

noncomputable def middle (P : Primitive N r j) (h : covariance r N q) (g : G) :
    End k (Middle P) :=
  (restrictK h g j).prodMap ((left h g (j+1)).prodMap ((r g).restrict (P.inv g)))

theorem equiv_i :
    middle P h g ∘ₗ inject P = inject P ∘ₗ left h g j := by
  apply LinearMap.ext
  intro z
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext rfl) ?_)
  · change r g (-N z.val) = -N ((q g).val ^ 2 • r g z.val)
    rw [map_neg,h g,map_smul]
  · change ((r g).restrict (P.inv g)) 0 = 0
    rw [map_zero]

theorem equiv_p : drop P ∘ₗ middle P h g = restrictK h g (j+1) ∘ₗ drop P := by
  apply LinearMap.ext
  rintro ⟨x,y,z⟩
  apply Subtype.ext
  change r g x.val + N ((q g).val ^ 2 • r g y.val) + r g z.val =
    r g (x.val + N y.val + z.val)
  rw [map_add,map_add,map_smul,h g]

include h in
theorem formula :
    traceOn P.U (r g) = (kTrace N (j+1) (r g) - kTrace N j (r g)) -
      (q g).val ^ 2 * (kTrace N (j+2) (r g) - kTrace N (j+1) (r g)) := by
  have e := trace_exact (inject P) (drop P) (inject_inj P) (exact_seq P) (drop_surj P)
    (left h g j) (middle P h g) (restrictK h g (j+1)) (equiv_i P h g) (equiv_p P h g)
  rw [middle,LinearMap.trace_prodMap',LinearMap.trace_prodMap',left,left,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  unfold kTrace
  rw [traceOn_eq (P.inv g),traceOn_eq (h.kernel _ g),traceOn_eq (h.kernel _ g),
    traceOn_eq (h.kernel _ g)]
  unfold restrictK at e
  linear_combination e

end Prim

#print axioms Prim.formula

end Attach
end BUFM.LLC
end


/- Source CCSplit.lean -/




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
open PositiveBG PositiveBG.DeligneSL.Chains Isobaric.WeilFactors
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
   {G : Type v} [Group G] {r : G →* Module.End k V} {N : Module.End k V}
   {q : G →* kˣ} {j : ℕ}

open WD
theorem joint_iso {A B : Rep G} (hA : split A.r) (hB : split B.r)
    (h : ∀ g, LinearMap.trace ℂ A.E (A.r g) = LinearMap.trace ℂ B.E (B.r g)) :
    Nonempty (Rep.Iso A B) := by
  let f := A.r.toHomUnits.prod B.r.toHomUnits
  let X : Object f.range ℂ := ⟨A.E,
    (Units.coeHom _).comp ((MonoidHom.fst _ _).comp f.range.subtype)⟩
  let Y : Object f.range ℂ := ⟨B.E,
    (Units.coeHom _).comp ((MonoidHom.snd _ _).comp f.range.subtype)⟩
  have hx : TraceCriterion.Split X.act := by
    intro U hu
    obtain ⟨W,hw,hc⟩ := hA U (fun g ↦ hu (f.rangeRestrict g))
    refine ⟨W,?_,hc⟩
    rintro ⟨_,g,rfl⟩
    exact hw g
  have hy : TraceCriterion.Split Y.act := by
    intro U hu
    obtain ⟨W,hw,hc⟩ := hB U (fun g ↦ hu (f.rangeRestrict g))
    refine ⟨W,?_,hc⟩
    rintro ⟨_,g,rfl⟩
    exact hw g
  obtain ⟨e⟩ := split_iso (A:=X) (B:=Y) hx hy (by rintro ⟨_,g,rfl⟩; exact h g)
  exact ⟨e.e,fun g ↦ e.comm (f.rangeRestrict g)⟩

theorem on_equiv {A B : Rep G} (e : Rep.Iso A B) {P : Submodule ℂ A.E} {Q : Submodule ℂ B.E}
    (hs : stable A.r P) (ht : stable B.r Q) (he : ∀ x, e.e x ∈ Q ↔ x ∈ P) (g : G) :
    traceOn P (A.r g) = traceOn Q (B.r g) := by
  let f : P ≃ₗ[ℂ] Q := {
    toFun x := ⟨e.e x,(he _).mpr x.2⟩
    map_add' x y := Subtype.ext (map_add e.e x.val y.val)
    map_smul' t x := Subtype.ext (map_smul e.e t x.val)
    invFun y := ⟨e.e.symm y,(he _).mp (by rw [LinearEquiv.apply_symm_apply]; exact y.2)⟩
    left_inv x := Subtype.ext (e.e.symm_apply_apply x)
    right_inv y := Subtype.ext (e.e.apply_symm_apply y) }
  rw [traceOn_eq (hs g),traceOn_eq (ht g),← LinearMap.trace_conj' _ f]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := f.surjective y
  change f (((A.r g).restrict (hs g)) (f.symm (f x))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext (e.law g x.val)

theorem k_equiv {A B : Pair G} (e : Pair.Iso A B) {q : G →* ℂˣ}
    (ha : covariance A.r A.N q) (hb : covariance B.r B.N q) (j : ℕ) (g : G) :
    kTrace A.N j (A.r g) = kTrace B.N j (B.r g) := by
  refine on_equiv e.toIso (ha.kernel j) (hb.kernel j) ?_ g
  intro x
  have hx : e.e ((A.N^j) x) = (B.N^j) (e.e x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,e.mon,ih]
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← hx]
  exact map_eq_zero_iff e.e e.e.injective

end Attach
end BUFM.LLC
end


/- Source CBInverse.lean -/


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

/-- Left and right inverses for one operator on its support, taken inside
the image algebra, with no absolute irreducibility hypothesis. -/
noncomputable def cyclic (r : G →* Module.End k V) (v : V) : Submodule k V :=
  (operators r).toSubmodule.map (LinearMap.applyₗ (R:=k) v)

theorem cyclic_stable (v : V) : Stable r (cyclic r v) := by
  rintro g _ ⟨b,hb,rfl⟩
  exact ⟨_,(operators r).mul_mem (op_g r g) hb,rfl⟩

theorem preimage_in_cyclic (hr : Split r) (ha : A ∈ operators r)
    (hv : x ∈ LinearMap.range A) : ∃ B ∈ operators r, A (B x) = x := by
  obtain ⟨w,rfl⟩ := hv
  obtain ⟨W,hw,hc⟩ := hr _ (cyclic_stable (A w))
  obtain ⟨B,hB,hb⟩ := projected hc w
  change B (A w) = TraceCriterion.project hc w at hb
  refine ⟨B,hB,?_⟩
  have h : A (w - TraceCriterion.project hc w) = 0 := by
    apply Submodule.disjoint_def.mp hc.disjoint
    · rw [map_sub]
      exact (cyclic r (A w)).sub_mem ⟨1,(operators r).one_mem,rfl⟩
        (sub_op (cyclic_stable _) ha (projected hc _))
    · exact sub_op hw ha (remaining hc _)
  rw [map_sub,sub_eq_zero] at h
  exact (congrArg A hb).trans h.symm

variable [FiniteDimensional k V]

theorem generalized_inverse (hr : Split r) (ha : A ∈ operators r) :
    ∃ B ∈ operators r, A * B * A = A := by
  let F := fun z : Module.End k V ↦ 1 - A * z
  have he : ∃ z ∈ operators r, ∀ x ∈ LinearMap.range A, F z x = 0 := by
    apply maximize F (operators r : Set _) ⟨0,(operators r).zero_mem⟩
    intro z hz v hv
    have hy : F z v ∈ LinearMap.range A :=
      (LinearMap.range A).sub_mem hv (LinearMap.mem_range_self A _)
    obtain ⟨B,hB,hv'⟩ := preimage_in_cyclic hr ha hy
    have hid : F (z+B*F z) = (1-A*B)*F z := by
      dsimp [F]
      rw [sub_mul,one_mul,mul_add,mul_assoc,sub_add_eq_sub_sub]
    have hF : F z ∈ operators r :=
      (operators r).sub_mem (operators r).one_mem ((operators r).mul_mem ha hz)
    refine ⟨_,(operators r).add_mem hz ((operators r).mul_mem hB hF),?_,?_⟩
    · rw [hid]
      exact LinearMap.ker_le_ker_comp _ _
    rw [hid,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,
      Module.End.mul_apply,hv',sub_self]
  obtain ⟨B,hB,he⟩ := he
  exact ⟨B,hB,LinearMap.ext fun v ↦
    (sub_eq_zero.mp (he _ (LinearMap.mem_range_self A v))).symm⟩

#print axioms generalized_inverse

end Attach
end BUFM.LLC
end


/- Source CBWords.lean -/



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
variable {k V : Type u} {G : Type v} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

namespace Visible
open DeligneSL.Chains

noncomputable def compressed (r : G →* Module.End k V) :
    r.toHomUnits.range →* Module.End k V :=
  (Units.coeHom _).comp r.toHomUnits.range.subtype

theorem compressed_split (hr : split r) : Split (compressed r) := by
  intro U hu
  obtain ⟨W,hw,hc⟩ := hr U (fun g ↦ hu (r.toHomUnits.rangeRestrict g))
  refine ⟨W,?_,hc⟩
  rintro ⟨_,g,rfl⟩
  exact hw g


abbrev eval (r : G →* Module.End k V) := MonoidAlgebra.lift k G (Module.End k V) r

theorem eval_mem (r : G →* Module.End k V) (a : MonoidAlgebra k G) :
    eval r a ∈ operators (compressed r) := by
  refine MonoidAlgebra.induction_on (p:=fun z ↦ eval r z ∈ operators (compressed r)) a ?_ ?_ ?_
  · intro g
    rw [eval,MonoidAlgebra.lift_of]
    exact op_g (compressed r) (r.toHomUnits.rangeRestrict g)
  · intro x y hx hy
    rw [map_add]
    exact (operators (compressed r)).add_mem hx hy
  · intro t x hx
    rw [map_smul]
    exact (operators (compressed r)).smul_mem hx _

theorem op_lift (h : A ∈ operators (compressed r)) : ∃ a : MonoidAlgebra k G, eval r a = A := by
  apply (AlgHom.mem_range (eval r)).mp
  refine (show operators (compressed r) ≤ (eval r).range from Algebra.adjoin_le ?_) h
  rintro _ ⟨⟨_,g,rfl⟩,rfl⟩
  exact ⟨MonoidAlgebra.of k G g,MonoidAlgebra.lift_of _ _⟩

noncomputable def sum (t : G → k) (a : MonoidAlgebra k G) : k :=
  Finsupp.linearCombination k t a

variable [FiniteDimensional k V]
theorem sum_eq (r : G →* Module.End k V) (a : MonoidAlgebra k G) :
    sum (fun g ↦ LinearMap.trace k V (r g)) a = LinearMap.trace k V (eval r a) := by
  simp only [sum,Finsupp.linearCombination_apply,eval,MonoidAlgebra.lift_apply,
    map_finsuppSum,map_smul]

theorem test_zero [CharZero k] (hr : split r) (a : MonoidAlgebra k G) :
    (∀ g, sum (fun h ↦ LinearMap.trace k V (r h)) (a * MonoidAlgebra.of k G g) = 0) ↔
      eval r a = 0 := by
  simp only [sum_eq,map_mul,eval,MonoidAlgebra.lift_of]
  constructor
  · intro h
    apply linear_test (compressed_split hr) (eval_mem r a)
    rintro ⟨_,g,rfl⟩
    exact h g
  · intro h g
    rw [h,zero_mul,map_zero]

theorem trace_ker {T : Module.End k V} (h : A*B*A = A)
    (ht : ∀ v ∈ LinearMap.ker A, T v ∈ LinearMap.ker A) :
    LinearMap.trace k V (T*(1-B*A)) = LinearMap.trace k (LinearMap.ker A) (T.restrict ht) := by
  have hp (v : V) : (1 - B * A) v ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun h v).symm
  let P := LinearMap.codRestrict (LinearMap.ker A) (1-B*A) hp
  let J := (LinearMap.ker A).subtype
  have he : P.comp (T.comp J) = T.restrict ht := by
    ext v
    change T v.val - B (A (T v.val)) = T v.val
    rw [LinearMap.mem_ker.mp (ht _ v.prop),map_zero,sub_zero]
  exact (LinearMap.trace_comp_comm' P (T.comp J)).trans (congrArg _ he)

/-- A trace test on a kernel expressed entirely through values of t. -/
def test (t : G → k) (a b : MonoidAlgebra k G) (c : k) : Prop :=
  ∃ y : MonoidAlgebra k G, (∀ g, sum t ((a*y*a-a)*MonoidAlgebra.of k G g) = 0) ∧
    sum t (b*(1-y*a)) = c

theorem test_iff [CharZero k] (hr : split r) (a b : MonoidAlgebra k G) (c : k)
    (ht : ∀ v ∈ LinearMap.ker (eval r a), eval r b v ∈ LinearMap.ker (eval r a)) :
    test (fun g ↦ LinearMap.trace k V (r g)) a b c ↔
      LinearMap.trace k (LinearMap.ker (eval r a)) ((eval r b).restrict ht) = c := by
  unfold test
  simp only [test_zero hr]
  simp only [sum_eq,map_sub,map_mul,map_one,sub_eq_zero]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (trace_ker hy ht).symm.trans he
  · intro he
    obtain ⟨Y,hY,h⟩ := generalized_inverse (compressed_split hr) (eval_mem r a)
    obtain ⟨y,rfl⟩ := op_lift hY
    exact ⟨y,h,(trace_ker h ht).trans he⟩

#print axioms test_iff
end Visible

end Attach
end BUFM.LLC
end


/- Source CCClass.lean -/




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
open PositiveBG PositiveBG.DeligneSL.Chains WD
open Matrix Reduction Primes PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁) {n : ℕ}

noncomputable def kernelTrace (D : Parameter z n) (j : ℕ) (g : group z) : ℂ :=
  kTrace (wd D).N j ((wd D).r g)

variable {D E : Parameter z n}

theorem kernelTrace_zero (D : Parameter z n) (g : group z) :
    kernelTrace D 0 g = 0 := by
  unfold kernelTrace kTrace
  rw [show K (wd D).N 0 = ⊥ by ext x; simp [K]]
  have h : ∀ x ∈ (⊥ : Submodule ℂ (wd D).E), (wd D).r g x ∈ (⊥ : Submodule ℂ (wd D).E) := by simp
  rw [traceOn_eq h,show ((wd D).r g).restrict h = 0 from Subsingleton.elim _ _,map_zero]

theorem kernelTrace_large (D : Parameter z n) (hn : 0 < n) (g : group z) {j : ℕ}
    (hj : n ≤ j) : kernelTrace D j g = kernelTrace D n g := by
  have h : (wd D).N ^ j = 0 := pow_eq_zero_of_le hj (wd_nil D hn)
  unfold kernelTrace kTrace K
  rw [h,wd_nil D hn]

include R₀ in
theorem kernel_ext (hn : 0 < n) (hD : D.FrobeniusSemisimple) (hE : E.FrobeniusSemisimple)
    (h : ∀ j, 0 < j → j ≤ n → ∀ g, kernelTrace D j g = kernelTrace E j g) :
    D.label = E.label := by
  have hh (j : ℕ) (g : group z) : kernelTrace D j g = kernelTrace E j g := by
    by_cases h0 : j = 0
    · rw [h0,kernelTrace_zero,kernelTrace_zero]
    rcases le_total j n with hj|hj
    · exact h j (Nat.pos_of_ne_zero h0) hj g
    rw [kernelTrace_large D hn g hj,kernelTrace_large E hn g hj]
    exact h n hn le_rfl g
  let P := fun j ↦ (primitive_exists (wd_cov R₀ D) (wd_split hD) j).some
  let Q := fun j ↦ (primitive_exists (wd_cov R₀ E) (wd_split hE) j).some
  let A := seq (A:=wd D) P n
  let B := seq (A:=wd E) Q n
  have e (i : Fin n) : Nonempty (Rep.Iso (A i) (B i)) := by
    apply joint_iso (ord_split ((wd_good hD).sub (P i.val).inv))
      (ord_split ((wd_good hE).sub (Q i.val).inv))
    intro g
    have hx : traceOn (P i.val).U ((wd D).r g) = traceOn (Q i.val).U ((wd E).r g) := by
      rw [Prim.formula _ (wd_cov R₀ D),Prim.formula _ (wd_cov R₀ E)]
      unfold kernelTrace at hh
      rw [hh _ g,hh _ g,hh _ g]
    rw [traceOn_eq ((P i.val).inv g),traceOn_eq ((Q i.val).inv g)] at hx
    exact hx
  apply wd_label.mp
  refine Pair.code_iff.mpr ⟨?_⟩
  exact ((recover_pair (A:=wd D) P (wd_nil D hn) (wd_cov R₀ D)).symm.trans
    (same_strings (WD.root R₀ z) (A:=A) (B:=B) (fun i ↦ (e i).some))).trans
      (recover_pair (A:=wd E) Q (wd_nil E hn) (wd_cov R₀ E))

include R₀ in
theorem kernel_iff (hn : 0 < n) (hD : D.FrobeniusSemisimple) (hE : E.FrobeniusSemisimple) :
    D.label = E.label ↔ ∀ j, 0 < j → j ≤ n → ∀ g, kernelTrace D j g = kernelTrace E j g := by
  refine ⟨?_,kernel_ext R₀ hn hD hE⟩
  intro h
  obtain ⟨e⟩ := Pair.code_iff.mp (wd_label.mpr h)
  exact fun j _ _ g ↦ k_equiv e (wd_cov R₀ D) (wd_cov R₀ E) j g

#print axioms kernel_iff

end Attach
end BUFM.LLC
end

