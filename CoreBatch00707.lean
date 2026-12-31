import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.SetTheory.Cardinal.Order
import CoreBatch00621
import CoreBatch00676
import CoreBatch00472
import CoreBatch00350
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CoreBatch00635


-- UpperCoordinates
section





/-! # Leading coordinates in a subgroup of a free abelian group -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {V : Type u} [AddCommGroup V] {ι : Type v} [LinearOrder ι] (f : V →+ (ι →₀ ℤ))
open Submodule.IsPrincipal

def upper (i : ι) : AddSubgroup V where
  carrier := {x | ∀ j, i < j → f x j = 0}
  zero_mem' := fun j _ ↦ by rw [map_zero,Finsupp.zero_apply]
  add_mem' := fun {x y} hx hy j h ↦ by
    rw [map_add,Finsupp.add_apply,hx j h,hy j h,zero_add]
  neg_mem' := fun {x} hx j h ↦ by
    rw [map_neg,Finsupp.neg_apply,hx j h,neg_zero]

def leading (i : ι) : upper f i →+ ℤ where
  toFun x := f x.val i
  map_zero' := by change f 0 _ = 0; rw [map_zero,Finsupp.zero_apply]
  map_add' x y := by change f (x.val+y.val) i = _; rw [map_add,Finsupp.add_apply]

def ideal (i : ι) : Ideal ℤ := LinearMap.range (leading f i).toIntLinearMap

def vector (i : ι) : V :=
  (show ∃ x : upper f i, f x.val i = generator (ideal f i) from
    generator_mem (ideal f i)).choose.val

theorem v_upper (i : ι) : vector f i ∈ upper f i :=
  (show ∃ x : upper f i, f x.val i = generator (ideal f i) from
    generator_mem (ideal f i)).choose.prop

theorem v_leading (i : ι) : f (vector f i) i = generator (ideal f i) :=
  (show ∃ x : upper f i, f x.val i = generator (ideal f i) from
    generator_mem (ideal f i)).choose_spec

theorem divides (i : ι) (x : V) (hx : x ∈ upper f i) : f (vector f i) i ∣ f x i := by
  rw [v_leading,←mem_iff_generator_dvd]
  exact ⟨⟨x,hx⟩,rfl⟩

abbrev pivots := {i : ι // f (vector f i) i ≠ 0}
def columns (i : pivots f) : V := vector f i.val

end BUFM.Singular.Integral
end

end


-- FreeColumns
section


/-! # Independence of the leading vectors -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {V : Type u} [AddCommGroup V] {ι : Type v} [LinearOrder ι] (f : V →+ (ι →₀ ℤ))
open Submodule.IsPrincipal

theorem independent : LinearIndependent ℤ (columns f) := by
  apply linearIndependent_iff'.mpr
  intro t a h i hi
  by_contra hn
  let s := t.filter (fun j ↦ a j ≠ 0)
  have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  let k := s.max' hs
  have hk : k ∈ s := max'_mem s hs
  obtain ⟨hkt,ha⟩ := mem_filter.mp hk
  have eq : (∑ j ∈ t, a j * f (columns f j) k.val) = 0 := by
    have he := congrArg (fun x ↦ f x k.val) h
    simpa only [map_sum,map_zero,map_zsmul,Finsupp.finset_sum_apply,Finsupp.smul_apply,
      zsmul_eq_mul,Finsupp.zero_apply] using he
  rw [sum_eq_single_of_mem k hkt] at eq
  · exact (mul_ne_zero ha k.property) eq
  intro j hj ne
  by_cases he : a j = 0
  · rw [he,zero_mul]
  have hlt : j < k := lt_of_le_of_ne (le_max' s j (mem_filter.mpr ⟨hj,he⟩)) ne
  have hz : f (columns f j) k.val = 0 := v_upper f j.val k.val hlt
  rw [hz,mul_zero]

end BUFM.Singular.Integral
end

end


-- FreeRange
section



/-! # Subgroups of free abelian groups of arbitrary rank -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {V : Type u} [AddCommGroup V] {ι : Type v} [LinearOrder ι] (f : V →+ (ι →₀ ℤ))
open Submodule.IsPrincipal

theorem nonzero_last (hf : Function.Injective f) {x : V} (hx : x ≠ 0) :
    ∃ i, x ∈ upper f i ∧ f x i ≠ 0 := by
  have hn : f x ≠ 0 := fun h ↦ hx (hf (h.trans (map_zero f).symm))
  have hs := Finsupp.support_nonempty_iff.mpr hn
  refine ⟨(f x).support.max' hs,?_,Finsupp.mem_support_iff.mp (max'_mem _ hs)⟩
  intro j hj
  by_contra h
  exact (not_le_of_gt hj) (le_max' _ _ (Finsupp.mem_support_iff.mpr h))

variable [WellFoundedLT ι]
theorem spanning (hf : Function.Injective f) :
    ⊤ ≤ Submodule.span ℤ (Set.range (columns f)) := by
  let P := Submodule.span ℤ (Set.range (columns f))
  have hall : ∀ i, ∀ x ∈ upper f i, f x i ≠ 0 → x ∈ P := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro x hx hn
      obtain ⟨n,he⟩ := divides f i x hx
      have hp : f (vector f i) i ≠ 0 := by
        intro h
        rw [h,zero_mul] at he
        exact hn he
      have hv : vector f i ∈ P := Submodule.subset_span ⟨⟨i,hp⟩,rfl⟩
      let y := x - n • vector f i
      have hy : y ∈ upper f i := (upper f i).sub_mem hx ((upper f i).zsmul_mem (v_upper f i) n)
      have hz : f y i = 0 := by
        unfold y
        rw [map_sub,map_zsmul,Finsupp.sub_apply,Finsupp.smul_apply,
          zsmul_eq_mul,Int.cast_id,he,mul_comm,sub_self]
      have hy' : y ∈ P := by
        by_cases h : y = 0
        · rw [h];exact P.zero_mem
        obtain ⟨j,hj,hne⟩ := nonzero_last f hf h
        apply ih j _ y hj hne
        rcases lt_trichotomy j i with hji|rfl|hij
        · exact hji
        · exact (hne hz).elim
        · exact (hne (hy _ hij)).elim
      exact (Submodule.sub_mem_iff_left P (P.smul_mem n hv)).mp hy'
  intro x _
  by_cases h : x = 0
  · rw [h];exact P.zero_mem
  obtain ⟨i,hi,hne⟩ := nonzero_last f hf h
  exact hall i x hi hne

omit [LinearOrder ι] [WellFoundedLT ι] in
theorem free_of_embedding (hf : Function.Injective f) : Module.Free ℤ V := by
  obtain ⟨o,w⟩ := exists_wellOrder ι
  exact Module.Free.of_basis (Basis.mk (independent f) (spanning f hf))

end BUFM.Singular.Integral
end

end


-- AbelianSection
section


/-! # Retractions with a free cokernel -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {A : Type u} {B : Type v} {G : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]

theorem section_add (q : B →+ G) (hq : Function.Surjective q) (h : Module.Free ℤ G) :
    ∃ s : G →+ B, ∀ g, q (s g) = g := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property q.toIntLinearMap
    (LinearMap.id : G →ₗ[ℤ] G) hq
  exact ⟨s.toAddMonoidHom,fun g ↦ DFunLike.congr_fun hs g⟩

theorem retract (i : A →+ B) (hi : Function.Injective i)
    (q : B →+ G) (hq : Function.Surjective q) (h : Module.Free ℤ G)
    (he : ∀ b, q b = 0 ↔ ∃ a, i a = b) :
    ∃ r : B →+ A, ∀ a, r (i a) = a := by
  obtain ⟨s,hs⟩ := section_add q hq h
  have H : ∀ b, ∃ a, i a = b - s (q b) := fun b ↦
    (he _).mp (by rw [map_sub,hs,sub_self])
  choose r hr using H
  let R : B →+ A :=
    { toFun := r
      map_zero' := by apply hi;rw [hr,map_zero,map_zero,map_zero,sub_zero]
      map_add' := by
        intro x y
        apply hi
        rw [map_add,hr,hr,hr,map_add,map_add,add_sub_add_comm] }
  refine ⟨R,fun a ↦ hi ?_⟩
  change i (r (i a)) = _
  rw [hr,(he _).mpr ⟨a,rfl⟩,map_zero,sub_zero]

theorem free_range {I : Type w} (d : A →+ FreeAbelianGroup I) :
    Module.Free ℤ d.range := by
  let e := FreeAbelianGroup.equivFinsupp I
  exact free_of_embedding (e.toAddMonoidHom.comp d.range.subtype)
    (e.injective.comp Subtype.val_injective)

end BUFM.Singular.Integral
end

end


-- CycleRetractions
section



/-! # Splittings for cycles and boundaries in the integral complex -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

def intoRange {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (d : A →+ B) : A →+ d.range :=
  d.codRestrict d.range fun x ↦ ⟨x,rfl⟩

theorem range_onto {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (d : A →+ B) : Function.Surjective (intoRange d) := by
  rintro ⟨b,x,rfl⟩
  exact ⟨x,rfl⟩

theorem cycle_retract (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ∃ r : Chain X (n+1) →+ cycles X n, ∀ z : cycles X n, r z.val = z := by
  let d := boundary (X:=X) n
  apply retract (cycles X n).subtype Subtype.val_injective (intoRange d) (range_onto d)
    (free_range d)
  intro b
  constructor
  · intro h
    exact ⟨⟨b,congrArg Subtype.val h⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact Subtype.ext a.property

abbrev H0 (X : Type u) [TopologicalSpace X] :=
  (Chain X 0) ⧸ (boundary (X:=X) 0).range

def LowerFree (X : Type u) [TopologicalSpace X] : ℕ → Prop
  | 0 => Module.Free ℤ (H0 X)
  | n+1 => Module.Free ℤ (H X n)

def lower_inclusion (n : ℕ) :
    (boundary (X:=X) (n+1)).range →+ cycles X n :=
  (boundary (X:=X) (n+1)).range.subtype.codRestrict (cycles X n) (by
    rintro ⟨_,c,rfl⟩
    exact square c)

theorem to_homology (z : cycles X n) :
    cl n z = 0 ↔ ∃ y, lower_inclusion n y = z := by
  change QuotientAddGroup.mk' (boundaries X n) z = 0 ↔ _
  refine (show cl n z = 0 ↔ z ∈ boundaries X n from QuotientAddGroup.eq_zero_iff z).trans ?_
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨intoRange (boundary _) c,rfl⟩
  · rintro ⟨⟨_,c,rfl⟩,rfl⟩
    exact ⟨c,rfl⟩

theorem boundary_retract (h : LowerFree X n) :
    ∃ r : Chain X n →+ (boundary (X:=X) n).range,
      ∀ b : (boundary (X:=X) n).range, r b.val = b := by
  cases n with
  | zero =>
    let R := (boundary (X:=X) 0).range
    apply retract R.subtype Subtype.val_injective (QuotientAddGroup.mk' R)
      (QuotientAddGroup.mk'_surjective R) h
    intro b
    refine (show QuotientAddGroup.mk' R b = 0 ↔ b ∈ R from QuotientAddGroup.eq_zero_iff b).trans ?_
    exact ⟨fun hb ↦ ⟨⟨b,hb⟩,rfl⟩,by rintro ⟨t,rfl⟩;exact t.property⟩
  | succ k =>
    obtain ⟨r,hr⟩ := cycle_retract X k
    have hi : Function.Injective (lower_inclusion (X:=X) k) :=
      fun _ _ e ↦ Subtype.ext (congrArg (fun z : cycles X k ↦ z.val) e)
    obtain ⟨s,hs⟩ := retract (lower_inclusion k) hi (cl k)
      (QuotientAddGroup.mk'_surjective _) h to_homology
    exact ⟨s.comp r,fun b ↦ (congrArg s (hr (lower_inclusion k b))).trans (hs b)⟩

end BUFM.Singular.Integral
end

end


-- IntegralCochains
section


/-! # Integral singular cocycles and the Kronecker map -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

def closed (X : Type u) [TopologicalSpace X] (n : ℕ) :
    AddSubgroup (Chain X (n+1) →+ ℤ) where
  carrier := {a | ∀ c, a (boundary (n+1) c) = 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' := fun {x y} hx hy c ↦ by rw [AddMonoidHom.add_apply,hx c,hy c,zero_add]
  neg_mem' := fun {x} hx c ↦ by rw [AddMonoidHom.neg_apply,hx c,neg_zero]

def coboundary (n : ℕ) : (Chain X n →+ ℤ) →+ closed X n where
  toFun a := ⟨a.comp (boundary n),fun c ↦ by rw [AddMonoidHom.comp_apply,square,map_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev Coh (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  closed X n ⧸ (coboundary (X:=X) n).range

abbrev cls (n : ℕ) : closed X n →+ Coh X n :=
  QuotientAddGroup.mk' (coboundary n).range

def evaluateOne (a : closed X n) : H X n →+ ℤ :=
  QuotientAddGroup.lift (boundaries X n) (a.val.comp (cycles X n).subtype) (by
    rintro _ ⟨c,rfl⟩
    exact a.property c)

theorem one_mk (a : closed X n) (z : cycles X n) :
    evaluateOne a (cl n z) = a.val z.val := rfl

def evaluate (n : ℕ) : closed X n →+ (H X n →+ ℤ) where
  toFun := evaluateOne
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
    rfl
  map_add' a b := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
    rfl

theorem coboundary_zero (a : Chain X n →+ ℤ) :
    evaluate n (coboundary n a) = 0 := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  change a (boundary n z.val) = 0
  rw [show boundary n z.val = 0 from z.prop,map_zero]

def kronecker (n : ℕ) : Coh X n →+ (H X n →+ ℤ) :=
  QuotientAddGroup.lift (coboundary n).range (evaluate n) (by
    rintro _ ⟨a,rfl⟩
    exact coboundary_zero a)

theorem kronecker_mk (a : closed X n) (z : cycles X n) :
    kronecker n (cls n a) (cl n z) = a.val z.val := rfl

end BUFM.Singular.Integral
end

end


-- UniversalCoefficients
section


/-! # The universal coefficient map with free preceding homology -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

theorem kronecker_surjective (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Function.Surjective (kronecker (X:=X) n) := by
  intro b
  obtain ⟨r,hr⟩ := cycle_retract X n
  let a := b.comp ((cl n).comp r)
  have ha : a ∈ closed X n := by
    intro c
    change b (cl n (r (fill n c).val)) = 0
    have hc : cl n (fill n c) = 0 :=
      (to_homology _).mpr ⟨intoRange (boundary _) c,rfl⟩
    rw [hr,hc,map_zero]
  refine ⟨cls n ⟨a,ha⟩,?_⟩
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  exact congrArg (fun v ↦ b (cl n v)) (hr z)

theorem exact_cochain (h : LowerFree X n) (a : closed X n)
    (ha : ∀ z : cycles X n, a.val z.val = 0) :
    a ∈ (coboundary (X:=X) n).range := by
  let d := boundary (X:=X) n
  obtain ⟨r,hr⟩ := boundary_retract h
  obtain ⟨s,hs⟩ := section_add (intoRange d) (range_onto d) (free_range d)
  refine ⟨a.val.comp (s.comp r),Subtype.ext (AddMonoidHom.ext fun x ↦ ?_)⟩
  change a.val (s (r (intoRange d x).val)) = a.val x
  rw [hr,←sub_eq_zero,←map_sub]
  have hc : s (intoRange d x) - x ∈ cycles X n := by
    change d _ = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun b : d.range ↦ b.val) (hs (intoRange d x))
  exact ha ⟨_,hc⟩

theorem kronecker_injective (h : LowerFree X n) :
    Function.Injective (kronecker (X:=X) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) n).range x
  apply (QuotientAddGroup.eq_zero_iff a).mpr
  exact exact_cochain h a (fun z ↦ DFunLike.congr_fun hx (cl n z))

def universal (h : LowerFree X n) : Coh X n ≃+ (H X n →+ ℤ) :=
  AddEquiv.ofBijective (kronecker n) ⟨kronecker_injective h,kronecker_surjective X n⟩

end BUFM.Singular.Integral
end

end


-- CochainNaturality
section


/-! # Naturality of evaluation for arbitrary continuous maps -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

def inverseCochain (n : ℕ) (f : C(X,Y)) : closed Y n →+ closed X n where
  toFun a := ⟨a.val.comp (chains (n+1) f),by
    intro c
    rw [AddMonoidHom.comp_apply,←natural]
    exact a.prop _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inverse_coboundary (f : C(X,Y)) (a : Chain Y n →+ ℤ) :
    inverseCochain n f (coboundary n a) = coboundary n (a.comp (chains n f)) := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  exact congrArg a (natural f x)

def pullCoh (n : ℕ) (f : C(X,Y)) : Coh Y n →+ Coh X n :=
  QuotientAddGroup.map _ _ (inverseCochain n f) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.comp (chains n f),(inverse_coboundary f a).symm⟩)

theorem on_class (a : closed Y n) (f : C(X,Y)) :
    pullCoh n f (cls n a) = cls n (inverseCochain n f a) := rfl

theorem natural_pair (f : C(X,Y)) (a : Coh Y n) (z : H X n) :
    kronecker n (pullCoh n f a) z = kronecker n a (push n f z) := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=Y) n).range a
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) z
  rfl

theorem natural_universal (hX : LowerFree X n) (hY : LowerFree Y n)
    (f : C(X,Y)) (a : Coh Y n) (z : H X n) :
    universal hX (pullCoh n f a) z = universal hY a (push n f z) :=
  natural_pair f a z

end BUFM.Singular.Integral
end

end


-- SymmetricCochains
section



/-! # Cocycles symmetric under signed reversal -/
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
open Cell

def smooth (a : closed X n) : closed X n :=
  ⟨a.val.comp (cut 1 (n+1)),by
    intro c
    rw [AddMonoidHom.comp_apply,← cut_boundary]
    exact a.prop _⟩

theorem smooth_turn (a : closed X n) (c : Chain X (n+1)) :
    (smooth a).val (turn (n+1) c) = (smooth a).val c :=
  congrArg a.val (cut_turn c)

theorem cut_eval (a : closed X n) (z : cycles X n) :
    a.val (cut 1 (n+1) z.val) = a.val z.val := by
  have hz : boundary n z.val = 0 := z.prop
  have h := a.prop (fillIn 1 (n+1) z.val)
  rw [deformation,hz,map_zero,sub_zero,map_sub,sub_eq_zero] at h
  exact h

theorem turn_eval (a : closed X n) (z : cycles X n) :
    a.val (turn (n+1) z.val) = a.val z.val := by
  let z' : cycles X n := ⟨turn (n+1) z.val,by
    have hz : boundary n z.val = 0 := z.prop
    change boundary n _ = 0
    rw [boundary_turn,hz,map_zero]⟩
  change a.val z'.val = _
  rw [← cut_eval a z']
  exact (congrArg a.val (cut_turn z.val)).trans (cut_eval a z)

theorem cls_smooth (h : LowerFree X n) (a : closed X n) :
    cls n (smooth a) = cls n a := by
  apply kronecker_injective h
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) z
  exact cut_eval a x


end BUFM.Singular.Integral
end

end


-- FreeComponents
section


/-! # Freeness of integral homology in degree zero -/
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

def component (X : Type u) [TopologicalSpace X] : Chain X 0 →+ H0 X :=
  QuotientAddGroup.mk' _

def collect (X : Type u) [TopologicalSpace X] : Chain X 0 →+ FreeAbelianGroup (H0 X) :=
  FreeAbelianGroup.lift (fun s ↦ of (component X (of s)))

theorem collect_of (s : C(Simplex 0,X)) :
    collect X (of s) = of (component X (of s)) := FreeAbelianGroup.lift.of _ _

theorem collect_zero (c : Chain X 1) : collect X (boundary 0 c) = 0 := by
  have h : (collect X).comp (boundary 0) = 0 := by
    apply FreeAbelianGroup.lift.ext
    intro s
    have e : component X (boundary 0 (of s)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨of s,rfl⟩
    rw [boundary_simplex,Fin.sum_univ_two,show sign (0:Fin 2).val = 1 from rfl,
        show sign (1:Fin 2).val = -1 from rfl,one_smul,neg_one_smul,← sub_eq_add_neg,
        map_sub,sub_eq_zero] at e
    rw [AddMonoidHom.comp_apply,boundary_simplex,Fin.sum_univ_two,
        show sign (0:Fin 2).val = 1 from rfl,show sign (1:Fin 2).val = -1 from rfl,
        one_smul,neg_one_smul,← sub_eq_add_neg,map_sub,collect_of,collect_of,e,
        sub_self,AddMonoidHom.zero_apply]
  exact DFunLike.congr_fun h c

def split0 (X : Type u) [TopologicalSpace X] : H0 X →+ FreeAbelianGroup (H0 X) :=
  QuotientAddGroup.lift _ (collect X) (by rintro _ ⟨c,rfl⟩; exact collect_zero c)

theorem split0_inj (X : Type u) [TopologicalSpace X] : Function.Injective (split0 X) := by
  let L : FreeAbelianGroup (H0 X) →+ H0 X := FreeAbelianGroup.lift id
  have e : L.comp (collect X) = component X := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.comp_apply,collect_of]
    exact FreeAbelianGroup.lift.of id _
  apply Function.LeftInverse.injective (g:=L)
  intro u
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundary (X:=X) 0).range u
  exact DFunLike.congr_fun e c

theorem free_zero (X : Type u) [TopologicalSpace X] : LowerFree X 0 := by
  let e := FreeAbelianGroup.equivFinsupp (H0 X)
  exact free_of_embedding (e.toAddMonoidHom.comp (split0 X)) (e.injective.comp (split0_inj X))


end BUFM.Singular.Integral
end

end


-- CohomologyWithValues
section


/-! # Singular cohomology with coefficients in an additive commutative group -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

namespace WithValues
variable {R : Type w} [AddCommGroup R]

def closed (R : Type w) [AddCommGroup R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    AddSubgroup (Chain X (n+1) →+ R) where
  carrier := {a | ∀ c, a (boundary (n+1) c) = 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' := fun {x y} hx hy c ↦ by rw [AddMonoidHom.add_apply,hx c,hy c,zero_add]
  neg_mem' := fun {x} hx c ↦ by rw [AddMonoidHom.neg_apply,hx c,neg_zero]

def coboundary (n : ℕ) : (Chain X n →+ R) →+ closed R X n where
  toFun a := ⟨a.comp (boundary n),fun c ↦ by rw [AddMonoidHom.comp_apply,square,map_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev Coh (R : Type w) [AddCommGroup R] (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  closed R X n ⧸ (coboundary (X:=X) n).range

abbrev cls (n : ℕ) : closed R X n →+ Coh R X n :=
  QuotientAddGroup.mk' (coboundary n).range

def evaluateOne (a : closed R X n) : H X n →+ R :=
  QuotientAddGroup.lift (boundaries X n) (a.val.comp (cycles X n).subtype) (by
    rintro _ ⟨c,rfl⟩
    exact a.property c)

theorem one_mk (a : closed R X n) (z : cycles X n) :
    evaluateOne a (cl n z) = a.val z.val := rfl

def evaluate (n : ℕ) : closed R X n →+ (H X n →+ R) where
  toFun := evaluateOne
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
    rfl
  map_add' a b := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
    rfl

theorem coboundary_zero (a : Chain X n →+ R) :
    evaluate n (coboundary n a) = 0 := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  change a (boundary n z.val) = 0
  rw [show boundary n z.val = 0 from z.prop,map_zero]

def kronecker (n : ℕ) : Coh R X n →+ (H X n →+ R) :=
  QuotientAddGroup.lift (coboundary n).range (evaluate n) (by
    rintro _ ⟨a,rfl⟩
    exact coboundary_zero a)

theorem kronecker_mk (a : closed R X n) (z : cycles X n) :
    kronecker n (cls n a) (cl n z) = a.val z.val := rfl

theorem kronecker_surjective (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Function.Surjective (kronecker (X:=X) (R:=R) n) := by
  intro b
  obtain ⟨r,hr⟩ := cycle_retract X n
  let a := b.comp ((cl n).comp r)
  have ha : a ∈ closed R X n := by
    intro c
    change b (cl n (r (fill n c).val)) = 0
    have hc : cl n (fill n c) = 0 :=
      (to_homology _).mpr ⟨intoRange (boundary _) c,rfl⟩
    rw [hr,hc,map_zero]
  refine ⟨cls n ⟨a,ha⟩,?_⟩
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  exact congrArg (fun v ↦ b (cl n v)) (hr z)

theorem exact_cochain (h : LowerFree X n) (a : closed R X n)
    (ha : ∀ z : cycles X n, a.val z.val = 0) :
    a ∈ (coboundary (X:=X) n).range := by
  let d := boundary (X:=X) n
  obtain ⟨r,hr⟩ := boundary_retract h
  obtain ⟨s,hs⟩ := section_add (intoRange d) (range_onto d) (free_range d)
  refine ⟨a.val.comp (s.comp r),Subtype.ext (AddMonoidHom.ext fun x ↦ ?_)⟩
  change a.val (s (r (intoRange d x).val)) = a.val x
  rw [hr,←sub_eq_zero,←map_sub]
  have hc : s (intoRange d x) - x ∈ cycles X n := by
    change d _ = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun b : d.range ↦ b.val) (hs (intoRange d x))
  exact ha ⟨_,hc⟩

theorem kronecker_injective (h : LowerFree X n) :
    Function.Injective (kronecker (X:=X) (R:=R) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) n).range x
  apply (QuotientAddGroup.eq_zero_iff a).mpr
  exact exact_cochain h a (fun z ↦ DFunLike.congr_fun hx (cl n z))

def universal (h : LowerFree X n) : Coh R X n ≃+ (H X n →+ R) :=
  AddEquiv.ofBijective (kronecker n) ⟨kronecker_injective h,kronecker_surjective X n⟩


end WithValues
end BUFM.Singular.Integral
end

end


-- CohomologyReduction
section


/-! # Change of coefficients and naturality of singular evaluation -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

namespace WithValues
variable {R : Type w} [AddCommGroup R]

def inverseCochain (n : ℕ) (f : C(X,Y)) : closed R Y n →+ closed R X n where
  toFun a := ⟨a.val.comp (chains (n+1) f),by
    intro c
    rw [AddMonoidHom.comp_apply,←natural]
    exact a.prop _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inverse_coboundary (f : C(X,Y)) (a : Chain Y n →+ R) :
    inverseCochain n f (coboundary n a) = coboundary n (a.comp (chains n f)) := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  exact congrArg a (natural f x)

def pullCoh (n : ℕ) (f : C(X,Y)) : Coh R Y n →+ Coh R X n :=
  QuotientAddGroup.map _ _ (inverseCochain n f) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.comp (chains n f),(inverse_coboundary f a).symm⟩)

theorem on_class (a : closed R Y n) (f : C(X,Y)) :
    pullCoh n f (cls n a) = cls n (inverseCochain n f a) := rfl

theorem natural_pair (f : C(X,Y)) (a : Coh R Y n) (z : H X n) :
    kronecker n (pullCoh n f a) z = kronecker n a (push n f z) := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=Y) (R:=R) n).range a
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) z
  rfl


def ofIntegral (c : ℤ →+ R) : Integral.closed X n →+ closed R X n where
  toFun a := ⟨c.comp a.val, fun z ↦ by rw [AddMonoidHom.comp_apply,a.prop z,map_zero]⟩
  map_zero' := Subtype.ext (AddMonoidHom.ext (fun _ ↦ map_zero c))
  map_add' _ _ := Subtype.ext (AddMonoidHom.ext (fun _ ↦ map_add c _ _))

def convertClass (n : ℕ) (c : ℤ →+ R) : Integral.Coh X n →+ Coh R X n :=
  QuotientAddGroup.map _ _ (ofIntegral c) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨c.comp a,rfl⟩)

theorem evaluate_change (c : ℤ →+ R) (x : Integral.Coh X n) (z : H X n) :
    kronecker n (convertClass n c x) z = c (Integral.kronecker n x z) := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (Integral.coboundary (X:=X) n).range x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) z
  rfl

theorem pull_change (c : ℤ →+ R) (f : C(X,Y)) (x : Integral.Coh Y n) :
    pullCoh n f (convertClass n c x) = convertClass n c (Integral.pullCoh n f x) := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (Integral.coboundary (X:=Y) n).range x
  rfl

end WithValues
end BUFM.Singular.Integral
end

end


-- DualCheckReal
section


/-! # Comparison with the real local invariant

The coefficients of the project are algebraic, whereas the classical
invariant is taken in the complex completion. On normalized cocycles
the sign of the attached real number computes both maps.
-/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes Primes.NormSymbol Segment
open scoped Classical ComplexConjugate
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type u} [Field K] [CharZero K] {σ : K →+* ℂ} {g : GK K}
  (h : RealLift σ g) (ι : AlgebraicClosure K →+* ℂ)
  (hc : ∀ z, ι (Reduction.actOn g z) = star (ι z))

namespace Comparison
local notation "A" => algebraic h.subgroup.subtype
local notation "c" => h.generator

theorem boundary_norm (z : ZTwo A) (hz : qTwo A z = 0) :
    ∃ u : Scalars K, entry c z = u + A c u := by
  obtain ⟨f,_,hf⟩ := (zero_iff z).mp hz
  refine ⟨f c - f 1,?_⟩
  rw [entry,hf,d₁,d₁,(real_generator h).square,map_one,AddMonoid.End.one_apply,one_mul,
    add_sub_cancel_right,map_sub]
  abel

include hc in
theorem boundary_positive (z : ZTwo A) (hz : qTwo A z = 0) :
    0 < (ι (valSc (entry c z))).re := by
  obtain ⟨u,ht⟩ := boundary_norm h z hz
  rw [ht,valSc_add,scalar_action,map_mul]
  change 0 < (ι (valSc u) * ι (Reduction.actOn g (valSc u))).re
  rw [hc,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_pos.mpr ((map_ne_zero ι).mpr (Additive.toMul u).ne_zero)

include hc in
theorem nonzero_negative (z : ZTwo A) (hz : qTwo A z ≠ 0) :
    (ι (valSc (entry c z))).re < 0 := by
  letI := discrete_real h
  obtain ⟨y,hy⟩ := divide_scalars (entry c z) (by decide : 0 < 2)
  have he := congrArg ι (negative_root (real_generator h) z hz y hy)
  change ι (Reduction.actOn g (valSc y)) = ι (-valSc y) at he
  rw [hc,Complex.star_def,map_neg] at he
  have ht : ι (valSc y) = -conj (ι (valSc y)) := by rw [he,neg_neg]
  rw [← hy,two_smul,valSc_add,map_mul]
  nth_rw 2 [ht]
  rw [mul_neg,Complex.mul_conj,Complex.neg_re,Complex.ofReal_re]
  exact neg_neg_of_pos (Complex.normSq_pos.mpr ((map_ne_zero ι).mpr (Additive.toMul y).ne_zero))

include hc in
theorem brauer_value (z : ZTwo A) :
    brauer h (qTwo A z) =
      if 0 < (ι (valSc (entry c z))).re then 0 else midpoint := by
  by_cases hz : qTwo A z = 0
  · rw [if_pos (boundary_positive h ι hc z hz),hz,map_zero]
  rw [if_neg (not_lt.mpr (nonzero_negative h ι hc z hz).le)]
  change valueAtTwo _ = _
  rw [valueAtTwo,if_neg hz]

include hc in
theorem detected (z : ZTwo A) :
    qTwo A z = 0 ↔ ∃ y : ℂˣ, ι (valSc (entry c z)) = y.val * conj y.val := by
  constructor
  · intro hz
    obtain ⟨u,ht⟩ := boundary_norm h z hz
    refine ⟨Units.map ι.toMonoidHom (Additive.toMul u),?_⟩
    rw [ht,valSc_add,scalar_action,map_mul]
    exact congrArg (ι (valSc u) * ·) (hc (valSc u))
  rintro ⟨y,hy⟩
  by_contra hz
  have hneg := nonzero_negative h ι hc z hz
  rw [hy,Complex.mul_conj,Complex.ofReal_re] at hneg
  exact (not_lt.mpr (Complex.normSq_nonneg _)) hneg

end Comparison
end BUFM.CompactSupport.AtReal
end

#print axioms BUFM.CompactSupport.AtReal.Comparison.brauer_value
#print axioms BUFM.CompactSupport.AtReal.Comparison.detected


end


-- DualCheckRoots
section



/-! # The actual real summand of the invariant sum

On a cocycle with roots of unity as coefficients the normalized value
at complex conjugation is either 1 or -1. This computes the real term
without normalizing the input cocycle or choosing a generator of the roots.
-/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.CompactSupport.AtReal.Comparison
open Primes Primes.NormSymbol Segment
open scoped Classical ComplexConjugate
universe u
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type u} [Field K] [CharZero K] {σ : K →+* ℂ} {g : GK K}
  (h : RealLift σ g) {p b : ℕ} [Fact p.Prime]
  {E : Action h.subgroup (Mu K p b)} (r : Compatible E h.subgroup.subtype)
local notation "c" => h.generator

omit [CharZero K] in
include r in
theorem real_sign (x : Mu K p b) (hx : E c x = x) :
    valMu x = 1 ∨ valMu x = -1 := by
  obtain ⟨ι,_,hc⟩ := h.lift
  have he : star (ι (valMu x)) = ι (valMu x) :=
    (hc _).symm.trans (congrArg ι ((r c x).symm.trans (congrArg valMu hx)))
  have hp := RealLift.circle (NeZero.ne (p^b)) (ι (valMu x))
    (by rw [←map_pow,val_power,map_one])
  rw [he,←map_mul,←map_one ι] at hp
  exact mul_self_eq_one_iff.mp (ι.injective hp)

theorem summand (z : ZTwo E) :
    AtReal.brauer h (NormSymbol.brauer r (qTwo E z)) =
      if valMu (entry c z) = -1 then midpoint else 0 := by
  obtain ⟨ι,_,hc⟩ := h.lift
  have ht : valSc (entry c (intoBrauer r z)) = valMu (entry c z) := by
    change _ = valSc (entry c z).val
    rw [entry,entry,AddSubgroup.coe_sub,r.acts]
    rfl
  rw [NormSymbol.brauer_value,brauer_value h ι hc,ht]
  rcases real_sign h r (entry c z) (entry_fixed (real_generator h) z) with e|e
  · rw [e,map_one,Complex.one_re,if_pos zero_lt_one,if_neg (by norm_num : (1 : AlgebraicClosure K) ≠ -1)]
  rw [e,map_neg,map_one,Complex.neg_re,Complex.one_re,if_neg (by norm_num),if_pos rfl]

theorem odd_zero (hp : p ≠ 2) (x : HTwo E) :
    AtReal.brauer h (NormSymbol.brauer r x) = 0 := by
  obtain ⟨z,rfl⟩ := onto _ _ x
  rw [summand h r z]
  apply if_neg
  intro hn
  have ho : Odd (p^b) := ((Fact.out : Nat.Prime p).odd_of_ne_two hp).pow
  have hv := val_power (entry c z)
  rw [hn,ho.neg_one_pow] at hv
  exact (by norm_num : (-1 : AlgebraicClosure K) ≠ 1) hv


theorem dyadic_midpoint (hb : 0 < b) (hp : p = 2) :
    ∃ x : HTwo E, AtReal.brauer h (NormSymbol.brauer r x) = midpoint := by
  letI := discrete_real h
  let u : (AlgebraicClosure K)ˣ := -1
  have hu : u ^ (p^b) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    have he : Even (p^b) := hp.symm ▸ (even_two.pow_of_ne_zero hb.ne')
    exact he.neg_one_pow
  let a : Mu K p b := ⟨Additive.ofMul u,by
    change p^b • Additive.ofMul u = 0
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    exact hu⟩
  have ha : valMu a = -1 := rfl
  have hf : a ∈ invariants E := by
    apply (mem_invariants _).mpr
    intro v
    apply valMu_injective
    rw [r v a,ha,map_neg,map_one]
  let z : ZTwo E := ⟨normalForm E 0 ⟨a,hf⟩,IsLocallyConstant.of_discrete _,
    normal_is_cycle (real_generator h) _ _ _⟩
  have he : entry c z = a := by
    simp [z,entry,normalForm,(real_generator h).ne]
  exact ⟨qTwo E z,by rw [summand h r z,he,if_pos ha]⟩

end BUFM.CompactSupport.AtReal.Comparison
end

#print axioms BUFM.CompactSupport.AtReal.Comparison.summand
#print axioms BUFM.CompactSupport.AtReal.Comparison.odd_zero

#print axioms BUFM.CompactSupport.AtReal.Comparison.dyadic_midpoint


end


-- JrRecLogIntegral
section








/-! # Normalization of Chebotarev's logarithmic integral -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 2100000

def Li (x : ℝ) := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

namespace Li
theorem derivative {x : ℝ} (hx : 2 ≤ x) : HasDerivAt Li (Real.log x)⁻¹ x := by
  have hc {t : ℝ} (ht : 2 ≤ t) : ContinuousAt (fun z ↦ (Real.log z)⁻¹) t :=
    (Real.continuousAt_log (by linarith : t ≠ 0)).inv₀ (Real.log_pos (by linarith)).ne'
  have hi : IntervalIntegrable (fun z ↦ (Real.log z)⁻¹) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact ContinuousOn.integrableOn_Icc fun _ h ↦ (hc h.1).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    Real.measurable_log.inv.stronglyMeasurable.stronglyMeasurableAtFilter (hc hx)

def diff (c x : ℝ) := Li x - c * (x / Real.log x)
def slope (c x : ℝ) := (1 - c + c * (Real.log x)⁻¹) / Real.log x

theorem derivative_diff (c : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (diff c) (slope c x) x := by
  have hx₀ : x ≠ 0 := by linarith
  have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  convert (derivative hx).sub ((((hasDerivAt_id' x).div (Real.hasDerivAt_log hx₀) hl)).const_mul c)
    using 1
  unfold slope
  field_simp
  ring

theorem limit_num (c : ℝ) :
    Tendsto (fun x ↦ 1 - c + c * (Real.log x)⁻¹) atTop (𝓝 (1 - c)) := by
  simpa only [mul_zero,add_zero] using
    (Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul c).const_add (1 - c)

theorem limit_line (b c : ℝ) :
    Tendsto (fun x ↦ b * (Real.log x / x) + c) atTop (𝓝 c) := by
  simpa only [mul_zero,zero_add] using
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul b).add_const c

theorem eq_line (c : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    Li x * (Real.log x / x) = diff c x * (Real.log x / x) + c := by
  have hx₀ : x ≠ 0 := by linarith
  have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  unfold diff
  field_simp

theorem normalized : Tendsto (fun x ↦ Li x * (Real.log x / x)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c,hac,hc⟩ := exists_between ha
    obtain ⟨b,hb⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 : ℝ)).and
      ((limit_num c).eventually (lt_mem_nhds (sub_pos.mpr hc))))
    have hm : MonotoneOn (diff c) (Ici b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f':=slope c) (convex_Ici b)
        (fun x hx ↦ (derivative_diff c (hb x hx).1).continuousAt.continuousWithinAt)
        (fun x hx ↦ (derivative_diff c (hb x (interior_subset hx)).1).hasDerivWithinAt)
        (fun x hx ↦ by
          obtain ⟨h,h'⟩ := hb x (interior_subset hx)
          exact div_nonneg h'.le (Real.log_pos (by linarith)).le)
    filter_upwards [eventually_ge_atTop b,(limit_line (diff c b) c).eventually
      (lt_mem_nhds hac)] with x h h'
    rw [eq_line c (hb x h).1]
    have hx := (hb x h).1
    exact h'.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right
      (hm left_mem_Ici h h) (div_nonneg (Real.log_nonneg (by linarith : 1 ≤ x)) (by linarith : 0 ≤ x))) _)
  · intro a ha
    obtain ⟨c,hc,hca⟩ := exists_between ha
    obtain ⟨b,hb⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 : ℝ)).and
      ((limit_num c).eventually (gt_mem_nhds (sub_neg.mpr hc))))
    have hm : AntitoneOn (diff c) (Ici b) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (f':=slope c) (convex_Ici b)
        (fun x hx ↦ (derivative_diff c (hb x hx).1).continuousAt.continuousWithinAt)
        (fun x hx ↦ (derivative_diff c (hb x (interior_subset hx)).1).hasDerivWithinAt)
        (fun x hx ↦ by
          obtain ⟨h,h'⟩ := hb x (interior_subset hx)
          exact div_nonpos_of_nonpos_of_nonneg h'.le (Real.log_pos (by linarith)).le)
    filter_upwards [eventually_ge_atTop b,(limit_line (diff c b) c).eventually
      (gt_mem_nhds hca)] with x h h'
    rw [eq_line c (hb x h).1]
    have hx := (hb x h).1
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right
      (hm left_mem_Ici h h) (div_nonneg (Real.log_nonneg (by linarith : 1 ≤ x)) (by linarith : 0 ≤ x))) _) h'

end Li
end BUFM.PositiveBG.Journal
end
#print axioms BUFM.PositiveBG.Journal.Li.normalized

end


-- JrRecCount
section



/-! # From the unramified count in a specified conjugacy class to positive density -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Primes.IntegralLevels
open NumberField IntermediateField Reduction Marked InertialSupport Filter Topology
open PositiveBG.Journal
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2200000

namespace ClassCount
variable (E : Layer K) [FiniteDimensional K E]

def primes (σ : E ≃ₐ[K] E) : Set (Place K) :=
  {v | ∃ P : Ideal (𝓞 E), P.IsPrime ∧ Ideal.under (𝓞 K) P = v.val ∧
    Ideal.ramificationIdx (algebraMap (𝓞 K) (𝓞 E)) v.val P = 1 ∧
    ∃ g : E ≃ₐ[K] E, IsConj σ g ∧
      ∀ x : 𝓞 E, (galRestrict (𝓞 K) K E (𝓞 E) g) x - x ^ norm v ∈ P}

def weight (σ : E ≃ₐ[K] E) : ℝ :=
  (Set.ncard {g | IsConj σ g} : ℝ) / Nat.card (E ≃ₐ[K] E)

theorem weight_pos (σ : E ≃ₐ[K] E) : 0 < weight E σ := by
  have h : ({g | IsConj σ g} : Set (E ≃ₐ[K] E)).Nonempty := ⟨σ,IsConj.refl _⟩
  exact div_pos (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr h)) (Nat.cast_pos.mpr Nat.card_pos)

def count (σ : E ≃ₐ[K] E) (x : ℝ) : ℝ :=
  ({v ∈ primes E σ | (norm v : ℝ) ≤ x} : Set (Place K)).ncard

end ClassCount

/-- The counting form of Chebotarev with denominator Li(x). -/
def ClassCount (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (E : Layer K) [FiniteDimensional K E] [IsGalois K E] (σ : E ≃ₐ[K] E),
    Tendsto (fun x ↦ ClassCount.count E σ x / Li x) atTop (𝓝 (ClassCount.weight E σ))

open ClassCount
theorem ClassCount.density (h : ClassCount K) : ConjugacyDensity K := by
  intro E _ _ σ
  refine ⟨primes E σ,⟨weight E σ,weight_pos E σ,?_⟩,?_⟩
  · have ht := (h E σ).mul Li.normalized
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [Li.normalized.eventually (lt_mem_nhds zero_lt_one)] with x hx
    have hne : Li x ≠ 0 := fun e ↦ by rw [e,zero_mul] at hx; exact lt_irrefl _ hx
    change count E σ x / Li x * (Li x * (Real.log x / x)) = count E σ x * _
    rw [← mul_assoc,div_mul_cancel₀ _ hne]
  rintro v ⟨P,hp,hu,_,g,hg,hc⟩
  obtain ⟨τ,rfl⟩ := isConj_iff.mp hg
  exact ⟨τ,P,hp,hu,hc⟩

end BUFM.Primes.IntegralLevels
end
#print axioms BUFM.Primes.IntegralLevels.ClassCount.density

end
