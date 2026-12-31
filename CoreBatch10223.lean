import KDMaps
import CoreBatch10151
import CoreBatch00299
import CoreBatch00464
import Mathlib.Algebra.Field.ULift
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem


-- KDOrbit
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}

namespace Orbit
variable {X Y : Type u} [MulAction G X] [MulAction G Y]

def sumAction (G X Y : Type u) [Group G] [MulAction G X] [MulAction G Y] :
    MulAction G (X ⊕ Y) where
  smul g x := Sum.map (g • ·) (g • ·) x
  one_smul x := by
    cases x with
    | inl t => exact congrArg Sum.inl (one_smul G t)
    | inr t => exact congrArg Sum.inr (one_smul G t)
  mul_smul g h x := by
    cases x with
    | inl t => exact congrArg Sum.inl (mul_smul g h t)
    | inr t => exact congrArg Sum.inr (mul_smul g h t)

attribute [local instance] sumAction

def number (X : Type u) [MulAction G X] (g : G) : ℕ :=
  Nat.card {x : X // g⁻¹ • x = x}

lemma number_one (G X : Type u) [Group G] [MulAction G X] : number X (1:G) = Nat.card X := by
  simp only [number,inv_one,one_smul]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))

lemma number_coset (g : G) [Finite G] : 0 < number (G ⧸ Subgroup.zpowers g) g := by
  let H := Subgroup.zpowers g
  have he : g⁻¹ • (Vector.origin H) = Vector.origin H :=
    by
      unfold Vector.origin
      rw [MulAction.Quotient.smul_mk,smul_eq_mul,mul_one]
      apply QuotientGroup.eq.mpr
      rw [inv_inv,mul_one]
      exact Subgroup.mem_zpowers _
  exact Nat.card_pos_iff.mpr ⟨⟨⟨_,he⟩⟩,inferInstance⟩

lemma number_sum (X Y : Type u) [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (g : G) : number (X ⊕ Y) g = number X g + number Y g := by
  unfold number
  rw [← Nat.card_sum]
  let l := {x : X // g⁻¹ • x = x}
  let r := {y : Y // g⁻¹ • y = y}
  let f : l ⊕ r → {z : X ⊕ Y // g⁻¹ • z = z}
    | .inl x => ⟨.inl x.val,congrArg Sum.inl x.property⟩
    | .inr y => ⟨.inr y.val,congrArg Sum.inr y.property⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (⟨x,hx⟩|⟨y,hy⟩) (⟨a,ha⟩|⟨b,hb⟩) h <;> simp_all [f,l,r]
  · rintro ⟨x|y,h⟩
    · exact ⟨.inl ⟨x,Sum.inl.inj h⟩,rfl⟩
    · exact ⟨.inr ⟨y,Sum.inr.inj h⟩,rfl⟩

lemma number_prod (X Y : Type u) [MulAction G X] [MulAction G Y] (g : G) :
    number (X × Y) g = number X g * number Y g := by
  unfold number
  rw [← Nat.card_prod]
  exact Nat.card_congr {
    toFun := fun x => (⟨x.val.1,congrArg Prod.fst x.property⟩,⟨x.val.2,congrArg Prod.snd x.property⟩)
    invFun := fun x => ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def twist (X : Type u) [MulAction G X] (A : Action G M) : Action G (X → M) where
  toFun g := {
    toFun := fun x t => A g (x (g⁻¹ • t))
    map_zero' := funext fun _ => map_zero _
    map_add' := fun x y => funext fun t => map_add _ (x _) (y _) }
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    funext t
    change A 1 (x ((1:G)⁻¹ • t)) = x t
    rw [inv_one,one_smul,map_one,AddMonoid.End.one_apply]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    funext t
    change A (g*h) (x ((g*h)⁻¹ • t)) = _
    rw [act_mul,mul_inv_rev,mul_smul]
    rfl

def base (G X : Type u) [Group G] [MulAction G X] (k : Type*) [AddCommGroup k] :
    G →* AddMonoid.End (X → k) where
  toFun g := {
    toFun := fun x t => x (g⁻¹ • t)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    funext t
    change x ((1:G)⁻¹ • t) = x t
    rw [inv_one,one_smul]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    funext t
    change x ((g*h)⁻¹ • t) = x (h⁻¹ • g⁻¹ • t)
    rw [mul_inv_rev,mul_smul]

abbrev plain (G X : Type u) [Group G] [MulAction G X] : Action G (X → ℤ) :=
  base G X ℤ

end Orbit
end BUFM.PositiveBG.Signed
end

end


-- KDTrace
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Orbit
open TraceCriterion _root_.BUFM.Isobaric.FrobeniusAction
variable {k : Type u} [Field k] [CharZero k]
variable [Finite G] [Module k M] [Module k N]

lemma finite_split (r : G →* Module.End k M) : TraceCriterion.Split r := by
  intro U hu
  obtain ⟨V,hv⟩ := U.exists_isCompl
  let P := project hv
  have hp : LinearMap.IsProj U P := ⟨projected hv,fun _ => project_left hv⟩
  haveI : Finite (orbit r P) := Set.finite_range _
  letI := Fintype.ofFinite (orbit r P)
  refine ⟨LinearMap.ker (average r P),?_,(average_projects hu hp).isCompl⟩
  intro g x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [average_equivariant g,hx,map_zero]

lemma compare [FiniteDimensional k M] [FiniteDimensional k N]
    (r : G →* Module.End k M) (s : G →* Module.End k N)
    (h : ∀ g, LinearMap.trace k M (r g) = LinearMap.trace k N (s g)) :
    ∃ f : M ≃ₗ[k] N, ∀ g m, f (r g m) = s g (f m) := by
  have hc := h 1
  rw [map_one r,map_one s,Module.End.one_eq_id,Module.End.one_eq_id,
    LinearMap.trace_id,LinearMap.trace_id] at hc
  let e := LinearEquiv.ofFinrankEq M N (Nat.cast_injective hc)
  let t : G →* Module.End k N := e.conjRingEquiv.toMonoidHom.comp r
  have ht (g : G) : LinearMap.trace k N (t g) = LinearMap.trace k N (s g) :=
    (LinearMap.trace_conj' (r g) e).trans (h g)
  obtain ⟨u,hu⟩ := trace_criterion (finite_split t) (finite_split s) ht
  refine ⟨e.trans u,fun g m => ?_⟩
  have he : t g (e m) = e (r g m) := by
    change e (r g (e.symm (e m))) = _
    rw [e.symm_apply_apply]
  exact (congrArg u he.symm).trans (hu _ _)

variable (G X : Type u) [Group G] [MulAction G X]
def lin (k : Type u) [Field k] : G →* Module.End k (X → k) where
  toFun g := {
    toFun := fun x t => x (g⁻¹ • t)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun x => funext fun t => by
    change x ((1:G)⁻¹ • t) = x t
    rw [inv_one,one_smul]
  map_mul' g h := LinearMap.ext fun x => funext fun t => by
    change x ((g*h)⁻¹ • t) = x (h⁻¹ • g⁻¹ • t)
    rw [mul_inv_rev,mul_smul]

lemma lin_trace [Finite X] (g : G) (k : Type u) [Field k] :
    LinearMap.trace k (X → k) (lin G X k g) = number X g := by
  letI := Fintype.ofFinite X
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k X)]
  unfold Matrix.trace number
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr]
  change (Pi.basisFun k X x) (g⁻¹ • x) = _
  simp [Pi.basisFun_apply,Pi.single_apply]

end Orbit
end BUFM.PositiveBG.Signed
end

end


-- KDIntegers
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Orbit
open Slice
variable (X : Type u) (p : ℕ)
abbrev red : (X → ℤ) →+ (X → ZMod p) :=
  (Int.castRingHom (ZMod p)).toAddMonoidHom.compLeft X

lemma red_eq (x : X → ℤ) : red X p x = 0 ↔ ∃ y, p • y = x := by
  constructor
  · intro h
    have he (i : X) : (p : ℤ) ∣ x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose y hy using he
    exact ⟨y,funext fun i => by rw [Pi.smul_apply,nsmul_eq_mul,← hy]⟩
  · rintro ⟨y,rfl⟩
    funext i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact dvd_mul_right _ _

def rez : mod p (X → ℤ) →+ (X → ZMod p) :=
  QuotientAddGroup.lift _ (red X p) (fun x hx => (red_eq X p x).mpr hx)

lemma rez_apply (x : X → ℤ) : rez X p (take p _ x) = red X p x := rfl
lemma rez_bij : Function.Bijective (rez X p) := by
  constructor
  · intro x y h
    rw [← sub_eq_zero,← map_sub] at h
    rw [← sub_eq_zero]
    revert h
    generalize x - y = z
    obtain ⟨w,rfl⟩ := take_surj p z
    rw [rez_apply,red_eq,take_eq]
    exact id
  · intro x
    choose y hy using fun i => ZMod.intCast_surjective (x i)
    exact ⟨take p _ y,funext hy⟩

lemma rez_equiv (G : Type u) [Group G] [MulAction G X] :
    LocalRank.Equivariant (rem p (plain G X)) (base G X (ZMod p)) (rez X p) := by
  intro g x
  obtain ⟨y,rfl⟩ := take_surj p x
  rfl

lemma integer_tor [NeZero p] : Subsingleton (tors p (X → ℤ)) := by
  refine ⟨fun x y => Subtype.ext (funext fun i => nsmul_right_injective (NeZero.ne p) ?_)⟩
  exact congrFun ( (show p • x.val = 0 from x.property).trans (show p • y.val = 0 from y.property).symm) i

lemma integer_parts [Finite X] [NeZero p] : Parts p (X → ℤ) := by
  haveI := integer_tor X p
  exact ⟨inferInstance,Finite.of_injective _ (rez_bij X p).1⟩

lemma finite_quotient {N : Type u} [AddCommGroup N] (S : AddSubgroup N)
    {n : ℕ} (h : Parts n N) (e : ∀ v : N, n • v ∈ S) : Finite (N ⧸ S) := by
  haveI := h.right
  let f : mod n N →+ (N ⧸ S) :=
    QuotientAddGroup.lift _ (QuotientAddGroup.mk' S) (by
      rintro _ ⟨v,rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mpr (e v))
  refine Finite.of_surjective f ?_
  intro x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective S x
  exact ⟨take n N v,rfl⟩
end Orbit
end BUFM.PositiveBG.Signed
end

end


-- KDDenominator
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Orbit
abbrev R := ULift.{u} ℚ
instance zeroChar : CharZero R.{u} where
  cast_injective _ _ h := Nat.cast_injective (R:=ℚ) (congrArg ULift.down h)

variable (X : Type u)
abbrev embed : (X → ℤ) →+ (X → R.{u}) :=
  (Int.castRingHom R).toAddMonoidHom.compLeft X
lemma embed_inj : Function.Injective (embed X) :=
  fun x y h => funext fun i => Int.cast_injective (show (x i : R.{u}) = (y i : R.{u}) from congrFun h i)

lemma multiple [Finite X] (v : X → R.{u}) : ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ (embed X).range := by
  letI := Fintype.ofFinite X
  let d := fun i => (v i).down.den
  let n := ∏ i, d i
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (v i).down.den_ne_zero)
  have h (i : X) : ∃ z : ℤ, (z : R.{u}) = n • v i := by
    obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    refine ⟨m • (v i).down.num,ULift.ringEquiv.injective ?_⟩
    rw [map_intCast,map_nsmul]
    change ((m • (v i).down.num : ℤ) : ℚ) = n • (v i).down
    rw [show n = d i * m from hm,mul_comm,mul_smul]
    simp only [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,d,Rat.den_mul_eq_num]
  choose z hz using h
  exact ⟨n,hn,z,funext hz⟩

lemma clear [Finite X] {Y : Type u} [Finite Y] (e : (X → R.{u}) ≃ₗ[R] (Y → R.{u})) :
    ∃ (n : ℕ) (f : (X → ℤ) →+ (Y → ℤ)), n ≠ 0 ∧ ∀ v, embed Y (f v) = n • e (embed X v) := by
  letI := Fintype.ofFinite X
  let u := fun i : X => e (embed X (Pi.single i 1))
  choose d hd hu using fun i => multiple Y (u i)
  let n := ∏ i, d i
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  have hnu (i : X) : n • u i ∈ (embed Y).range := by
    obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [show n = d i * m from hm,mul_comm,mul_smul]
    exact AddSubgroup.nsmul_mem _ (hu _) _
  have h (v : X → ℤ) : n • e (embed X v) ∈ (embed Y).range := by
    have hv : v = ∑ i, v i • Pi.single i (1 : ℤ) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [hv,map_sum,map_sum,Finset.smul_sum]
    apply AddSubgroup.sum_mem
    intro i _
    rw [map_zsmul,map_zsmul,smul_comm n]
    exact AddSubgroup.zsmul_mem _ (hnu _) _
  choose f hf using h
  refine ⟨n,AddMonoidHom.mk' f ?_,hn,hf⟩
  intro a b
  apply embed_inj
  rw [hf,map_add,map_add,map_add,hf,hf,smul_add]
end Orbit
end BUFM.PositiveBG.Signed
end

end


-- KDComparison
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Orbit
variable {X Y : Type u} [MulAction G X] [MulAction G Y]
variable {p : ℕ} [Fact p.Prime] (F : Mass G p)
variable [Finite X] [Finite Y]
lemma integral [Finite G] (h : ∀ g : G, number X g = number Y g) :
    F.norm (plain G X) = F.norm (plain G Y) := by
  let r := lin G X R.{u}
  let s := lin G Y R.{u}
  obtain ⟨e,he⟩ := compare r s (fun g => by
    rw [lin_trace G X,lin_trace G Y,h])
  obtain ⟨n,f,hn,hf⟩ := clear X e
  obtain ⟨m,k,hm,hk⟩ := clear Y e.symm
  have hq (y : Y → ℤ) : (n*m) • y ∈ f.range := by
    refine ⟨k y,embed_inj _ ?_⟩
    rw [hf,hk,map_nsmul,e.apply_symm_apply,map_nsmul,mul_smul]
  haveI : NeZero (n*m) := ⟨mul_ne_zero hn hm⟩
  haveI := finite_quotient f.range (integer_parts Y (n*m)) hq
  refine F.norm_embed (i:=f) ?_ ?_ (integer_parts X p)
  · intro g x
    apply embed_inj
    rw [hf]
    change n • e (r g (embed X x)) = s g (embed Y (f x))
    rw [he,hf,map_nsmul]
  · intro x y hxy
    have heq : n • e (embed X x) = n • e (embed X y) := by rw [← hf,← hf,hxy]
    apply embed_inj
    apply e.injective
    funext i
    have hni := congrFun heq i
    rw [Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at hni
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hni

attribute [local instance] sumAction

def inl (X Y : Type u) : (X → ℤ) →+ (X ⊕ Y → ℤ) :=
  AddMonoidHom.mk' (fun x => Sum.elim x (fun _ => 0)) fun a b => funext fun t => by
    cases t with
    | inl => rfl
    | inr => exact (add_zero _).symm
def right (X Y : Type u) : (X ⊕ Y → ℤ) →+ (Y → ℤ) :=
  AddMonoidHom.mk' (fun x y => x (.inr y)) fun _ _ => rfl

lemma concat (X Y : Type u) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y] :
    F.norm (plain G (X ⊕ Y)) = F.norm (plain G X) * F.norm (plain G Y) := by
  refine F.norm_exact (i:=inl X Y) (q:=right X Y) ?_ (integer_parts X p) (integer_parts Y p)
  refine ⟨?_,fun _ _ => rfl,?_,?_,?_⟩
  · intro g v
    funext x
    cases x <;> rfl
  · exact fun a b h => funext fun t => congrFun h (.inl t)
  · exact fun y => ⟨Sum.elim (fun _ => 0) y,rfl⟩
  · intro z
    constructor
    · intro h
      refine ⟨fun x => z (.inl x),funext fun t => ?_⟩
      cases t with
      | inl => rfl
      | inr y => exact (congrFun h y).symm
    · rintro ⟨x,rfl⟩
      rfl
end Orbit
end BUFM.PositiveBG.Signed
end

end


-- KDCyclic
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Orbit
attribute [local instance] sumAction
variable {p : ℕ} [Fact p.Prime] (F : Mass G p)

lemma copies (X : Type u) [MulAction G X] [Finite X] (n : ℕ) (hn : 0 < n) :
    ∃ (Z : Type u) (_ : MulAction G Z) (_ : Finite Z),
      F.norm (plain G Z) = F.norm (plain G X) ^ n ∧
      ∀ g : G, number Z g = n * number X g := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    clear hn
    induction n with
    | zero => exact ⟨X,inferInstance,inferInstance,(pow_one _).symm,fun _ => (one_mul _).symm⟩
    | succ n ih =>
      obtain ⟨Z,_,_,hz,h⟩ := ih
      exact ⟨Z ⊕ X,inferInstance,inferInstance,by rw [concat,hz,pow_succ _ (n+1)],
        fun g => by rw [number_sum,h,Nat.succ_mul (n+1)]⟩

variable [Finite G]
lemma eliminate
    (h : ∀ (g : G) (X : Type u) [MulAction G X] [Finite X],
      F.norm (plain G ((G ⧸ Subgroup.zpowers g) × X)) = 1)
    (t : Finset G) (X Y : Type u) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]
    (e : ∀ g : G, g ∉ t → number X g = number Y g) :
    F.norm (plain G X) = F.norm (plain G Y) := by
  induction t using Finset.induction_on generalizing X Y with
  | empty => exact integral F (fun g => e g (by simp))
  | @insert g t _ ih =>
    let O := G ⧸ Subgroup.zpowers g
    let n := number O g
    have hn : 0 < n := number_coset g
    obtain ⟨L,_,_,hl,hl'⟩ := copies F X n hn
    obtain ⟨R,_,_,hr,hr'⟩ := copies F Y n hn
    have he (a : G) (ha : a ∉ t) :
        number ((O × X) ⊕ R) a = number ((O × Y) ⊕ L) a := by
      rw [number_sum,number_sum,number_prod,number_prod,hl',hr']
      by_cases hag : a = g
      · subst a
        exact add_comm _ _
      · rw [e a (by simp [ha,hag])]
    have hs := ih _ _ he
    rw [concat,concat,h g X,h g Y,one_mul,one_mul,hl,hr] at hs
    exact (pow_left_inj₀ (F.norm_pos _ (integer_parts X p)).le
      (F.norm_pos _ (integer_parts Y p)).le hn.ne').mp hs.symm

lemma artin
    (h : ∀ (g : G) (X : Type u) [MulAction G X] [Finite X],
      F.norm (plain G ((G ⧸ Subgroup.zpowers g) × X)) = 1)
    (X : Type u) [MulAction G X] [Finite X] : F.norm (plain G X) = 1 := by
  letI := Fintype.ofFinite G
  have he := eliminate F h Finset.univ (X ⊕ X) X (fun g h => (h (Finset.mem_univ _)).elim)
  rw [concat] at he
  exact (mul_eq_left₀ (F.norm_pos _ (integer_parts X p)).ne').mp he
end Orbit
end BUFM.PositiveBG.Signed
end

end


-- KDLattice
section





set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Module
namespace Archimedean

lemma rank_zero {X : Type u} [AddCommGroup X] [Module.Finite ℤ X] :
    finrank ℤ X = 0 ↔ Module.IsTorsion ℤ X := by
  rw [← Nat.cast_inj (R:=Cardinal),Module.finrank_eq_rank,Nat.cast_zero,rank_eq_zero_iff]
  simp [Module.IsTorsion,mem_nonZeroDivisors_iff_ne_zero]

lemma finite_coker [Module.Finite ℤ N] (i : M →+ N) (hi : Function.Injective i)
    (r : finrank ℤ M = finrank ℤ N) : Finite (N ⧸ i.range) := by
  let f := i.toIntLinearMap
  have e : finrank ℤ (LinearMap.range f) = finrank ℤ M := LinearMap.finrank_range_of_inj hi
  have t := Module.finrank_quotient_add_finrank_le (LinearMap.range f)
  have h : finrank ℤ (N ⧸ LinearMap.range f) = 0 := by omega
  exact Module.finite_of_fg_torsion (N ⧸ LinearMap.range f) (rank_zero.mp h)

lemma rank_finite_ker [Module.Finite ℤ M] (i : M →+ N) (hi : Function.Surjective i)
    (hf : Finite i.ker) : finrank ℤ M = finrank ℤ N := by
  let f := i.toIntLinearMap
  haveI : Finite (LinearMap.ker f) := ‹Finite i.ker›
  have h (x : M) (hx : i x = 0) : (Nat.card i.ker : ℤ) • x = 0 := by
    rw [natCast_zsmul]
    exact congrArg (fun z : i.ker => z.val)
      (show Nat.card i.ker • (⟨x,hx⟩ : i.ker) = 0 from card_nsmul_eq_zero')
  have hN : Module.rank ℤ M ≤ Module.rank ℤ N := by
    rw [Module.rank]
    have := nonempty_linearIndependent_set ℤ M
    refine ciSup_le (fun ⟨s,hs⟩ => LinearIndependent.cardinal_le_rank (v:=fun x : s => f x.val) ?_)
    rw [LinearIndepOn,linearIndependent_iff'] at hs
    rw [linearIndependent_iff']
    intro t g hg x hx
    simp only [← map_smul,← map_sum] at hg
    have z := h _ hg
    simp only [Finset.smul_sum,smul_smul] at z
    exact (mul_eq_zero.mp (hs t _ z x hx)).resolve_left
      (by exact_mod_cast (Nat.card_pos (α:=i.ker)).ne')
  have hM := rank_range_le f
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective f from hi),rank_top] at hM
  exact congrArg Cardinal.toNat (le_antisymm hN hM)
abbrev axis := PUnit.{u+1} → ℤ

open NumberField
open scoped NumberField
lemma unit_rank (K : Type u) [Field K] [NumberField K] :
    finrank ℤ (Additive (𝓞 K)ˣ × axis.{u}) = finrank ℤ (InfinitePlace K → ℤ) := by
  letI : Module ℤ (Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) := AddCommGroup.toIntModule (Additive ((𝓞 K)ˣ ⧸ Units.torsion K))
  let f := (QuotientGroup.mk' (Units.torsion K)).toAdditive
  let j := f.prodMap (AddMonoidHom.id axis.{u})
  have hi : Function.Surjective j := by
    intro x
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (Units.torsion K) x.1.toMul
    exact ⟨(Additive.ofMul y,x.2),Prod.ext (Additive.toMul.injective hy) rfl⟩
  have hj : Finite j.ker := by
    let a (x : j.ker) : Units.torsion K :=
      ⟨x.val.1.toMul,(QuotientGroup.eq_one_iff _).mp
        (congrArg (fun m => Additive.toMul m.1) (show j x.val = 0 from x.property))⟩
    have h (x : j.ker) : x.val.2 = 0 := congrArg Prod.snd (show j x.val = 0 from x.property)
    exact Finite.of_injective a fun x y e => Subtype.ext (Prod.ext
      (Additive.toMul.injective (congrArg Subtype.val e)) ((h x).trans (h y).symm))
  refine (rank_finite_ker (M:=Additive (𝓞 K)ˣ × axis.{u}) (N:=Additive ((𝓞 K)ˣ ⧸ Units.torsion K) × axis.{u}) j hi hj).trans ?_
  refine (Module.finrank_prod (R:=ℤ) (M:=Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) (M':=axis.{u})).trans ?_
  rw [Units.rank_modTorsion,Units.rank,
    Module.finrank_pi,Module.finrank_pi,show Fintype.card PUnit.{u+1} = 1 from Fintype.card_unique]
  have := Fintype.card_pos (α:=InfinitePlace K)
  omega
end Archimedean
end BUFM.PositiveBG.Signed
end

end


-- KDSign
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Archimedean
variable {X : Type u} [Fintype X]
def weighted (u : X → M) : (X → ℤ) →+ M × axis.{u} where
  toFun f := (∑ x, f x • u x,fun _ => ∑ x, f x)
  map_zero' := by ext <;> simp
  map_add' f h := by ext <;> simp [add_smul,Finset.sum_add_distrib]

lemma sign_injective (u : X → M) (D : X → M →+ ℝ)
    (ha : ∀ m, ∑ w, D w m = 0) (hb : ∀ x y, y ≠ x → D y (u x) < 0) :
    Function.Injective (weighted u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  have hm : (∑ x, f x • u x) = 0 := congrArg Prod.fst h
  have hz : (∑ x, f x) = 0 := congrArg (fun v => v.2 PUnit.unit) h
  let s := Finset.univ.filter (fun x => 0 < f x)
  have hmem (x : X) : x ∈ s ↔ 0 < f x := by simp [s]
  by_cases hs : s.Nonempty
  · exfalso
    obtain ⟨a,ha'⟩ := hs
    have ht : sᶜ.Nonempty := by
      by_contra ht
      have h' : ∀ x, 0 < f x := fun x => (hmem x).mp
        (by by_contra h;exact ht ⟨x,Finset.mem_compl.mpr h⟩)
      exact (Finset.sum_pos (s:=Finset.univ) (f:=f) (fun x _ => h' x) ⟨a,Finset.mem_univ _⟩).ne' hz
    let E : M →+ ℝ := AddMonoidHom.mk' (fun m => ∑ w ∈ s, D w m)
      (fun a b => by simp only [map_add,Finset.sum_add_distrib])
    have hE (m : M) : E m = ∑ w ∈ s, D w m := rfl
    have pos (x : X) (hx : x ∈ s) : 0 < E (u x) := by
      have e := Finset.sum_add_sum_compl s (fun w => D w (u x))
      rw [ha] at e
      have h' : ∑ w ∈ sᶜ, D w (u x) < 0 := Finset.sum_neg
        (fun w hw => hb x w (fun he => Finset.mem_compl.mp hw (he.symm ▸ hx))) ht
      rw [hE]
      linarith
    have neg (x : X) (hx : x ∉ s) : E (u x) < 0 := by
      rw [hE]
      exact Finset.sum_neg (fun w hw => hb x w (fun he => hx (he ▸ hw))) ⟨a,ha'⟩
    have h' : 0 < ∑ x, (f x : ℝ) * E (u x) := by
      apply Finset.sum_pos'
      · intro x _
        by_cases h : x ∈ s
        · exact (mul_pos (by exact_mod_cast (hmem x).mp h) (pos x h)).le
        · have he := le_of_not_gt (mt (hmem x).mpr h)
          exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast he) (neg x h).le
      exact ⟨a,Finset.mem_univ _,mul_pos (by exact_mod_cast (hmem a).mp ha') (pos _ ha')⟩
    have hl := congrArg E hm
    simp only [map_sum,map_zsmul,zsmul_eq_mul,map_zero] at hl
    exact h'.ne' hl
  · have hc : ∀ x, f x ≤ 0 := fun x => le_of_not_gt fun h => hs ⟨x,(hmem x).mpr h⟩
    funext x
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hc i)).mp hz x (Finset.mem_univ x)
end Archimedean
end BUFM.PositiveBG.Signed
end

end
