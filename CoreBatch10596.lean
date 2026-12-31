import CoreBatch10233
import BUFM.DemuSlots
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.Galois.Basic
import CoreBatch10554
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots


-- RedMCentre
section

/-! # A central prime order coordinate in a finite p-group -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ}

structure Centre (p : ℕ) (T : Type u) [Group T] where
  ι : Multiplicative (ZMod p) →* T
  inj : Function.Injective ι
  comm : ∀ (a : Multiplicative (ZMod p)) (g : T), g * ι a = ι a * g

theorem centre_exists [Fact p.Prime] [Nontrivial T] [Finite T] (hp : IsPGroup p T) :
    Nonempty (Centre p T) := by
  haveI : Nontrivial (Subgroup.center T) := hp.center_nontrivial
  have hd : p ∣ Nat.card (Subgroup.center T) := (hp.to_subgroup _).card_eq_or_dvd.resolve_left
    (ne_of_gt Finite.one_lt_card)
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hd
  let Z := Subgroup.zpowers g
  have he : Nat.card Z = p := (Nat.card_zpowers g).trans hg
  have hc : Nat.card (Multiplicative (ZMod p)) = p := by
    change Nat.card (ZMod p) = p
    rw [Nat.card_eq_fintype_card,ZMod.card]
  let e := mulEquivOfPrimeCardEq hc he
  let ι := (Subgroup.center T).subtype.comp (Z.subtype.comp e.toMonoidHom)
  have hi : Function.Injective ι :=
    Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  exact ⟨ι,hi,fun a h ↦ (Subgroup.mem_center_iff.mp (e a).val.property) h⟩

namespace Centre
variable (C : Centre p T)

def i (a : ZMod p) := C.ι (.ofAdd a)
theorem inj_i : Function.Injective C.i := C.inj.comp Multiplicative.ofAdd.injective
theorem mul (x : T) (a : ZMod p) : x * C.i a = C.i a * x := C.comm _ _
theorem zero : C.i 0 = 1 := C.ι.map_one
theorem add (a b : ZMod p) : C.i (a+b) = C.i a * C.i b := C.ι.map_mul _ _
theorem neg (a : ZMod p) : C.i (-a) = (C.i a)⁻¹ := C.ι.map_inv _
theorem minus (a b : ZMod p) : C.i (a-b) = C.i a * (C.i b)⁻¹ := by
  rw [sub_eq_add_neg,C.add,C.neg]
theorem shift (x y : T) (a : ZMod p) : x * (C.i a * y) = C.i a * (x*y) := by
  rw [←mul_assoc,C.mul,mul_assoc]

abbrev Z := C.ι.range
instance normal : C.Z.Normal := by
  constructor
  rintro _ ⟨a,rfl⟩ g
  rw [C.comm,mul_inv_cancel_right]
  exact ⟨a,rfl⟩

abbrev quotient := QuotientGroup.mk' C.Z
theorem kill (a : ZMod p) : C.quotient (C.i a) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨.ofAdd a,rfl⟩

theorem fibre {x y : T} (h : C.quotient x = C.quotient y) :
    ∃ a : ZMod p, x = C.i a * y := by
  have hm : x*y⁻¹ ∈ C.Z := (QuotientGroup.eq_one_iff _).mp (show C.quotient _ = 1 by
    rw [map_mul,map_inv,h,mul_inv_cancel])
  obtain ⟨a,ha⟩ := hm
  exact ⟨a.toAdd,(mul_inv_eq_iff_eq_mul.mp ha.symm)⟩

include C in
theorem smaller [Fact p.Prime] [Finite T] : Nat.card (T ⧸ C.Z) < Nat.card T := by
  have hc : Nat.card C.Z = p := by
    rw [Nat.card_congr (Equiv.ofBijective C.ι.rangeRestrict
      ⟨fun _ _ h ↦ C.inj (congrArg Subtype.val h),C.ι.rangeRestrict_surjective⟩).symm]
    change Nat.card (ZMod p) = p
    rw [Nat.card_eq_fintype_card,ZMod.card]
  rw [C.Z.card_eq_card_quotient_mul_card_subgroup,hc]
  exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
end Centre

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMObstruction
section

/-! # Reducing the obstruction to a single cup product -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ}

namespace Centre
variable (C : Centre p T) {z : G → G → ZMod p} {u : G → T}

def Defect (u : G → T) (z : G → G → ZMod p) : Prop :=
  ∀ g h, u g * u h = C.i (z g h) * u (g*h)

include C in
omit [TopologicalSpace G] in
theorem associativity (h : C.Defect u z) (g k l : G) :
    z g k + z (g*k) l = z k l + z g (k*l) := by
  have he := mul_assoc (u g) (u k) (u l)
  rw [h,h k l,mul_assoc,C.shift,h,h,←mul_assoc,←mul_assoc,
      ←C.add,←C.add,mul_assoc g k l] at he
  exact C.inj_i (mul_right_cancel he)

variable [IsTopologicalGroup G]
theorem defect (φ : G →* (T ⧸ C.Z)) (hφ : IsLocallyConstant φ) :
    ∃ (u : G → T) (z : G → G → ZMod p),
      IsLocallyConstant u ∧ (∀ g, C.quotient (u g) = φ g) ∧ Cocy z ∧ C.Defect u z := by
  choose s hs using QuotientGroup.mk'_surjective C.Z
  let u := s ∘ φ
  have hu : IsLocallyConstant u := hφ.comp s
  have he (g : G) : C.quotient (u g) = φ g := hs _
  let z := fun g h ↦ Function.invFun C.i (u g * u h * (u (g*h))⁻¹)
  have hl : IsLocallyConstant (fun t : G × G ↦ z t.1 t.2) :=
    (((hu.comp_continuous continuous_fst).mul (hu.comp_continuous continuous_snd)).mul
      (hu.comp_continuous (continuous_fst.mul continuous_snd)).inv).comp (Function.invFun C.i)
  have h : C.Defect u z := by
    intro g k
    obtain ⟨a,ha⟩ := C.fibre (show C.quotient (u g * u k) = C.quotient (u (g*k)) by
      rw [map_mul,he,he,he,map_mul])
    have hi : z g k = a := by
      unfold z
      rw [ha,mul_inv_cancel_right,Function.leftInverse_invFun C.inj_i _]
    rw [hi,ha]
  exact ⟨u,z,hu,he,⟨hl,C.associativity h⟩,h⟩

omit [IsTopologicalGroup G] in
theorem adjust {w : G → G → ZMod p} (h : C.Defect u z) (hu : IsLocallyConstant u)
    (hp : Primitive (fun g k ↦ z g k - w g k)) :
    ∃ v : G → T, IsLocallyConstant v ∧ (∀ g, C.quotient (v g) = C.quotient (u g)) ∧
      C.Defect v w := by
  obtain ⟨b,hb,he⟩ := hp
  refine ⟨fun g ↦ C.i (-b g) * u g,(hb.neg.comp C.i).mul hu,?_,?_⟩
  · intro g
    rw [map_mul,C.kill,one_mul]
  intro g k
  change C.i (-b g) * u g * (C.i (-b k) * u k) = C.i (w g k) * (C.i (-b (g*k)) * u (g*k))
  rw [C.shift,mul_assoc,h,←mul_assoc,←mul_assoc,←mul_assoc,←C.add,←C.add,←C.add]
  have h₁ := he g k
  have hx : z g k = b g + b k - b (g*k) + w g k := sub_eq_iff_eq_add.mp h₁
  rw [hx]
  congr 2
  abel

theorem reduced {a b : Ch p G} (h : SpansSecond a b) (φ : G →* (T ⧸ C.Z))
    (hφ : IsLocallyConstant φ) :
    ∃ (v : G → T) (c : ZMod p), IsLocallyConstant v ∧
      (∀ g, C.quotient (v g) = φ g) ∧ C.Defect v (fun g k ↦ c * a.val g * b.val k) := by
  obtain ⟨u,z,hu,hq,hz,hz'⟩ := C.defect φ hφ
  obtain ⟨c,hc⟩ := h z hz
  obtain ⟨v,hv,he,hv'⟩ := C.adjust (w:=fun g k ↦ c * a.val g * b.val k) hz' hu hc
  exact ⟨v,c,hv,fun g ↦ (he g).trans (hq g),hv'⟩
end Centre

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMCover
section

/-! # The finite central extension which cancels the cup defect -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ}

namespace Centre
variable (C : Centre p T) (c : ZMod p)

@[ext] structure Cover (C : Centre p T) (c : ZMod p) where
  val : T
  a : ZMod p
  b : ZMod p

namespace Cover
instance : One (C.Cover c) := ⟨⟨1,0,0⟩⟩
instance : Mul (C.Cover c) := ⟨fun x y ↦
  ⟨C.i (-(c*x.a*y.b)) * (x.val * y.val),x.a+y.a,x.b+y.b⟩⟩
instance : Inv (C.Cover c) := ⟨fun x ↦ ⟨C.i (-(c*x.a*x.b)) * x.val⁻¹,-x.a,-x.b⟩⟩

variable {C c}
theorem val_mul (x y : C.Cover c) :
    (x*y).val = C.i (-(c*x.a*y.b)) * (x.val*y.val) := rfl
theorem a_mul (x y : C.Cover c) : (x*y).a = x.a+y.a := rfl
theorem b_mul (x y : C.Cover c) : (x*y).b = x.b+y.b := rfl

theorem assoc (x y z : C.Cover c) : x*y*z = x*(y*z) := by
  apply Cover.ext
  · rw [val_mul,val_mul,val_mul,val_mul,a_mul,b_mul,C.shift,
      mul_assoc (C.i _),mul_assoc x.val,←mul_assoc (C.i _) (C.i _),←mul_assoc (C.i _) (C.i _),←C.add,←C.add]
    congr 2
    ring
  · rw [a_mul,a_mul,a_mul,a_mul,add_assoc]
  rw [b_mul,b_mul,b_mul,b_mul,add_assoc]

theorem left (x : C.Cover c) : 1*x = x := by
  apply Cover.ext
  · change C.i (-(c*0*x.b)) * (1*x.val) = _
    rw [mul_zero,zero_mul,neg_zero,C.zero,one_mul,one_mul]
  · exact zero_add _
  exact zero_add _

theorem right (x : C.Cover c) : x*1 = x := by
  apply Cover.ext
  · change C.i (-(c*x.a*0)) * (x.val*1) = _
    rw [mul_zero,neg_zero,C.zero,one_mul,mul_one]
  · exact add_zero _
  exact add_zero _

theorem cancel (x : C.Cover c) : x⁻¹*x = 1 := by
  apply Cover.ext
  · change C.i (-(c*(-x.a)*x.b)) * (C.i (-(c*x.a*x.b))*x.val⁻¹*x.val) = 1
    rw [inv_mul_cancel_right,←C.add, mul_neg,neg_mul,neg_neg,add_neg_cancel,C.zero]
  · exact neg_add_cancel _
  exact neg_add_cancel _

instance : Group (C.Cover c) where
  mul_assoc := assoc
  one_mul := left
  mul_one := right
  inv_mul_cancel := cancel

def equiv (C : Centre p T) (c : ZMod p) : C.Cover c ≃ T × ZMod p × ZMod p where
  toFun x := (x.val,x.a,x.b)
  invFun t := ⟨t.1,t.2.1,t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite T] [NeZero p] : Finite (C.Cover c) := Finite.of_equiv _ (equiv C c).symm

theorem primary (C : Centre p T) (c : ZMod p) [Fact p.Prime] [Finite T]
    (h : IsPGroup p T) : IsPGroup p (C.Cover c) := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp h
  apply IsPGroup.of_card (n:=n+1+1)
  rw [Nat.card_congr (equiv C c),Nat.card_prod,Nat.card_prod,hn,
    Nat.card_eq_fintype_card (α:=ZMod p),ZMod.card,pow_succ,pow_succ,mul_assoc]

def realize {u : G → T} {a b : Ch p G}
    (h : C.Defect u (fun g k ↦ c*a.val g*b.val k)) : G →* C.Cover c :=
  MonoidHom.mk' (fun g ↦ ⟨u g,a.val g,b.val g⟩) (by
    intro g k
    apply Cover.ext
    · change u (g*k) = C.i (-(c*a.val g*b.val k)) * (u g*u k)
      rw [h,←mul_assoc,←C.add,neg_add_cancel,C.zero,one_mul]
    · exact Ch.mul _ _ _
    exact Ch.mul _ _ _)

theorem realize_lc {u : G → T} {a b : Ch p G}
    (h : C.Defect u (fun g k ↦ c*a.val g*b.val k)) (hu : IsLocallyConstant u) :
    IsLocallyConstant (realize (a:=a) (b:=b) h) :=
  (hu.comp₂ ((Ch.lc a).comp₂ (Ch.lc b) Prod.mk) Prod.mk).comp (equiv C c).symm

end Cover
end Centre

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMWord
section


/-! # Reading the chosen cup coefficient on the Demuškin relation -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ}

open Ordinary Ordinary.Relation
variable [Fintype H]

namespace Centre.Cover
variable {C : Centre p T} {c : ZMod p}
def bot (x : T) : C.Cover c := ⟨x,0,0⟩
theorem bot_mul (x y : T) : (bot x : C.Cover c) * bot y = bot (x*y) := by
  apply Cover.ext
  · change C.i (-(c*0*0)) * (x*y) = _
    rw [mul_zero,neg_zero,C.zero,one_mul]
    rfl
  · exact zero_add _
  exact zero_add _

theorem bracket_formula (x y : C.Cover c) :
    bracket x y = bot (C.i (c*y.a*x.b - c*x.a*y.b) * bracket x.val y.val) := by
  apply mul_left_cancel (a:=y*x)
  rw [show y*x*bracket x y = x*y from by rw [bracket,←mul_inv_rev,←mul_assoc,←mul_assoc,
    mul_inv_cancel,one_mul]]
  apply Cover.ext
  · rw [val_mul,val_mul,val_mul]
    change _ = C.i (-(c*(y.a+x.a)*0)) *
      (C.i (-(c*y.a*x.b)) * (y.val*x.val) *
        (C.i (c*y.a*x.b - c*x.a*y.b) * bracket x.val y.val))
    rw [mul_zero,neg_zero,C.zero,one_mul,C.shift,
      mul_assoc (C.i _),←mul_assoc (C.i _) (C.i _),←C.add]
    rw [show y.val*x.val*bracket x.val y.val = x.val*y.val from by
      rw [bracket,←mul_inv_rev,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul]]
    congr 2
    ring
  · change x.a+y.a = y.a+x.a+0
    rw [add_zero,add_comm]
  change x.b+y.b = y.b+x.b+0
  rw [add_zero,add_comm]

theorem val_pow (x : C.Cover c) (hb : x.b = 0) (n : ℕ) : (x^n).val = x.val^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,val_mul,hb,mul_zero,neg_zero,C.zero,one_mul,ih]

omit [Fintype H] in
theorem tail (x : Letters H → C.Cover c)
    (ha : ∀ i : H, ∀ b, (x (some i,b)).a = 0) (s : List H) :
    handles x (s.map handle) = bot (handles (val ∘ x) (s.map handle)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.map_cons,handles,handles,bracket_formula,ih,bot_mul]
    simp only [handle,ha,mul_zero,zero_mul,sub_zero,C.zero,one_mul,Function.comp_apply]

theorem val_word (x : Letters H → C.Cover c)
    (h₀ : (x (none,false)).a = 1) (h₁ : (x (none,false)).b = 0)
    (h₂ : (x (none,true)).b = 1)
    (ha : ∀ i : H, ∀ b, (x (some i,b)).a = 0) (q : ℕ) :
    ((relation H q).word x).val = C.i (-c) * (relation H q).word (val ∘ x) := by
  unfold relation word
  simp only [handles,bracket_formula,tail x ha,bot_mul,h₀,h₁,h₂,
    mul_zero,mul_one,zero_sub,Function.comp_apply]
  rw [val_mul,val_pow _ h₁]
  simp only [bot,mul_zero,neg_zero,C.zero,one_mul]
  rw [←mul_assoc,C.shift]
  simp only [mul_assoc]
end Centre.Cover

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMLifts
section

/-! # Independence of the relator under a central change of lifts -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ}

open Ordinary Ordinary.Relation
namespace Centre
variable (C : Centre p T)
theorem twice (a b : ZMod p) (x y : T) :
    C.i a * x * (C.i b * y) = C.i (a+b) * (x*y) := by
  rw [mul_assoc,C.shift,C.add,mul_assoc]

theorem central_power (a : ZMod p) (x : T) (n : ℕ) :
    (C.i a * x)^n = C.i (n • a) * x^n := by
  induction n with
  | zero => simp [C.zero]
  | succ n ih => rw [pow_succ,pow_succ,ih,C.twice,succ_nsmul]

theorem bracket_lifts {x y u v : T} (hx : C.quotient u = C.quotient x)
    (hy : C.quotient v = C.quotient y) : bracket u v = bracket x y := by
  obtain ⟨a,rfl⟩ := C.fibre hx
  obtain ⟨b,rfl⟩ := C.fibre hy
  have hb (s t : T) : t*s*bracket s t = s*t := by
    rw [bracket,←mul_inv_rev,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul]
  apply mul_left_cancel (a:=C.i b * y * (C.i a * x))
  rw [hb,C.twice,C.twice,mul_assoc,hb,add_comm]

theorem word_lifts {r : Relation H} (hq : p ∣ r.q) {x y : H → T}
    (h : ∀ i, C.quotient (x i) = C.quotient (y i)) : r.word x = r.word y := by
  have he (L : List (H × H)) : handles x L = handles y L := by
    induction L with
    | nil => rfl
    | cons v L ih => rw [handles,handles,ih,C.bracket_lifts (h _) (h _)]
  obtain ⟨a,ha⟩ := C.fibre (h r.torsion)
  have hz : r.q • a = 0 := by
    obtain ⟨s,hs⟩ := hq
    rw [hs,nsmul_eq_mul,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_mul]
  rw [word,word,he,ha,C.central_power,hz,C.zero,one_mul]

theorem prescribe {x : H → G} (hx : FreeValues p x) (f : G →* T)
    (hf : IsLocallyConstant f) {y : H → T} (hy : ∀ i, C.quotient (f (x i)) = C.quotient (y i)) :
    ∃ g : G →* T, IsLocallyConstant g ∧ ∀ i, g (x i) = y i := by
  choose a ha using fun i ↦ C.fibre (hy i).symm
  obtain ⟨χ,hχ⟩ := hx a
  let g : G →* T := MonoidHom.mk' (fun u ↦ C.i (χ.val u)*f u)
    (by intro u v; simp only [map_mul,Ch.mul χ,C.twice])
  refine ⟨g,((Ch.lc χ).comp C.i).mul hf,fun i ↦ ?_⟩
  change C.i (χ.val (x i))*f (x i) = _
  rw [hχ,←ha]
end Centre

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMClassTwo
section


/-! # The elementary abelian section of mixed commutators -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

structure Slice (p : ℕ) (N V : Subgroup T) : Prop where
  small : V ≤ N
  mixed : ∀ t, ∀ n ∈ N, bracket t n ∈ V
  power : ∀ n ∈ N, n^p ∈ V

namespace Slice
variable (s : Slice p N V) {π : T →* Q}
include s

theorem le : ⁅N,N⁆ ≤ V := bracket_le (fun x _ ↦ s.mixed x)
theorem down : ⁅N,V⁆ ≤ ⁅N,N⁆ := bracket_le (fun _ hx _ hy ↦ bracket_mem hx (s.small hy))

theorem order (hπ : ⁅N,V⁆ ≤ π.ker) : ∀ c ∈ ⁅N,N⁆, (π c)^p = 1 := by
  have hc (x : T) (hx : x ∈ V) (n : T) (hn : n ∈ N) : Commute (π x) (π n) :=
    ((bracket_eq_one).mp (MonoidHom.mem_ker.mp (hπ (bracket_mem hn hx)))).symm
  let E : Subgroup T :=
    { carrier := {x | x ∈ V ∧ (π x)^p = 1}
      one_mem' := ⟨V.one_mem,by rw [map_one,one_pow]⟩
      mul_mem' := fun {x y} hx hy ↦ ⟨V.mul_mem hx.1 hy.1,by
        rw [map_mul,(hc _ hx.1 _ (s.small hy.1)).mul_pow,hx.2,hy.2,one_mul]⟩
      inv_mem' := fun {x} hx ↦ ⟨V.inv_mem hx.1,by rw [map_inv,inv_pow,hx.2,inv_one]⟩ }

  suffices h : ⁅N,N⁆ ≤ E from fun _ hc ↦ (h hc).2
  apply bracket_le
  intro x hx y hy
  have he (n : ℕ) : π (bracket x (y^n)) = π (bracket x y)^n := by
    induction n with
    | zero => simp [bracket]
    | succ n ih =>
      rw [pow_succ,bracket_right,map_mul,map_mul,map_mul,map_inv,
        shift_cancel (hc _ (s.mixed _ _ (N.pow_mem hy n)) _ hy), ih,←pow_succ']
  refine ⟨s.mixed _ _ hy,?_⟩
  rw [←he,bracket_eq_one]
  exact (hc _ (s.power _ hy) _ hx).symm

theorem separates [Fact p.Prime] [N.Normal] [V.Normal]
    {x : T} (hx : x ∈ ⁅N,N⁆) (h : ∀ f ∈ tests p ⁅N,N⁆ ⁅N,V⁆, f x = 0) : x ∈ ⁅N,V⁆ := by
  let π := QuotientGroup.mk' ⁅N,V⁆
  have e : π.ker = ⁅N,V⁆ := QuotientGroup.ker_mk' _
  refine relative_separates e ?_ (s.order e.ge) s.down hx h
  intro a ha b hb
  exact bracket_eq_one.mp (MonoidHom.mem_ker.mp (e.ge
    (bracket_mem (s.small (s.le ha)) (s.le hb))))
end Slice

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMAgreement
section

/-! # Relative tests are determined by the displayed brackets -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

def vanishing (C : Subgroup T) (f : T → ZMod p)
    (h : ∀ a ∈ C, ∀ b ∈ C, f (a*b) = f a + f b) : Subgroup T :=
  { carrier := {a | a ∈ C ∧ f a = 0}
    one_mem' := ⟨C.one_mem,by simpa using h 1 C.one_mem 1 C.one_mem⟩
    mul_mem' := fun {a b} ha hb ↦ ⟨C.mul_mem ha.1 hb.1,by rw [h _ ha.1 _ hb.1,ha.2,hb.2,zero_add]⟩
    inv_mem' := fun {a} ha ↦ ⟨C.inv_mem ha.1,by
      have h₁ : f 1 = 0 := by simpa using h 1 C.one_mem 1 C.one_mem
      simpa [ha.2,h₁] using (h _ (C.inv_mem ha.1) _ ha.1).symm⟩ }

theorem test_inv {C D : Subgroup T} {f : T → ZMod p} (hf : f ∈ tests p C D)
    {a : T} (ha : a ∈ C) : f a⁻¹ = -f a := by
  have h := hf.1 _ (C.inv_mem ha) _ ha
  rw [inv_mul_cancel,hf.2 _ D.one_mem] at h
  exact eq_neg_of_add_eq_zero_left h.symm

namespace Slice
variable (s : Slice p N V) {f : T → ZMod p} (hf : f ∈ tests p ⁅N,N⁆ ⁅N,V⁆)
include s hf

theorem additive {z : T} (hz : z ∈ N) :
    ∀ a ∈ N, ∀ b ∈ N, f (bracket (a*b) z) = f (bracket a z) + f (bracket b z) := by
  intro a ha b hb
  have hc := bracket_mem ha hz
  have hd : bracket (bracket a z) b ∈ ⁅N,V⁆ := by
    rw [bracket_rev]
    exact Subgroup.inv_mem _ (bracket_mem hb (s.le hc))
  rw [bracket_left,twist,hf.1 _ (Subgroup.mul_mem _ hc (s.down hd)) _ (bracket_mem hb hz),
    hf.1 _ hc _ (s.down hd),hf.2 _ hd,add_zero]

variable {x : Letters H → T}

theorem onLetters (ha : Adapted N x) {z : T} (hz : z ∈ N)
    (h : ∀ i, i ≠ (none,true) → f (bracket (x i) z) = 0) :
    ∀ a ∈ N, f (bracket a z) = 0 := by
  let B := vanishing N (fun t ↦ f (bracket t z)) (s.additive hf hz)
  suffices he : N ≤ B from fun _ hn ↦ (he hn).2
  refine ha.exhaust B (fun _ hb ↦ hb.1) ⟨ha.root,h _ (by simp)⟩
    (fun i b ↦ ⟨ha.tail i b,h _ (by simp)⟩) ?_
  intro n hn
  let y := x (none,true)
  have hv : bracket n y ∈ V := by rw [bracket_rev];exact V.inv_mem (s.mixed _ _ hn)
  have hy : bracket n y ∈ B := by
    refine ⟨s.small hv,?_⟩
    change f (bracket (bracket n y) z) = 0
    rw [bracket_rev]
    exact hf.2 _ (Subgroup.inv_mem _ (bracket_mem hz hv))
  rw [twist,B.mul_mem_cancel_right hy]

omit s hf in
theorem letter_mem (ha : Adapted N x) (i : Letters H) (hi : i ≠ (none,true)) :
    x i ∈ N := by
  rcases i with ⟨_|a,b⟩
  · cases b
    · exact ha.root
    · exact (hi rfl).elim
  exact ha.tail a b

theorem agree (ha : Adapted N x)
    (h : ∀ i, i ≠ (none,true) → ∀ j, j ≠ (none,true) → f (bracket (x i) (x j)) = 0) :
    ∀ c ∈ ⁅N,N⁆, f c = 0 := by
  let D := vanishing ⁅N,N⁆ f hf.1
  suffices he : ⁅N,N⁆ ≤ D from fun _ hn ↦ (he hn).2
  apply bracket_le
  intro a ha' b hb
  refine ⟨bracket_mem ha' hb,s.onLetters hf ha hb ?_ _ ha'⟩
  intro i hi
  have hi' := letter_mem ha i hi
  rw [bracket_rev,test_inv hf (bracket_mem hb hi'),
    s.onLetters hf ha hi' (fun j hj ↦ h j hj i hi) b hb,neg_zero]
end Slice

end BUFM.PositiveBG.ProPresentation
end

end


-- LocalGroupRedQPolynomial
section



/-! # Irreducibility of the cyclotomic tower when the minus sign is a pth power -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Polynomial IntermediateField
variable {K L : Type u} [Field K] [Field L] {p m k : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem sign_power {ω : K} (h : ω^p = -1) (n : ℕ) (a : K) :
    (-1)^n * (-a) = (ω^n * ω)^p * a := by
  rw [mul_pow,←pow_mul,mul_comm n,pow_mul,h,mul_assoc,neg_one_mul]

theorem cyclotomic_poly {ω a : K} (h : ω^p = -1) (ha : ∀ b : K, b^p ≠ a) (k : ℕ) :
    Irreducible (X^(p^k) - C a) := by
  induction k with
  | zero => simpa using irreducible_X_sub_C a
  | succ k ih =>
    rw [pow_succ']
    have hp := (Fact.out : p.Prime)
    have hh : 0 < p^k := pow_pos hp.pos _
    suffices ht : Irreducible ((X^(p^k) - C a).comp (X^p)) by simpa [pow_mul] using ht
    apply Polynomial.irreducible_comp (monic_X_pow_sub_C a hh.ne') (monic_X_pow p) ih
    intro E _ _ x hx
    rw [Polynomial.map_pow,map_X]
    have hi : IsIntegral K x := by
      by_contra hn
      simpa only [degree_zero,degree_X_pow_sub_C hh,WithBot.natCast_ne_bot]
        using congrArg degree (hx.symm.trans (dif_neg hn))
    apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    have he : (Algebra.norm K b)^p = (-1)^(p^k) * (-a) := by
      rw [←map_pow,hb,←adjoin.powerBasis_gen hi,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
      simp [minpoly_gen,hx,hh.ne]
    rw [sign_power h] at he
    have ho : ω ≠ 0 := by
      intro e
      rw [e,zero_pow hp.ne_zero] at h
      exact neg_ne_zero.mpr one_ne_zero h.symm
    apply ha (Algebra.norm K b / (ω^(p^k) * ω))
    rw [div_pow,he,mul_div_cancel_left₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ho) ho))]

end BUFM.PositiveBG.ProPresentation
end

end


-- PointBlock
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

open Polynomial
variable [IsDedekindDomain A] {P Q : A →ₐ[k] k} {S : Finset (A →ₐ[k] k)}

def Simple (P : A →ₐ[k] k) : Prop :=
  D.t - algebraMap k A (P D.t) ∉ functional P * functional P

def scalarPoly (S : Finset (A →ₐ[k] k)) : k[X] := ∏ Q ∈ S, (X-C (Q D.t))

theorem scalar_ne (S : Finset (A →ₐ[k] k)) : D.scalarPoly S ≠ 0 :=
  (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero

theorem scalar_degree (S : Finset (A →ₐ[k] k)) : (D.scalarPoly S).natDegree = S.card := by
  rw [scalarPoly,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

theorem scalar_eq (S : Finset (A →ₐ[k] k)) :
    D.atT (D.scalarPoly S) = ∏ Q ∈ S, (D.t - algebraMap k A (Q D.t)) := by
  simp [scalarPoly,atT]

theorem scalar_mem (S : Finset (A →ₐ[k] k)) : D.atT (D.scalarPoly S) ∈ points S := by
  rw [mem_points,scalar_eq]
  intro P hp
  rw [map_prod]
  exact prod_eq_zero hp (by simp)

def block (S : Finset (A →ₐ[k] k)) (c : S.card = b) : D.Mark b where
  I := points S
  p := D.scalarPoly S
  ne := D.points_ne S
  card := (D.points_degree S).trans c
  nz := D.scalar_ne S
  deg := (D.scalar_degree S).trans c
  inside := D.scalar_mem S

variable {D}

theorem eval_scalar (P : A →ₐ[k] k) (S : Finset (A →ₐ[k] k)) :
    P (D.atT (D.scalarPoly S)) = ∏ Q ∈ S, (P D.t - Q D.t) := by
  rw [D.scalar_eq,map_prod]
  simp

theorem scalar_simple (hs : D.Simple P) (hp : P ∈ S)
    (h : ∀ Q ∈ S, P D.t = Q D.t → P = Q) :
    D.atT (D.scalarPoly S) ∉ functional P * functional P := by
  let g := D.atT (D.scalarPoly (S.erase P))
  let a := D.t - algebraMap k A (P D.t)
  have e : D.atT (D.scalarPoly S) = g*a := by
    unfold g a
    rw [D.scalar_eq,D.scalar_eq,prod_erase_mul _ _ hp]
  have n : P g ≠ 0 := by
    rw [show g = _ from rfl,eval_scalar]
    refine prod_ne_zero_iff.mpr fun Q hQ ↦ sub_ne_zero.mpr ?_
    exact fun z ↦ (mem_erase.mp hQ).1 (h Q (mem_erase.mp hQ).2 z).symm
  have h₁ : g - algebraMap k A (P g) ∈ functional P :=
    RingHom.mem_ker.mpr (by simp)
  have h₂ : a ∈ functional P := RingHom.mem_ker.mpr (by simp [a])
  rw [e]
  intro he
  have t := Ideal.mul_mem_mul h₁ h₂
  rw [sub_mul] at t
  have u : algebraMap k A (P g) * a ∈ functional P * functional P := by
    simpa using sub_mem he t
  apply hs
  have v := (functional P * functional P).mul_mem_left (algebraMap k A (P g)⁻¹) u
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ n,map_one,one_mul] at v

theorem block_clear (c : S.card = b) (hs : D.Simple P)
    (h : ∀ Q ∈ S, P D.t = Q D.t → P = Q) :
    ¬(D.block S c).dual ≤ functional P := by
  intro u
  have hp : P ∈ S := by
    by_contra ne
    have e := RingHom.mem_ker.mp (u (D.block S c).dual_elem)
    change P (D.atT (D.scalarPoly S)) = 0 at e
    rw [eval_scalar] at e
    exact (prod_ne_zero_iff.mpr fun Q hQ ↦ sub_ne_zero.mpr fun z ↦ ne (h Q hQ z ▸ hQ)) e
  have z := Ideal.mul_mono (show (D.block S c).I ≤ functional P from points_le.mpr hp) u
  rw [(D.block S c).pair] at z
  exact scalar_simple hs hp h ((Ideal.span_singleton_le_iff_mem _).mp z)

#print axioms block_clear

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointInsert
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

variable [IsDedekindDomain A] {S T : Finset (A →ₐ[k] k)} {x : A}
include D

theorem degree_mono (hI : I ≠ ⊥) (le : I ≤ J) :
    RR.degree k J ≤ RR.degree k I := by
  obtain ⟨B,rfl⟩ := Ideal.dvd_iff_le.mpr le
  rw [D.degree_mul (left_ne_zero_of_mul hI) (right_ne_zero_of_mul hI)]
  omega

theorem ideal_eq (hI : I ≠ ⊥) (le : I ≤ J) (h : RR.degree k I ≤ RR.degree k J) :
    I = J := by
  obtain ⟨B,rfl⟩ := Ideal.dvd_iff_le.mpr le
  have nb : B ≠ ⊥ := right_ne_zero_of_mul hI
  rw [D.degree_mul (left_ne_zero_of_mul hI) nb] at h
  haveI := D.quotient_finite nb
  have z : RR.degree k B = 0 := by omega
  haveI : Subsingleton (A ⧸ B) := Module.finrank_zero_iff.mp z
  have e : B = ⊤ := (Ideal.eq_top_iff_one _).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _))
  rw [e,Ideal.mul_top]

theorem zero_count (ne : x ≠ 0) (hx : x ∈ D.V n) (hz : ∀ P ∈ S, P x = 0) :
    S.card ≤ n*D.d := by
  rw [← D.points_degree S]
  exact (D.degree_mono (principal_ne ne)
    ((Ideal.span_singleton_le_iff_mem _).mpr (mem_points.mpr hz))).trans (D.principal_bound ne hx)

theorem saturated (ne : x ≠ 0) (hx : x ∈ D.V n) (card : S.card = n*D.d)
    (hz : ∀ P ∈ S, P x = 0) : principal x = points S := by
  refine D.ideal_eq (principal_ne ne) ((Ideal.span_singleton_le_iff_mem _).mpr
    (mem_points.mpr hz)) ?_
  rw [D.points_degree,card]
  exact D.principal_bound ne hx

omit D in
theorem fresh_zeros {g : A} {H : Ideal A}
    (hs : ∀ P ∈ S, g ∉ H * functional P) (hz : ∀ P ∈ T, P g = 0)
    (ht : ∀ P ∈ T, ¬ H ≤ functional P)
    (e : principal g = H*I) : Disjoint S T ∧ I ≤ points T := by
  have h (P) (hp : P ∈ T) : I ≤ functional P := by
    have a : H*I ≤ functional P := by
      rw [← e]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hz P hp))
    exact ((RingHom.ker_isPrime P).mul_le.mp a).resolve_left (ht P hp)
  refine ⟨disjoint_left.mpr fun P hP ht' ↦ hs P hP ?_,le_points.mpr h⟩
  rw [← Ideal.span_singleton_le_iff_mem]
  change principal g ≤ _
  rw [e]
  exact Ideal.mul_mono le_rfl (h P ht')

omit D in
def Splits (D : Series k A) (U : Set (A →ₐ[k] k)) (n : ℕ) : Prop :=
  ∃ f ∈ D.V n, f ≠ 0 ∧ ∃ S : Finset (A →ₐ[k] k),
    S.card = n*D.d ∧ (∀ P ∈ S, P ∈ U) ∧ principal f = points S

theorem insert_zeros {U : Set (A →ₐ[k] k)} {b r n m : ℕ}
    (N : D.Residual I n r) (C : D.Residual J m r) (B : D.Mark b)
    (h : n ≤ m) (batch : J = I*B.I*points S) (card : S.card + b = (m-n)*D.d)
    (old : ∀ P ∈ S, P ∈ U) {g : A} (hg : g ∈ C.C.space N.C B) (ne : g ≠ 0)
    (avoid : ∀ P ∈ S, g ∉ C.C.relation N.C B * functional P)
    (count : T.card = b) (good : ∀ P ∈ T, P ∈ U)
    (vanish : ∀ P ∈ T, P g = 0)
    (clear : ∀ P ∈ T, ¬ C.C.relation N.C B ≤ functional P) :
    D.Splits U (m-n) := by
  obtain ⟨G,hG⟩ := Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem (C.C.relation N.C B) (x:=g)).mpr hg.2)
  change principal g = _ at hG
  obtain ⟨dis,hle⟩ := fresh_zeros avoid vanish clear hG
  have pro : principal (C.f*g) =
      principal (N.f*(C.C.elem*B.elem)) * (points S*G) := by
    rw [principal_mul,C.factor]
    conv_lhs => lhs; lhs; rw [batch]
    rw [hG,principal_mul,N.factor,principal_mul,
      ← C.C.pair,← B.pair,Mark.relation]
    ac_rfl
  have full := N.exact_f.product (C.C.exact_elem.product B.exact_elem)
  obtain ⟨f,hf,ef⟩ := divide_element full.ne pro
  have nf : f ≠ 0 := right_ne_zero_of_mul (hf.symm ▸ mul_ne_zero C.exact_f.ne ne)
  have vf : f ∈ D.V (m-n) := by
    apply full.cancel
    rw [hf,show n+r+(r*D.d+b)+(m-n) = m+r+(r*D.d+b) by omega]
    exact D.prod C.exact_f.mem hg.1
  have c : (S ∪ T).card = (m-n)*D.d := by rw [card_union_of_disjoint dis,count,card]
  refine ⟨f,vf,nf,S ∪ T,c,fun P hp ↦ (mem_union.mp hp).elim (old P) (good P),?_⟩
  apply D.ideal_eq (principal_ne nf)
  · simp only [ef,points,prod_union dis]
    exact Ideal.mul_mono le_rfl hle
  · rw [D.points_degree,c]
    exact D.principal_bound nf vf

#print axioms insert_zeros

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointPole
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

variable {B L : Type u} [CommRing B] [IsDedekindDomain B] [Field L]

def orbitIdeal (j : B →+* L) (z : L) : Ideal B where
  carrier := {x | ∀ n : ℕ, z^n*j x ∈ j.range}
  zero_mem' := by intro n; rw [map_zero,mul_zero]; exact zero_mem _
  add_mem' := by
    intro x y h g n
    rw [map_add,mul_add]
    exact add_mem (h n) (g n)
  smul_mem' := by
    intro c x h n
    rw [smul_eq_mul,map_mul,mul_left_comm]
    exact mul_mem ⟨_,rfl⟩ (h n)

theorem orbit_range (j : B →+* L) (inj : Injective j) {z w : L} (nw : w ≠ 0)
    (h : ∀ n : ℕ, z^n*w ∈ j.range) : z ∈ j.range := by
  obtain ⟨x,hx⟩ := (show w ∈ j.range by simpa using h 0)
  obtain ⟨y,hy⟩ := (show z*w ∈ j.range by simpa using h 1)
  let I := orbitIdeal j z
  have ne : I ≠ ⊥ := by
    have a : x ∈ I := by intro n; rw [hx]; exact h n
    intro b
    rw [b,Ideal.mem_bot] at a
    exact nw (by rw [← hx,a,map_zero])
  have le : I * principal y ≤ I * principal x := by
    rw [mul_comm,Ideal.span_singleton_mul_le_iff]
    intro r hr
    have e : z * j r ∈ j.range := by simpa using (show z^1 * j r ∈ j.range from hr 1)
    obtain ⟨s,hs⟩ := e
    have a : s ∈ I := by
      intro n
      rw [hs,← mul_assoc,← pow_succ]
      exact hr _
    exact Ideal.mem_mul_span_singleton.mpr ⟨s,a,inj (by rw [map_mul,hs,hx,map_mul,hy]; ac_rfl)⟩
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp
    ((cancel_le ne).mp le (Ideal.mem_span_singleton.mpr dvd_rfl))
  refine ⟨b,mul_right_cancel₀ nw ?_⟩
  rw [← hy,hb,map_mul,hx,mul_comm]

theorem pole_of_chart {D : Series k A}
    (i : A →+* L) (hi : Injective i) (j : B →+* L) (hj : Injective j)
    {u : L} (hu : u ≠ 0)
    (chart : ∀ (x : A) (n : ℕ), x ∈ D.V n ↔ i x*u^n ∈ j.range) :
    D.PoleSaturated := by
  intro a x s b ne h
  have nw : i x*u^s ≠ 0 := mul_ne_zero ((map_ne_zero_iff i hi).mpr ne) (pow_ne_zero _ hu)
  rw [chart]
  refine orbit_range j hj nw ?_
  intro n
  have e := (chart _ _).mp (h n)
  rw [map_mul,map_pow,pow_add,pow_mul'] at e
  rw [mul_pow]
  rw [mul_mul_mul_comm, mul_comm ((u^b)^n) (u^s)]
  exact e

#print axioms pole_of_chart

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointPool
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Mark
variable (C : ι → D.Mark q)

abbrev pool (p : Ultrafilter ι) (n : ℕ) : Submodule k A :=
  limits p (fun i ↦ D.cut (C i).I n)

theorem pool_sub (p : Ultrafilter ι) (n : ℕ) : pool C p n ≤ D.V n :=
  limits_le (Eventually.of_forall fun _ ↦ inf_le_left)

instance pool_finite (p : Ultrafilter ι) (n : ℕ) : FiniteDimensional k (pool C p n) :=
  Submodule.finiteDimensional_of_le (pool_sub C p n)

theorem cut_card (c : D.Mark q) (reg : D.Regular s) (le : q+s ≤ n) :
    q + D.dim c.I n = D.size n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_assoc]
  have h := D.rank_exact (balanced_of_section (reg.mono (Nat.le_add_right s m))
    c.exact_elem.ne (J:=c.I) ⟨c.exact_elem.mem,c.inside⟩)
  rwa [c.card] at h

theorem pool_card (p : Ultrafilter ι) (reg : D.Regular s) (le : q+s ≤ n) :
    q + finrank k (pool C p n) = D.size n := by
  have v (i) : finrank k (D.cut (C i).I n) = D.size n - q := by
    have h := (C i).cut_card reg le
    unfold Series.dim at h
    omega
  have z : finrank k (pool C p n) = D.size n - q :=
    limits_rank (D.V n) (Eventually.of_forall fun _ ↦ inf_le_left) (Eventually.of_forall v)
  obtain ⟨i,hi⟩ := (Eventually.of_forall (f:=p.toFilter) v).exists
  rw [z,← hi]
  exact (C i).cut_card reg le

variable {C} {a : A}

theorem pool_contains (h : Arrives k p (fun i ↦ (C i).elem) a) (s : ℕ) :
    times a (D.V s) ≤ pool C p (q+s) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_times.mp hy
  refine ⟨fun i ↦ (C i).elem * x, Eventually.of_forall fun i ↦
    ⟨D.prod (C i).exact_elem.mem hx, (C i).I.mul_mem_right _ (C i).inside⟩,?_⟩
  exact h.linear (LinearMap.mulRight k x)

theorem pool_shift (p : Ultrafilter ι) (C : ι → D.Mark q) (n : ℕ) :
    pool C p n ⊔ times D.t (pool C p n) ≤ pool C p (n+1) := by
  refine sup_le (limits_mono (Eventually.of_forall fun i y hy ↦
    ⟨D.mono (Nat.le_succ _) hy.1,hy.2⟩)) ?_
  intro x hx
  obtain ⟨y,⟨v,hv,t⟩,rfl⟩ := mem_times.mp hx
  refine ⟨fun i ↦ D.t * v i, ?_, t.linear (LinearMap.mulLeft k D.t)⟩
  filter_upwards [hv] with i hi
  exact ⟨by rw [add_comm]; exact D.prod D.param hi.1, (C i).I.mul_mem_left _ hi.2⟩

theorem pool_hull (p : Ultrafilter ι) (C : ι → D.Mark q) (s n : ℕ) :
    D.hull (pool C p s) n ≤ pool C p (s+n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [D.hull_step,← add_assoc]
    exact (sup_le_sup ih (Submodule.map_mono ih)).trans (pool_shift p C (s+n))

theorem hull_eq (reg : D.Regular s) (h : Arrives k p (fun i ↦ (C i).elem) a) (ne : a ≠ 0)
    (n : ℕ) : D.hull (pool C p (q+s)) n = pool C p (q+s+n) := by
  apply Submodule.eq_of_le_of_finrank_le (pool_hull p C _ _)
  have z := D.hull_lower reg ne (pool_contains h s) n
  have b := pool_card C p reg le_rfl
  have t := pool_card C p reg (Nat.le_add_right (q+s) n)
  rw [reg.growth (Nat.le_add_left _ _)] at t
  omega

theorem pool_transfer {δ : Type w} {t : Ultrafilter δ} {f : δ → ι} (reg : D.Regular s)
    (hf : Tendsto f t p) (le : q+s ≤ n) :
    pool (C ∘ f) t n = pool C p n := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq (limits_reindex hf)
  exact Nat.add_left_cancel ((pool_card C p reg le).trans (pool_card _ t reg le).symm)

theorem pool_times {x : ι → A} (reg : D.Regular s) (le : q+s ≤ n)
    (h : Arrives k p x a) (ne : a ≠ 0) (hv : ∀ᶠ i in p, x i ∈ D.V r) :
    limits p (fun i ↦ times (x i) (D.cut (C i).I n)) = times a (pool C p n) := by
  have b : ∀ᶠ i in p, times (x i) (D.cut (C i).I n) ≤ D.V (r+n) := by
    filter_upwards [hv] with i hi y hy
    obtain ⟨z,hz,rfl⟩ := mem_times.mp hy
    exact D.prod hi hz.1
  haveI := limits_finite _ b
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro y hy
    obtain ⟨z,⟨u,hu,t⟩,rfl⟩ := mem_times.mp hy
    exact ⟨_,hu.mono fun i hi ↦ mem_times.mpr ⟨_,hi,rfl⟩,h.mul t hv⟩
  · rw [rank_times ne]
    symm
    apply limits_rank _ b
    filter_upwards [h.ev_ne ne] with i hi
    rw [rank_times hi]
    exact Nat.add_left_cancel (((C i).cut_card reg le).trans (pool_card _ p reg le).symm)

#print axioms hull_eq
#print axioms pool_times
end Mark

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointTransport
section



noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Mark
variable {C N : ι → D.Mark q} {B : ι → D.Mark b} {B₀ : D.Mark b} {a g : A}

/-- Passage to the limit of the two multiplier relations. -/
theorem limit_one (reg : D.Regular s)
    (hc : Arrives k p (fun i ↦ (C i).elem) a)
    (hn : Arrives k p (fun i ↦ (N i).elem) a) (ne : a ≠ 0)
    (hg : g ∈ limits p (fun i ↦ (C i).space (N i) (B i)))
    {x : A} (hx : x ∈ pool C p (q+s)) :
    g*x ∈ times a (D.hull (pool N p (q+s)) b) := by
  rw [hull_eq reg hn ne,← pool_times reg (Nat.le_add_right _ _) hc ne
    (Eventually.of_forall fun i ↦ (C i).exact_elem.mem)]
  obtain ⟨y,hy,ty⟩ := hg
  obtain ⟨v,hv,tv⟩ := hx
  exact ⟨_,(hy.and hv).mono (fun i h ↦ (C i).single_degree _ _ h.1 h.2),
    ty.mul tv (hy.mono fun i hi ↦ hi.1)⟩

theorem limit_both (reg : D.Regular s)
    (hc : Arrives k p (fun i ↦ (C i).elem) a)
    (hn : Arrives k p (fun i ↦ (N i).elem) a) (ne : a ≠ 0)
    (hb : Arrives k p (fun i ↦ (B i).elem) B₀.elem)
    (hg : g ∈ limits p (fun i ↦ (C i).space (N i) (B i)))
    {x u : A} (hx : x ∈ pool C p (q+s)) (hu : u ∈ pool B p m) :
    g*u*x ∈ times (a*B₀.elem) (D.hull (pool N p (q+s)) m) := by
  have t := hc.mul hb (Eventually.of_forall fun i ↦ (C i).exact_elem.mem)
  have e := mul_ne_zero ne B₀.exact_elem.ne
  rw [hull_eq reg hn ne,← pool_times reg (Nat.le_add_right _ _) t e
    (Eventually.of_forall fun i ↦ D.prod (C i).exact_elem.mem (B i).exact_elem.mem)]
  obtain ⟨y,hy,ty⟩ := hg
  obtain ⟨v,hv,tv⟩ := hx
  obtain ⟨w,hw,tw⟩ := hu
  refine ⟨_,?_,(ty.mul tw (hy.mono fun _ h ↦ h.1)).mul tv
    ((hy.and hw).mono fun _ h ↦ D.prod h.1.1 h.2.1)⟩
  filter_upwards [hy,hv,hw] with i h₁ h₂ h₃
  exact (C i).both_degree _ _ h₁ h₂ h₃

theorem limit_space_le (pole : D.PoleSaturated) (reg : D.Regular s)
    (hc : Arrives k p (fun i ↦ (C i).elem) a)
    (hn : Arrives k p (fun i ↦ (N i).elem) a) (ne : a ≠ 0)
    (eq : pool C p (q+s) = pool N p (q+s))
    (hb : Arrives k p (fun i ↦ (B i).elem) B₀.elem)
    (approx : ∀ u ∈ B₀.I, ∃ m, u ∈ pool B p m) :
    limits p (fun i ↦ (C i).space (N i) (B i)) ≤ times a (D.cut B₀.dual b) := by
  intro g hg
  have ha : a ∈ pool C p (q+s) :=
    pool_contains hc s (mem_times.mpr ⟨1,D.mono (Nat.zero_le _) D.one,mul_one _⟩)
  have he (x) (hx : x ∈ pool C p (q+s)) :
      g*x ∈ times a (D.hull (pool C p (q+s)) b) := by
    rw [eq]
    exact limit_one reg hc hn ne hg hx
  obtain ⟨z,hz,rfl⟩ := orbit_quotient pole (pool_sub _ _ _) ha ne ne he
  refine mem_times.mpr ⟨z,⟨hz,B₀.mem_dual.mpr ?_⟩,rfl⟩
  intro u hu
  obtain ⟨m,hm⟩ := approx u hu
  have e (x) (hx : x ∈ pool C p (q+s)) :
      a*z*u*x ∈ times (a*B₀.elem) (D.hull (pool C p (q+s)) m) := by
    rw [eq]
    exact limit_both reg hc hn ne hb hg hx hm
  have h := orbit_dvd ha ne e
  rw [mul_assoc,mul_dvd_mul_iff_left ne] at h
  exact h

theorem dimensions (reg : D.Regular s) (h : 2*s*D.d ≤ b) (C N : D.Mark q) (B B₀ : D.Mark b) :
    finrank k (C.space N B) = finrank k (D.cut B₀.dual b) := by
  have e := C.degree_relation N B
  have d := B₀.dual_deg
  have v := D.rank_exact (reg.large (C.ne_relation N B) (n:=q+b) (by omega))
  have w := D.rank_exact (reg.large B₀.dual_ne (n:=b) (by omega))
  have sb : s ≤ b := by
    have t := Nat.le_mul_of_pos_right (2*s) D.d_pos
    omega
  rw [add_mul] at e
  rw [add_comm q b,reg.growth sb] at v
  change D.dim (C.relation N B) (q+b) = D.dim B₀.dual b
  rw [add_comm q b]
  omega

theorem transport (pole : D.PoleSaturated) (reg : D.Regular s) (h : 2*s*D.d ≤ b)
    (hc : Arrives k p (fun i ↦ (C i).elem) a)
    (hn : Arrives k p (fun i ↦ (N i).elem) a) (ne : a ≠ 0)
    (eq : pool C p (q+s) = pool N p (q+s))
    (hb : Arrives k p (fun i ↦ (B i).elem) B₀.elem)
    (approx : ∀ u ∈ B₀.I, ∃ m, u ∈ pool B p m) :
    a*B₀.elem ∈ limits p (fun i ↦ (C i).space (N i) (B i)) := by
  have hle := limit_space_le pole reg hc hn ne eq hb approx
  have z := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [rank_times ne]
    exact limits_rank (D.V (q+b)) (Eventually.of_forall fun _ ↦ inf_le_left)
      (Eventually.of_forall fun i ↦ dimensions reg h (C i) (N i) (B i) B₀))
  rw [z]
  exact mem_times.mpr ⟨_,⟨B₀.exact_elem.mem,B₀.dual_elem⟩,rfl⟩

#print axioms transport
end Mark

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointPath
section



noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

structure Path (D : Series k A) where
  U : Set k
  isOpen : IsOpen U
  rich : U.Nonempty
  P : k → A →ₐ[k] k
  coord : ∀ x ∈ U, P x D.t = x
  slope : A → k × k → k
  reg : ∀ a x, x ∈ U → ContinuousAt (slope a) (x,x)
  sec : ∀ a x y, x ∈ U → y ∈ U →
    P x a - P y a = (x-y)*slope a (x,y)

namespace Path
variable (R : D.Path) {x : k}

abbrev image := R.P '' R.U

theorem inj : Set.InjOn R.P R.U :=
  fun x hx y hy e ↦ (R.coord x hx).symm.trans ((congrArg (fun f : A →ₐ[k] k ↦ f D.t) e).trans
    (R.coord y hy))

theorem cont (a : A) (hx : x ∈ R.U) : ContinuousAt (fun y ↦ R.P y a) x := by
  have h₁ : Tendsto (fun t ↦ R.slope a (t,x)) (𝓝 x) (𝓝 (R.slope a (x,x))) :=
    (R.reg _ x hx).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have h₂ : Tendsto (fun t ↦ (t-x)*R.slope a (t,x) + R.P x a) (𝓝 x) (𝓝 (R.P x a)) := by
    simpa using ((tendsto_id (x:=𝓝 x)).sub_const x |>.mul h₁).add_const (R.P x a)
  exact h₂.congr' ((R.isOpen.eventually_mem hx).mono fun t ht ↦
    (sub_eq_iff_eq_add.mp (R.sec _ t x ht hx)).symm)

def diff (x : k) (a : A) := R.slope a (x,x)

theorem diff_lim (a : A) (hx : x ∈ R.U) :
    Tendsto (fun t ↦ (R.P t a - R.P x a) / (t-x)) (𝓝[≠] x) (𝓝 (R.diff x a)) := by
  have h₁ : Tendsto (fun t ↦ R.slope a (t,x)) (𝓝[≠] x) (𝓝 (R.slope a (x,x))) :=
    (R.reg _ x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))
  apply h₁.congr'
  filter_upwards [eventually_mem_nhdsWithin,(R.isOpen.eventually_mem hx).filter_mono
    (nhdsWithin_le_nhds (s:={x}ᶜ))] with t ht he
  rw [R.sec _ _ _ he hx,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht)]

theorem diff_add (hx : x ∈ R.U) (a b : A) :
    R.diff x (a+b) = R.diff x a + R.diff x b := by
  apply tendsto_nhds_unique (R.diff_lim _ hx)
  refine ((R.diff_lim a hx).add (R.diff_lim b hx)).congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [map_add]
  ring

theorem diff_prod (hx : x ∈ R.U) (a b : A) :
    R.diff x (a*b) = R.P x a * R.diff x b + R.diff x a * R.P x b := by
  apply tendsto_nhds_unique (R.diff_lim _ hx)
  refine (((tendsto_nhdsWithin_of_tendsto_nhds (R.cont a hx).tendsto).mul
    (R.diff_lim b hx)).add ((R.diff_lim a hx).mul_const _)).congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [map_mul]
  ring

theorem diff_param (hx : x ∈ R.U) :
    R.diff x (D.t - algebraMap k A (R.P x D.t)) = 1 := by
  apply tendsto_nhds_unique (R.diff_lim _ hx)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin,(R.isOpen.eventually_mem hx).filter_mono
    (nhdsWithin_le_nhds (s:={x}ᶜ))] with t ht he
  simp [R.coord _ hx,R.coord _ he,div_self (sub_ne_zero.mpr (show t ≠ x from ht))]

def double (hx : x ∈ R.U) : Ideal A where
  carrier := {a | R.P x a = 0 ∧ R.diff x a = 0}
  zero_mem' := by
    refine ⟨map_zero _, tendsto_nhds_unique (R.diff_lim _ hx) ?_⟩
    simpa using (tendsto_const_nhds (f:=𝓝[≠] x) (x:=(0:k)))
  add_mem' := by
    intro a b ha hb
    exact ⟨by rw [map_add,ha.1,hb.1,zero_add],by rw [R.diff_add hx,ha.2,hb.2,zero_add]⟩
  smul_mem' := by
    intro a b hb
    exact ⟨by rw [smul_eq_mul,map_mul,hb.1,mul_zero],by
      rw [smul_eq_mul,R.diff_prod hx,hb.1,hb.2,mul_zero,mul_zero,zero_add]⟩

theorem square_le (hx : x ∈ R.U) :
    functional (R.P x) * functional (R.P x) ≤ R.double hx := by
  refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
  change R.P x a = 0 at ha
  change R.P x b = 0 at hb
  exact ⟨by rw [map_mul,ha,zero_mul],by rw [R.diff_prod hx,ha,hb,zero_mul,mul_zero,zero_add]⟩

theorem simple (hx : x ∈ R.U) : D.Simple (R.P x) :=
  fun h ↦ one_ne_zero ((R.diff_param hx).symm.trans (R.square_le hx h).2)

theorem diff_ne (hx : x ∈ R.U) {a : A} (h : R.P x a = 0)
    (n : a ∉ functional (R.P x) * functional (R.P x)) : R.diff x a ≠ 0 := by
  intro e
  have ne := D.functional_ne (R.P x)
  have t := prime_step (Ideal.prime_of_isPrime ne (RingHom.ker_isPrime _)) ne
    (RingHom.mem_ker.mpr h) n
  have l : functional (R.P x) ≤ R.double hx :=
    t ▸ sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ⟨h,e⟩) (R.square_le hx)
  have g : D.t - algebraMap k A (R.P x D.t) ∈ functional (R.P x) :=
    RingHom.mem_ker.mpr (by simp)
  exact one_ne_zero ((R.diff_param hx).symm.trans (l g).2)

#print axioms diff_ne
end Path

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- RedQDepth
section


/-! # The exact order of the chosen cyclotomic motion -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {p m k : ℕ} [Fact p.Prime]

structure Depth (p m : ℕ) : Prop where
  positive : 0 < m
  extra : p^m ≠ 2

namespace Depth
variable (d : Depth p m)
include d

omit [Fact p.Prime] in
theorem dv : p ∣ p^m := dvd_pow dvd_rfl d.positive.ne'

omit [Fact p.Prime] in
theorem two (h : p = 2) : 2 ≤ m := by
  have hm := d.positive
  by_contra! hn
  have ha : m = 1 := by omega
  exact d.extra (by rw [ha,pow_one,h])

theorem delta (n : ℕ) :
    emultiplicity (p:ℤ) ((1 - (p:ℤ)^m)^n - 1) = m + emultiplicity p n := by
  let x := 1 - (p:ℤ)^m
  have hp := (Fact.out : p.Prime)
  have hd : (p:ℤ) ∣ (p:ℤ)^m := dvd_pow dvd_rfl d.positive.ne'
  have hn : ¬(p:ℤ) ∣ x := by
    intro he
    have h₁ : (p:ℤ) ∣ 1 := by simpa [x] using dvd_add he hd
    exact (Nat.prime_iff_prime_int.mp hp).not_unit (isUnit_of_dvd_one h₁)
  have he : emultiplicity (p:ℤ) (x^n - 1^n) =
      emultiplicity (p:ℤ) (x - 1) + emultiplicity p n := by
    by_cases h : p = 2
    · have hm := d.two h
      subst p
      have h₄ : (4:ℤ) ∣ x - 1 := by
        rw [show x - 1 = -(2:ℤ)^m by simp [x],dvd_neg]
        exact pow_dvd_pow (2:ℤ) hm
      have e := Int.two_pow_sub_pow' n h₄ (show ¬(2:ℤ) ∣ x by exact_mod_cast hn)
      have hf : emultiplicity (2:ℤ) (n:ℤ) = emultiplicity 2 n := by
        simpa using Int.natCast_emultiplicity 2 n
      rw [hf] at e
      simpa using e
    exact Int.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two h)
      (by simpa [x] using hd : (p:ℤ) ∣ x - 1) hn n
  rw [one_pow,show x - 1 = -(p:ℤ)^m by simp [x],emultiplicity_neg,
      emultiplicity_pow_self_of_prime (Nat.prime_iff_prime_int.mp hp)] at he
  exact he

theorem divisor (n : ℕ) :
    ((p^(m+k):ℕ):ℤ) ∣ (1 - ((p^m:ℕ):ℤ))^n - 1 ↔ p^k ∣ n := by
  rw [Nat.cast_pow,Nat.cast_pow,pow_dvd_iff_le_emultiplicity,d.delta,
    pow_dvd_iff_le_emultiplicity,Nat.cast_add]
  exact WithTop.add_le_add_iff_left (ENat.coe_ne_top m)
end Depth

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQOrder
section



/-! # Exact order of every p-power lift of a primitive root -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Polynomial IntermediateField
variable {K L : Type u} [Field K] [Field L] {p m k : ℕ} [Fact p.Prime]

theorem primitive_lift {M : Type u} [CommMonoid M] {t : M} (hm : 0 < m)
    (h : IsPrimitiveRoot (t^(p^k)) (p^m)) : IsPrimitiveRoot t (p^(m+k)) := by
  have hp := (Fact.out : p.Prime)
  have hv : t^(p^(m+k)) = 1 := by rw [add_comm,pow_add,pow_mul,h.pow_eq_one]
  obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hv)
  have hj' : j = m+k := by
    by_contra he
    have hd : orderOf t ∣ p^(k+(m-1)) := by rw [e]; exact pow_dvd_pow p (by omega)
    have h₀ := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [pow_add,pow_mul] at h₀
    exact h.pow_ne_one_of_pos_of_lt (pow_pos hp.pos _) (Nat.pow_lt_pow_right hp.one_lt (by omega)) h₀
  rw [←hj',←e]
  exact IsPrimitiveRoot.orderOf _

theorem no_lift {a : K} (hm : 0 < m) (h : IsPrimitiveRoot a (p^m))
    (hmax : ∀ n, (∃ z : K, IsPrimitiveRoot z (p^n)) → n ≤ m) :
    ∀ b : K, b^p ≠ a := by
  intro b hb
  have h' : IsPrimitiveRoot (b^(p^1)) (p^m) := by rw [pow_one,hb];exact h
  exact Nat.not_succ_le_self _ (hmax _ ⟨b,primitive_lift hm h'⟩)

end BUFM.PositiveBG.ProPresentation
end

end
