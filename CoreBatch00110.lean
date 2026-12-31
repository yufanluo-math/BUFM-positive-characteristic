import CoreBatch00103
import CoreBatch00106
import BUFM.DualityLaw
import Mathlib.LinearAlgebra.Matrix.Transvection


-- Positive.TranslationLists
section



/-! # Products of positive lists on the adelic quotient -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

variable {G : Type u} [Group G] [MulAction G A] {N K L : Subgroup G}
    {s t r : G} {V : Translates A} {U₀ : J → Translates A} {u₀ : J → G}

/-- Right representatives chosen before passing to a level. The set of
global double cosets need not be a free orbit. -/
def Lists (N : Subgroup G) (s : G) (T : Translates A) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (C : OrdinaryReps N s I), T = translation A C

theorem Lists.matching (h : Lists N s T) (e : PositiveStep N K L s)
    (a : P.Orbit Q K) (b : Q.Fixed L) : Matched T P Q := by
  obtain ⟨_,_,C,rfl⟩ := h
  exact translation_match C e a b

theorem Lists.effective (h : Lists N s T) (b : PositiveAt N K s) (a : RightLevel P K) :
    Matched T P P := h.matching b.2 a.2 a.1

theorem lists_of_compact [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Type u) [MulAction G A] (h : PositiveStep N K K s)
    (hk : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    ∃ V : Translates A, Lists N s V := by
  letI := (h.finite_cosets hk ho).fintype
  exact ⟨_,_,inferInstance,h.cosetReps,rfl⟩

theorem Lists.multiply (h : Lists N s T) (d : Lists N t D) (l : Lists N r V)
    (hs : Contracts N s) (ht : Contracts N t) (hn : P.Fixed N) (e : s*t = r) :
    ProductAt P T D V := by
  subst r
  obtain ⟨_,_,B,rfl⟩ := h
  obtain ⟨_,_,C,rfl⟩ := d
  obtain ⟨_,_,L,rfl⟩ := l
  obtain ⟨σ,v,hv⟩ := (B.product C hs ht).reindex L
  intro a
  refine ⟨σ,fun i j ↦ ?_⟩
  have he := hv (i,j)
  change (B.head C hs (i,j)).val * (s * t) = _ at he
  rw [B.head_read] at he
  change P.π ((C.line j)⁻¹ • (B.line i)⁻¹ • a) = P.π ((L.line (σ (i,j)))⁻¹ • a)
  rw [← MulAction.mul_smul,← mul_inv_rev,he,mul_inv_rev,MulAction.mul_smul,hn _ (v _)]

end Adeles


end BUFM.Control

end
end


-- Positive.FamiliesOfLists
section


/-! # A simultaneous choice of operators over an arbitrary compact open level -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

variable {G : Type u} [Group G] [MulAction G A] {N K L : Subgroup G}
    {s t r : G} {V : Translates A} {U₀ : J → Translates A} {u₀ : J → G}

theorem ProductAt.commute (h : ProductAt P T D V) (k : ProductAt P D T V) :
    CommuteAt P T D := by
  intro a
  obtain ⟨σ,hσ⟩ := h a
  obtain ⟨τ,hτ⟩ := k a
  refine ⟨(σ.trans τ.symm).trans (Equiv.prodComm _ _),fun i j ↦ ?_⟩
  let b := τ.symm (σ (i,j))
  refine (hσ i j).trans (Eq.trans ?_ (hτ b.1 b.2).symm)
  rw [Prod.mk.eta,show τ b = _ from τ.apply_symm_apply _]

theorem Lists.commutes (h : Lists N s T) (d : Lists N t D) (hs : Contracts N s)
    (ht : Contracts N t) (hn : P.Fixed N) (e : Commute s t) :
    CommuteAt P T D := by
  have hv : ∃ V : Translates A, Lists N (s*t) V := by
    obtain ⟨_,_,B,_⟩ := h
    obtain ⟨_,_,C,_⟩ := d
    exact ⟨_,_,inferInstance,B.product C hs ht,rfl⟩
  obtain ⟨_,hv⟩ := hv
  exact (h.multiply d hv hs ht hn rfl).commute (d.multiply h hv ht hs hn e.eq.symm)

theorem Fundamental.lists [TopologicalSpace G] [IsTopologicalGroup G]
    (B : Fundamental N K s u₀) (a : RightLevel P K)
    (hk : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
    (d : Lists N s D) (h : ∀ i, Lists N (u₀ i) (U₀ i)) : PositiveFamily P D U₀ := by
  have hn := a.restrict B.first.2.left
  refine ⟨fun i ↦ (h i).effective (B.each i) a,
    fun i j ↦ (h i).commutes (h j) (B.each i).1 (B.each j).1 hn (B.same i j),
    fun i ↦ (h i).commutes d (B.each i).1 B.first.1 hn (B.strict i),?_⟩
  intro i
  obtain ⟨V,hv⟩ := lists_of_compact A (B.difference i).2 hk ho
  exact ⟨V,hv.effective (B.difference i) a,(h i).multiply hv d (B.each i).1
    (B.difference i).1 hn (mul_inv_cancel_left ..)⟩

end Adeles


end BUFM.Control

end
end


-- Positive.FiniteFactor
section


/-! # Divisors of a finite contracting correspondence are finite -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

variable {G : Type u} [Group G] [MulAction G A] {N K L : Subgroup G}
    {s t r : G} {V : Translates A} {U₀ : J → Translates A} {u₀ : J → G}

open PositiveStep

theorem Lists.divisor (d : Lists N s D) (e : r*t = s) (ht : Contracts N t) :
    ∃ V : Translates A, Lists N r V := by
  subst s
  obtain ⟨I,_,B,_⟩ := d
  have hf : (PositiveStep.cosets N N r).Finite := by
    refine (Set.finite_range (fun i ↦ QuotientGroup.mk (s := N) ((B.c i).val * r))).subset ?_
    rintro _ ⟨n,rfl⟩
    obtain ⟨i,v,hv⟩ := B.cover n
    have hx : n.val * r = (B.c i).val * r * (ht.image v).val := by
      apply mul_right_cancel (b := t)
      rw [mul_assoc _ (ht.image v).val,ht.image_mul,mul_assoc,hv,mul_assoc,
        mul_assoc,mul_assoc]
    refine ⟨i,QuotientGroup.eq.mpr ?_⟩
    rw [hx,inv_mul_cancel_left]
    exact (ht.image v).prop
  letI := hf.fintype
  exact ⟨_,_,inferInstance,(steady_step N r).cosetReps,rfl⟩

theorem Fundamental.positiveFamily (B : Fundamental N K s u₀) (a : RightLevel P K)
    (d : Lists N s D) (h : ∀ i, Lists N (u₀ i) (U₀ i)) : PositiveFamily P D U₀ := by
  have hn := a.restrict B.first.2.left
  refine ⟨fun i ↦ (h i).effective (B.each i) a,
    fun i j ↦ (h i).commutes (h j) (B.each i).1 (B.each j).1 hn (B.same i j),
    fun i ↦ (h i).commutes d (B.each i).1 B.first.1 hn (B.strict i),?_⟩
  intro i
  have he : (u₀ i)⁻¹ * s * u₀ i = s := by rw [mul_assoc,← (B.strict i).eq,inv_mul_cancel_left]
  obtain ⟨V,hv⟩ := d.divisor he (B.each i).1
  exact ⟨V,hv.effective (B.difference i) a,(h i).multiply hv d (B.each i).1
    (B.difference i).1 hn (mul_inv_cancel_left ..)⟩

end Adeles


end BUFM.Control

end
end


-- BUFM.KantorCases
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d : ℕ}
set_option maxHeartbeats 850000
open Polynomial

def special (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] : Subgroup (GL ι k) where
  carrier := {g | g.val.det = 1}
  one_mem' := Matrix.det_one
  mul_mem' := by
    intro a b ha hb
    change a.val.det = 1 at ha
    change b.val.det = 1 at hb
    change (a*b).val.det = 1
    rw [Units.val_mul,Matrix.det_mul,ha,hb,mul_one]
  inv_mem' := fun h ↦ det_inv_one h

theorem special_iff {g : GL ι k} : g ∈ special ι k ↔ g.val.det = 1 := Iff.rfl

variable [CharP k 2]

def Descent (H : Subgroup (GL ι k)) (d : ℕ) : Prop :=
  ∃ i : ℕ, 0 < i ∧ i < 2*d ∧ ∃ P : GL ι k, ∀ g ∈ H, ∃ z : kˣ,
    P.val * (iterateFrobenius k 2 i).mapMatrix g.val = z.val • (g.val * P.val)

def Unitary (H : Subgroup (GL ι k)) (d : ℕ) : Prop :=
  ∃ P : GL ι k, ∀ g ∈ H, g.valᵀ * P.val * (iterateFrobenius k 2 d).mapMatrix g.val = P.val

/-- The odd dimensional characteristic-two specialization of Kantor's
    classification, Eberhard Theorem 1.4. Subfield, Hermitian and
    monomial outcomes are weakened to their necessary conditions. -/
def Kantor (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] [CharP k 2] : Prop :=
  ∀ d : ℕ, 2 ≤ d → Nat.card k = 2^(2*d) → 5 ≤ Fintype.card ι → Odd (Fintype.card ι) →
    ∀ H : Subgroup (GL ι k), H ≤ special ι k → Simple H →
      H = Subgroup.closure {g | g ∈ H ∧ Transvection g} →
      H = special ι k ∨ Descent H d ∨ Unitary H d ∨
        ∃ π : H →* Equiv.Perm ι, Function.Surjective π

end BUFM.Dwork

end
end


-- Positive.ScalarClass
section



/-! # Scalar matrices and the inverse transpose -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

def dilate (ι : Type u) [Fintype ι] [DecidableEq ι] : kˣ →* GL ι k where
  toFun a := Polar.twist a 1
  map_one' := Polar.twist_one
  map_mul' a b := by simpa only [one_mul] using Polar.twist_mul a b (1 : GL ι k) 1

theorem dilation (a : kˣ) : (dilate ι a).val = a.val • (1 : Matrix ι ι k) := by
  change a.val • (1 : Matrix ι ι k)ᵀ = _
  rw [transpose_one]

theorem central (a : kˣ) (M : GL ι k) : dilate ι a * M = M * dilate ι a := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,dilation,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

theorem faithful [Nonempty ι] : Function.Injective (dilate ι (k := k)) := by
  intro a b h
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply Units.ext
  simpa only [dilation,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] using
    congrArg (fun x : GL ι k ↦ x.val i i) h

instance normal : (dilate ι (k := k)).range.Normal where
  conj_mem := by
    rintro _ ⟨a,rfl⟩ g
    exact ⟨a,by rw [← central,mul_inv_cancel_right]⟩

def reverse : GL ι k →* GL ι k where
  toFun := Polar.twist 1
  map_one' := Polar.twist_one
  map_mul' a b := by simpa only [one_mul] using Polar.twist_mul 1 1 a b

theorem reverse_twice (A : GL ι k) : reverse (reverse A) = A := Polar.twist_twice 1 A

theorem reverse_val (A : GL ι k) : (reverse A).val = A.invᵀ := by
  change (1:k) • _ = _
  rw [one_smul]

theorem reverse_scalar (a : kˣ) :
    reverse (dilate ι a) = dilate ι a⁻¹ := by
  apply Units.ext
  rw [reverse_val]
  change ((dilate ι a)⁻¹).valᵀ = _
  rw [← map_inv,dilation,transpose_smul,transpose_one]

theorem twist_factor (a : kˣ) (A : GL ι k) :
    Polar.twist a A = dilate ι a * reverse A := by
  simpa only [mul_one,one_mul] using Polar.twist_mul a 1 (1 : GL ι k) A

end BUFM.Dwork.Matching

end
end


-- Positive.MatchQuotient
section


/-! # The projective matching set and its determinant classes -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

abbrev Scalars (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] :=
  (dilate ι (k := k)).range
abbrev Project (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] :=
  GL ι k ⧸ Scalars ι k
abbrev bar : GL ι k →* Project ι k := QuotientGroup.mk' _
abbrev PowerClass (n : ℕ) (k : Type u) [Field k] :=
  kˣ ⧸ (powMonoidHom (α := kˣ) n).range
abbrev cl (n : ℕ) : kˣ →* PowerClass n k := QuotientGroup.mk' _

theorem scalar_bar (a : kˣ) : bar (dilate ι a) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩

theorem class_one (n : ℕ) (x : kˣ) : cl n x = 1 ↔ ∃ y : kˣ, y ^ n = x :=
  QuotientGroup.eq_one_iff _

theorem det_dilate (a : kˣ) :
    GeneralLinearGroup.det (dilate ι a) = a ^ Fintype.card ι := by
  apply Units.ext
  rw [val_det_apply,dilation,det_smul,det_one,mul_one,Units.val_pow_eq_pow_val]

theorem det_reverse (A : GL ι k) :
    GeneralLinearGroup.det (reverse A) = (GeneralLinearGroup.det A)⁻¹ := by
  rw [← map_inv]
  apply Units.ext
  rw [val_det_apply,val_det_apply,reverse_val,det_transpose]
  rfl

def flip : Project ι k →* Project ι k :=
  QuotientGroup.lift _ (bar.comp reverse) (by
    rintro _ ⟨a,rfl⟩
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,reverse_scalar,scalar_bar])

def component : Project ι k →* PowerClass (Fintype.card ι) k :=
  QuotientGroup.lift _ ((cl (Fintype.card ι)).comp GeneralLinearGroup.det) (by
    rintro _ ⟨a,rfl⟩
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,det_dilate,class_one]
    exact ⟨a,rfl⟩)

theorem flip_bar (A : GL ι k) : flip (bar A) = bar (reverse A) := rfl
theorem component_bar (A : GL ι k) :
    component (bar A) = cl (Fintype.card ι) (GeneralLinearGroup.det A) := rfl

end BUFM.Dwork.Matching

end
end


-- BUFM.DworkGroup
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d : ℕ}
set_option maxHeartbeats 850000
open Polynomial
namespace Numbers
variable (D : Numbers)

variable {ζ : kˣ} (e : ι ≃ Index D.r) [CharP k 2]

theorem classify (h : IsPrimitiveRoot ζ D.m) (g : Pair A B j (D.list e ζ) D.m)
    (hk : Nat.card k = 2^(2*D.d)) (K : Kantor ι k) : both A B = special ι k := by
  have hn := D.n_pos
  have ho := D.rank_odd
  have hf := D.factorial
  rw [← D.dim e] at hn ho hf
  have hs : both A B ≤ special ι k := fun a ha ↦ g.special a ha
  rcases K D.d D.degree hk hn ho _ hs g.irreducible (g.generated D.odd) with he|he|he|he
  · exact he
  · obtain ⟨i,hi,hl,P,hP⟩ := he
    obtain ⟨z,hz⟩ := hP B (second_mem A B)
    exact (D.no_descent e h g hi hl P z hz).elim
  · obtain ⟨P,hP⟩ := he
    exact (D.no_unitary e h g P (hP B (second_mem A B))).elim
  obtain ⟨π,hπ⟩ := he
  exact (g.no_monomial (by omega) hf π hπ).elim

theorem companion_group (h : IsPrimitiveRoot ζ D.m) (hk : Nat.card k = 2^(2*D.d))
    (K : Kantor ι k) (ha : A.val.charpoly = (1 : Matrix ι ι k).charpoly)
    (hb : B.val.charpoly = (diagonal (D.list e ζ)).charpoly) (hc : Column A B j) :
    both A B = special ι k :=
  D.classify e h (D.companion e h ha hb hc) hk K

end Numbers

end BUFM.Dwork

end
end


-- Positive.ComponentFibres
section


/-! # Fibres of the projective determinant map -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

theorem representatives (x : Project ι k) : ∃ A : GL ι k, bar A = x :=
  QuotientGroup.mk'_surjective _ x

theorem flip_flip (x : Project ι k) : flip (flip x) = x := by
  obtain ⟨a,rfl⟩ := representatives x
  rw [flip_bar,flip_bar,reverse_twice]

theorem component_flip (x : Project ι k) : component (flip x) = (component x)⁻¹ := by
  obtain ⟨a,rfl⟩ := representatives x
  rw [flip_bar,component_bar,component_bar,det_reverse,map_inv]

theorem component_trivial (x : Project ι k) :
    component x = 1 ↔ ∃ A ∈ special ι k, bar A = x := by
  obtain ⟨M,rfl⟩ := representatives x
  rw [component_bar,class_one]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨M * (dilate ι a)⁻¹,?_,by rw [map_mul,map_inv,scalar_bar,inv_one,mul_one]⟩
    have h : GeneralLinearGroup.det (M * (dilate ι a)⁻¹) = 1 := by
      rw [map_mul,map_inv,det_dilate,ha,mul_inv_cancel]
    exact congrArg Units.val h
  rintro ⟨A,hA,he⟩
  have ht : GeneralLinearGroup.det A = 1 := Units.ext hA
  rw [← class_one,← component_bar,← he,component_bar,ht,map_one]

theorem fibres (x y : Project ι k) :
    component x = component y ↔ ∃ A ∈ special ι k, bar A * x = y := by
  rw [eq_comm,← mul_inv_eq_one,← map_inv,← map_mul,component_trivial]
  simp only [eq_mul_inv_iff_mul_eq]

theorem class_pow {n : ℕ} (a : PowerClass n k) : a^n = 1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α := kˣ) n).range a
  exact (map_pow (cl n) x n).symm.trans ((class_one _ _).mpr ⟨x,rfl⟩)

theorem square_unique {n : ℕ} (hn : Odd n) {a b : PowerClass n k} (h : a*a = b*b) : a = b := by
  obtain ⟨r,hr⟩ := hn
  have ht : a^(2*r+1) = b^(2*r+1) := by rw [← hr,class_pow,class_pow]
  rw [pow_succ,pow_succ,pow_mul,pow_mul,sq,sq,h] at ht
  have h' := congrArg (((b*b)^r)⁻¹ * ·) ht
  simpa only [inv_mul_cancel_left] using h'

end BUFM.Dwork.Matching

end
end


-- Positive.MatchingAction
section


/-! # Polarized systems acting on projective isomorphisms -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

open CompactSupport
def mode (δ : Γ →* ℤ) (g : Γ) : Project ι k →* Project ι k :=
  if δ g = 1 then MonoidHom.id _ else flip

theorem mode_pos {g : Γ} (hg : δ g = 1) (x : Project ι k) : mode δ g x = x := by
  rw [mode,if_pos hg]; rfl

theorem mode_neg {g : Γ} (hg : δ g = -1) (x : Project ι k) : mode δ g x = flip x := by
  rw [mode,if_neg (show δ g ≠ 1 by omega)]

theorem mode_mul (δ : Γ →* ℤ) (g h : Γ) (x : Project ι k) :
    mode δ (g*h) x = mode δ g (mode δ h x) := by
  rcases sign_cases δ g with hg|hg <;> rcases sign_cases δ h with hh|hh <;>
    simp [mode,map_mul,hg,hh,flip_flip]

structure System (δ : Γ →* ℤ) (ι k : Type u) [Field k] [Fintype ι] [DecidableEq ι] where
  ν : Γ →* kˣ
  mat : Γ → GL ι k
  one : mat 1 = 1
  mul : ∀ g h, mat (g*h) = mat g * Polar.act δ ν g h (mat h)

namespace System
variable (D S : System δ ι k)

def proj (g : Γ) : Project ι k := bar (D.mat g)

theorem proj_mul (g h : Γ) :
    D.proj (g*h) = D.proj g * mode δ g (D.proj h) := by
  rw [proj,D.mul,map_mul,proj,proj,Polar.act,mode]
  split
  · rfl
  rw [twist_factor,map_mul,scalar_bar,one_mul,flip_bar]

def move (g : Γ) (x : Project ι k) := D.proj g * mode δ g x * (S.proj g)⁻¹

theorem move_one (x : Project ι k) : move D S 1 x = x := by
  simp [move,proj,D.one,S.one,mode]

theorem move_mul (g h : Γ) (x : Project ι k) :
    move D S (g*h) x = move D S g (move D S h x) := by
  simp only [move,proj_mul,mode_mul,map_mul,map_inv,_root_.mul_inv_rev,mul_assoc]

def action : Γ →* Equiv.Perm (Project ι k) where
  toFun g := ⟨move D S g,move D S g⁻¹,
    fun x ↦ by rw [← move_mul,inv_mul_cancel,move_one],
    fun x ↦ by rw [← move_mul,mul_inv_cancel,move_one]⟩
  map_one' := Equiv.ext (move_one D S)
  map_mul' g h := Equiv.ext (move_mul D S g h)

end System

end BUFM.Dwork.Matching

end
end


-- BUFM.SpecialSpan
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d : ℕ}
set_option maxHeartbeats 850000
open Polynomial
open Patch
variable {G : Type u} [Group G] {r s : G →* GL ι k}

theorem elementary_mem (hs : special ι k ≤ s.range) (a b : ι) (hab : a ≠ b) (t : k) :
    stdBasisMatrix a b t ∈ (mat (values s)).range := by
  have hu : IsUnit (transvection a b t) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_transvection_of_ne a b hab]
    exact isUnit_one
  obtain ⟨P,hP⟩ := hu
  have hp : P ∈ special ι k := by
    rw [special_iff,hP,det_transvection_of_ne a b hab]
  obtain ⟨g,rfl⟩ := hs hp
  refine ⟨MonoidAlgebra.of k G g - 1, ?_⟩
  change mat (values s) (MonoidAlgebra.of k G g - 1) = _
  rw [map_sub,map_one,mat,MonoidAlgebra.lift_of]
  change (s g).val - 1 = _
  rw [hP,transvection,add_sub_cancel_left]

theorem special_span [Nontrivial ι] (hs : special ι k ≤ s.range) :
    Function.Surjective (mat (values s)) := by
  intro X
  change X ∈ (mat (values s)).range
  rw [matrix_eq_sum_stdBasisMatrix X]
  apply Subalgebra.sum_mem
  intro a _
  apply Subalgebra.sum_mem
  intro b _
  by_cases hab : a = b
  · subst b
    obtain ⟨c,hc⟩ := exists_ne a
    have hh := (mat (values s)).range.mul_mem (elementary_mem hs a c hc.symm (X a a))
      (elementary_mem hs c a hc 1)
    simpa using hh
  exact elementary_mem hs a b hab _

end BUFM.Dwork

end
end


-- BUFM.SpecialTransport
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d : ℕ}
set_option maxHeartbeats 850000
open Polynomial
open Patch
variable {G : Type u} [Group G] {r s : G →* GL ι k}

theorem special_transport [Nontrivial ι] (hs : special ι k ≤ s.range)
    (h : ∀ g, (r g).val.trace = (s g).val.trace) :
    ∃ e : Matrix ι ι k ≃ₗ[k] Matrix ι ι k, ∀ g X,
      e ((r g).val * X) = (s g).val * e X := by
  have hv := special_span hs
  obtain ⟨ha,e,he⟩ := equivalence_of_relation (mat (values r)).toLinearMap
    (mat (values s)).toLinearMap hv (trace_relation h hv)
  change ∀ y, e (mat (values r) y) = mat (values s) y at he
  refine ⟨e,fun g X ↦ ?_⟩
  obtain ⟨y,rfl⟩ := ha X
  have he' := he (MonoidAlgebra.of k G g * y)
  rw [map_mul (mat (values r)),map_mul (mat (values s)),mat,mat,MonoidAlgebra.lift_of,MonoidAlgebra.lift_of] at he'
  change e ((r g).val * mat (values r) y) = (s g).val * e (mat (values r) y)
  rw [he]
  exact he'


theorem special_realization [Nontrivial ι] (hs : special ι k ≤ s.range)
    (hi : Simple s.range) (h : ∀ g, (r g).val.trace = (s g).val.trace) :
    ∃ P : GL ι k, ∀ g, P * r g * P⁻¹ = s g := by
  obtain ⟨e,he⟩ := special_transport hs h
  obtain ⟨T,hT⟩ := intertwiner hi e he
  obtain ⟨P,hP⟩ := Matrix.GeneralLinearGroup.toLin.surjective
    (LinearMap.GeneralLinearGroup.ofLinearEquiv T)
  have heq : action P = T.toLinearMap := congrArg Units.val hP
  refine ⟨P,fun g ↦ ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply action_injective
  rw [map_mul,map_mul,heq]
  exact LinearMap.ext (hT g)


end BUFM.Dwork

end
end


-- Positive.CommonComponent
section


/-! # The unique real component in odd rank -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace System
variable (D S : System δ ι k)

def compatible : Prop := ∀ g, δ g = 1 → component (D.proj g) = component (S.proj g)

variable {D S} {g c : Γ} {x y : Project ι k}

theorem same_move (D S : System δ ι k) (g : Γ)
    (h : component x = component y) :
    component (D.move S g x) = component (D.move S g y) := by
  rcases CompactSupport.sign_cases δ g with hg|hg
  · simp only [move,mode_pos hg,map_mul,h]
  simp only [move,mode_neg hg,map_mul,component_flip,h]

theorem compatible.even (h : D.compatible S) (hg : δ g = 1) (x : Project ι k) :
    component (D.move S g x) = component x := by
  rw [move,mode_pos hg,map_mul,map_mul,map_inv,h g hg]
  rw [mul_comm _ (component x),mul_inv_cancel_right]

theorem fixed_square (hc : δ c = -1) (hx : D.move S c x = x) :
    component x * component x = component (D.proj c) * (component (S.proj c))⁻¹ := by
  have hh := congrArg component hx
  rw [move,mode_neg hc,map_mul,map_mul,map_inv,component_flip] at hh
  conv_lhs => lhs;rw [← hh]
  rw [mul_right_comm _ _ (component x),inv_mul_cancel_right]

theorem real_unique (hn : Odd (Fintype.card ι)) (hc : δ c = -1)
    (hx : D.move S c x = x) (hy : component (D.move S c y) = component y) :
    component x = component y := by
  apply square_unique hn
  rw [fixed_square hc hx]
  rw [move,mode_neg hc,map_mul,map_mul,map_inv,component_flip] at hy
  conv_rhs => lhs;rw [← hy]
  rw [mul_right_comm _ _ (component y),inv_mul_cancel_right]

theorem compatible.stable (h : D.compatible S) (hc : δ c = -1) (hx : D.move S c x = x)
    (g : Γ) : component (D.move S g x) = component x := by
  rcases CompactSupport.sign_cases δ g with hg|hg
  · exact h.even hg x
  have hp : δ (g*c) = 1 := by rw [map_mul,hg,hc];decide
  have he := h.even hp x
  rwa [move_mul,hx] at he

theorem compatible.real (h : D.compatible S) (hn : Odd (Fintype.card ι))
    (hc : δ c = -1) (hx : D.move S c x = x) (hg : δ g = -1)
    (hy : D.move S g y = y) : component x = component y :=
  real_unique hn hc hx (h.stable hg hy c)

end System

end BUFM.Dwork.Matching

end
end


-- BUFM.ConjugateSpecial
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d : ℕ}
set_option maxHeartbeats 850000
open Polynomial
open Patch
variable {G : Type u} [Group G] {r s : G →* GL ι k}

theorem range_two {a b : G} (h : Subgroup.closure {a,b} = ⊤) :
    s.range = both (s a) (s b) := by
  rw [MonoidHom.range_eq_map,← h,MonoidHom.map_closure,Set.image_pair,both]

theorem det_conjugate (P X : GL ι k) : (P * X * P⁻¹).val.det = X.val.det := by
  rw [Units.val_mul,Units.val_mul,det_mul,det_mul,mul_comm P.val.det, mul_assoc,
    ← det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.det_one,mul_one]

theorem conjugate_special (hs : s.range = special ι k) (P : GL ι k)
    (h : ∀ g, P * r g * P⁻¹ = s g) : r.range = special ι k := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    rw [special_iff,← det_conjugate P, h]
    have ht : s g ∈ s.range := ⟨g,rfl⟩
    rw [hs] at ht
    exact ht
  intro X hx
  have hy : P * X * P⁻¹ ∈ s.range := by
    rw [hs,special_iff,det_conjugate]
    exact hx
  obtain ⟨g,hg⟩ := hy
  exact ⟨g,mul_left_cancel (mul_right_cancel ((h g).trans hg))⟩

theorem from_traces [Nontrivial ι] (hs : s.range = special ι k) (hi : Simple s.range)
    (h : ∀ g, (r g).val.trace = (s g).val.trace) : r.range = special ι k := by
  obtain ⟨P,hP⟩ := special_realization hs.ge hi h
  exact conjugate_special hs P hP

end BUFM.Dwork

end
end


-- Positive.ProductOrbit
section


/-! # Simultaneous geometric orbits in the two matching spaces -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

abbrev Both (ι k L : Type u) [Fintype ι] [DecidableEq ι] [Field k] [Field L] :=
  Project ι k × Project ι L
structure Comparison (δ : Γ →* ℤ) (ι k L : Type u)
    [Fintype ι] [DecidableEq ι] [Field k] [Field L] where
  D : System δ ι k
  S : System δ ι k
  E : System δ ι L
  T : System δ ι L

namespace Comparison
variable (A : Comparison δ ι k L) {U : Subgroup Γ} {x y : Both ι k L}

def move (g : Γ) (x : Both ι k L) : Both ι k L :=
  (A.D.move A.S g x.1,A.E.move A.T g x.2)

theorem move_mul (g h : Γ) (x : Both ι k L) :
    A.move (g*h) x = A.move g (A.move h x) := by
  simp only [move,System.move_mul]

theorem move_one (x : Both ι k L) : A.move 1 x = x := by simp [move,System.move_one]

def fibre (x : Both ι k L) := {y : Both ι k L |
  component x.1 = component y.1 ∧ component x.2 = component y.2}

def Full (U : Subgroup Γ) : Prop :=
  (∀ g ∈ U, δ g = 1 ∧ A.S.mat g = 1 ∧ A.T.mat g = 1) ∧
  (fun g ↦ (A.D.mat g,A.E.mat g)) '' (U : Set Γ) =
    {y | y.1 ∈ special ι k ∧ y.2 ∈ special ι L}

variable {A}

theorem Full.translation (F : A.Full U) {g : Γ} (hg : g ∈ U) (x : Both ι k L) :
    A.move g x = (bar (A.D.mat g)*x.1,bar (A.E.mat g)*x.2) := by
  obtain ⟨he,hs,ht⟩ := F.1 g hg
  simp [move,System.move,mode_pos he,System.proj,hs,ht]

theorem Full.orbit (F : A.Full U) : y ∈ fibre x ↔ ∃ g ∈ U, A.move g x = y := by
  rw [fibre,Set.mem_setOf_eq,fibres,fibres]
  constructor
  · rintro ⟨⟨g,hg,he⟩,⟨a,ha,ht⟩⟩
    have hh : (g,a) ∈ {z : GL ι k × GL ι L | z.1 ∈ special ι k ∧ z.2 ∈ special ι L} := ⟨hg,ha⟩
    rw [← F.2] at hh
    obtain ⟨s,hs,hy⟩ := hh
    obtain ⟨hk,hl⟩ := Prod.mk.inj hy
    refine ⟨s,hs,?_⟩
    rw [F.translation hs,hk,hl,he,ht]
  rintro ⟨g,hg,rfl⟩
  have hh := Set.mem_image_of_mem (fun g ↦ (A.D.mat g,A.E.mat g)) hg
  rw [F.2] at hh
  rw [F.translation hg]
  exact ⟨⟨_,hh.1,rfl⟩,⟨_,hh.2,rfl⟩⟩

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.OneColumn
section



/-! # A rank-one difference is supported on one column after a shear -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


def all_minors {R : Type v} [CommRing R] (M : Matrix ι ι R) : Prop :=
  ∀ i j a c, M i j * M a c = M i c * M a j

theorem all_minors.map {R S : Type v} [CommRing R] [CommRing S] {M : Matrix ι ι R}
    (h : all_minors M) (f : R →+* S) : all_minors (f.mapMatrix M) := by
  intro i j a c
  exact (map_mul f _ _).symm.trans ((congrArg f (h i j a c)).trans (map_mul f _ _))

def elementaryRow (j : ι) (v : ι → k) : Matrix ι ι k :=
  of fun i s ↦ if i = j then v s else 0

theorem elementary_mul (j : ι) (v : ι → k) (M : Matrix ι ι k) (i s : ι) :
    (M * elementaryRow j v) i s = M i j * v s := by
  simp [elementaryRow,Matrix.mul_apply,mul_ite]

theorem shear_unit {v : ι → k} (hv : v j = 0) :
    IsUnit (1 - elementaryRow j v) := by
  have he : elementaryRow j v * elementaryRow j v = 0 := by
    ext i s
    rw [elementary_mul]
    simp [elementaryRow,hv]
  have h : (1 - elementaryRow j v) * (1 + elementaryRow j v) = 1 := by
    rw [sub_mul,one_mul,mul_add,mul_one,he,add_zero,add_sub_cancel_right]
  exact isUnit_iff_exists.mpr ⟨_,h,Matrix.mul_eq_one_comm.mp h⟩

theorem compress [Nonempty ι] {M : Matrix ι ι k} (h : all_minors M) :
    ∃ (j : ι) (P : GL ι k), ∀ i s, s ≠ j → (M * P.val) i s = 0 := by
  by_cases he : ∀ i j, M i j = 0
  · exact ⟨Classical.arbitrary _,1,fun i s _ ↦ by rw [Units.val_one,mul_one,he]⟩
  push_neg at he
  obtain ⟨a,j,hj⟩ := he
  let v : ι → k := fun s ↦ if s = j then 0 else M a s / M a j
  have hu := shear_unit (j := j) (v := v) (if_pos rfl)
  refine ⟨j,hu.unit,fun i s hs ↦ ?_⟩
  change (M * (1 - elementaryRow j v)) i s = 0
  rw [mul_sub,mul_one,Matrix.sub_apply,elementary_mul,sub_eq_zero]
  dsimp only [v]
  rw [if_neg hs,← mul_div_assoc,h i j a s,mul_div_cancel_right₀ _ hj]

end BUFM.Dwork

end
end


-- Positive.StableOrbit
section


/-! # Descent of the component containing every real fixed point -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

structure Defined (A : Comparison δ ι k L) (x : Both ι k L) : Prop where
  stable : ∀ g y, y ∈ fibre x → A.move g y ∈ fibre x
  real : ∀ g, δ g = -1 → ∀ y, A.move g y = y → y ∈ fibre x

theorem descent (hd : A.D.compatible A.S) (he : A.E.compatible A.T)
    (hn : Odd (Fintype.card ι)) (hc : δ c = -1) (hx : A.move c x = x) :
    Defined A x := by
  obtain ⟨hk,hl⟩ := Prod.ext_iff.mp hx
  constructor
  · rintro g y ⟨hy,hz⟩
    exact ⟨(hd.stable hc hk g).symm.trans (System.same_move _ _ _ hy),
      (he.stable hc hl g).symm.trans (System.same_move _ _ _ hz)⟩
  intro g hg y hy
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp hy
  exact ⟨hd.real hn hc hk hg h₁,he.real hn hc hl hg h₂⟩

def Defined.action (H : Defined A x) : Γ →* Equiv.Perm (fibre x) :=
  let f (g : Γ) (y : fibre x) : fibre x := ⟨A.move g y.val,H.stable g _ y.prop⟩
  { toFun := fun g ↦ ⟨f g,f g⁻¹,
      fun y ↦ Subtype.ext (by dsimp [f];rw [← move_mul,inv_mul_cancel,move_one]),
      fun y ↦ Subtype.ext (by dsimp [f];rw [← move_mul,mul_inv_cancel,move_one])⟩
    map_one' := Equiv.ext fun y ↦ Subtype.ext (A.move_one _)
    map_mul' := fun g h ↦ Equiv.ext fun y ↦ Subtype.ext (A.move_mul g h y.val) }

theorem transitive (H : Defined A x) (F : A.Full U) (y z : fibre x) :
    ∃ g ∈ U, H.action g y = z := by
  have he : z.val ∈ fibre y.val :=
    ⟨y.prop.1.symm.trans z.prop.1,y.prop.2.symm.trans z.prop.2⟩
  obtain ⟨g,hg,ht⟩ := F.orbit.mp he
  exact ⟨g,hg,Subtype.ext ht⟩

end Comparison

end BUFM.Dwork.Matching

end
end
