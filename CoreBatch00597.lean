import CoreBatch00587
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Logic.Equiv.Basic
import CoreBatch00589
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Group.Pi.Basic


-- CompactSubindices
section


/-! # Conjugation and the indices of the compact subgroup -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

def turn (H : Subgroup G) (g : G) := H.map (MulAut.conj g).toMonoidHom
def mass (H : Subgroup G) (g : G) := size H (turn H g)

theorem mem_turn {H : Subgroup G} {g x : G} : x ∈ turn H g ↔ g⁻¹*x*g ∈ H := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change g⁻¹*(g*y*g⁻¹)*g ∈ H
    rwa [mul_assoc g y, inv_mul_cancel_left, inv_mul_cancel_right]
  · intro h
    refine ⟨_,h,?_⟩
    change g*(g⁻¹*x*g)*g⁻¹ = x
    rw [mul_assoc g⁻¹ x,mul_inv_cancel_left,mul_inv_cancel_right]

theorem turn_one (H : Subgroup G) : turn H 1 = H := by
  ext x
  simp [mem_turn]

theorem successive (H : Subgroup G) (g k : G) :
    turn (turn H g) k = turn H (k*g) := by
  ext x
  simp only [mem_turn,mul_inv_rev,mul_assoc]

theorem natural (f : G →* M) (H : Subgroup G) (g : G) :
    (turn H g).map f = turn (H.map f) (f g) := by
  unfold turn
  rw [map_map,map_map]
  congr 1
  ext x
  change f (g*x*g⁻¹) = f g*f x*(f g)⁻¹
  rw [map_mul,map_inv,map_mul]

theorem transported (H J : Subgroup G) (g : G) :
    size (turn H g) (turn J g) = size H J :=
  transfer _ (MulAut.conj g).injective H J

theorem reverse (H : Subgroup G) (g : G) :
    size (turn H g) H = mass H g⁻¹ := by
  rw [← transported _ _ g⁻¹,successive,inv_mul_cancel,turn_one]
  rfl

theorem mass_map (f : G →* M) (hf : Function.Injective f) (H : Subgroup G) (g : G) :
    mass (H.map f) (f g) = mass H g := by
  rw [mass,← natural,transfer f hf]
  rfl

theorem turn_inf (N H : Subgroup G) (g : G) :
    turn (N ⊓ H) g = turn N g ⊓ turn H g := by
  ext x
  simp only [mem_turn,mem_inf]

theorem turn_kernel (f : G →* M) (p : G) :
    turn f.ker p = f.ker := by
  ext x
  simp only [mem_turn,MonoidHom.mem_ker,map_mul,map_inv,mul_assoc,inv_mul_eq_iff_eq_mul,
    mul_one,mul_eq_right]

theorem stationary {H : Subgroup G} {g : G} (h : g ∈ H) : turn H g = H := by
  ext x
  rw [mem_turn,H.mul_mem_cancel_right h,H.mul_mem_cancel_left (H.inv_mem h)]

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- LeviIndices
section


/-! # Two index identities for a projection of a parabolic -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

theorem mass_factors (f : G →* M) (H : Subgroup G) (p : G) :
    mass H p = extra f H (turn H p) * mass (H.map f) (f p) * mass (f.ker ⊓ H) p ∧
    mass H p⁻¹ = extra f H (turn H p) * mass (H.map f) (f p)⁻¹ * mass (f.ker ⊓ H) p⁻¹ := by
  have e := factors f H (turn H p)
  have h := factors_reverse f H (turn H p)
  have t : f.ker ⊓ turn H p = turn (f.ker ⊓ H) p := by
    rw [turn_inf,turn_kernel]
  rw [natural,t] at e h
  rw [reverse,reverse,reverse] at h
  exact ⟨e,h⟩

theorem mapped_intersection (i : G →* W) (K : Subgroup W) (U : Subgroup G) :
    (U ⊓ K.comap i).map i = U.map i ⊓ K := by
  ext x
  constructor
  · rintro ⟨p,⟨hp,hk⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,hk⟩
  · rintro ⟨⟨p,hp,rfl⟩,hk⟩
    exact ⟨p,⟨hp,hk⟩,rfl⟩

theorem fixed_mass {H : Subgroup G} {k l : G} (hk : turn H k = H) (hl : turn H l = H)
    (p : G) : mass H (k*p*l) = mass H p := by
  rw [mass,← successive,hl,← successive]
  exact (congrArg (fun L ↦ size L (turn (turn H p) k)) hk).symm.trans (transported _ _ k)

theorem stable_inverse {H : Subgroup G} {k : G} (h : turn H k = H) : turn H k⁻¹ = H := by
  calc
    _ = turn (turn H k) k⁻¹ := congrArg (fun U ↦ turn U k⁻¹) h.symm
    _ = H := by rw [successive,inv_mul_cancel,turn_one]

theorem kernel_fixed (i : G →* W) (hi : Function.Injective i) (K : Subgroup W)
    {U : Subgroup G} {p q : G} {k l : K}
    (hk : turn (U.map i) k.val = U.map i) (hl : turn (U.map i) l.val = U.map i)
    (he : i q = k.val*i p*l.val) :
    mass (U ⊓ K.comap i) q = mass (U ⊓ K.comap i) p ∧
    mass (U ⊓ K.comap i) q⁻¹ = mass (U ⊓ K.comap i) p⁻¹ := by
  have ha : turn (U.map i ⊓ K) k.val = U.map i ⊓ K := by
    rw [turn_inf,hk,stationary k.property]
  have hb : turn (U.map i ⊓ K) l.val = U.map i ⊓ K := by
    rw [turn_inf,hl,stationary l.property]
  constructor
  · rw [← mass_map i hi _ q,← mass_map i hi _ p,mapped_intersection,he,fixed_mass ha hb]
  · rw [← mass_map i hi _ q⁻¹,← mass_map i hi _ p⁻¹,mapped_intersection,map_inv,map_inv,he,
        mul_inv_rev,mul_inv_rev,← mul_assoc,fixed_mass (stable_inverse hb) (stable_inverse ha)]

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- HalfIndex
section






/-! # Recovering the positive normalizing factor after reflection -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

theorem balance {a d h k x y u v : ℝ}
    (ha : 0 < a*x*u) (hd : 0 < d*y*u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 < h) (hk : 0 < k) (hs : a*x*u*h^2 = a*y*v) (ht : d*y*u*k^2 = d*x*v) :
    x*h = y*k := by
  have hq : a*d*u ≠ 0 := by
    have ha' := mul_ne_zero_iff.mp ha.ne'
    have hd' := mul_ne_zero_iff.mp hd.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero_iff.mp ha'.1).1
      (mul_ne_zero_iff.mp hd'.1).1) ha'.2
  have he : (x*h)^2 = (y*k)^2 := by
    apply mul_left_cancel₀ hq
    calc
      _ = a*x*u*h^2*(d*x) := by ring
      _ = d*y*u*k^2*(a*y) := by rw [hs,ht];ring
      _ = _ := by ring
  exact (pow_left_inj₀ (mul_nonneg hx hh.le) (mul_nonneg hy hk.le) (by decide : 2 ≠ 0)).mp he

def Ratio (H : Subgroup G) (p : G) (h : ℝ) : Prop :=
  0 < h ∧ 0 < mass H p ∧ (mass H p : ℝ)*h^2 = (mass H p⁻¹ : ℝ)

theorem reflected (f : G →* M) (H : Subgroup G) (β : M ≃* M)
    (hβ : (H.map f).map β.toMonoidHom = H.map f)
    {p q : G} {h k : ℝ} (hp : Ratio H p h) (hq : Ratio H q k)
    (he : f q = β ((f p)⁻¹))
    (hu : mass (f.ker ⊓ H) q = mass (f.ker ⊓ H) p ∧
      mass (f.ker ⊓ H) q⁻¹ = mass (f.ker ⊓ H) p⁻¹) :
    (mass (H.map f) (f p) : ℝ)*h = (mass (H.map f) (f p)⁻¹ : ℝ)*k := by
  have hb (x : M) : mass (H.map f) (β x) = mass (H.map f) x := by
    have e := mass_map β.toMonoidHom β.injective (H.map f) x
    rwa [hβ] at e
  obtain ⟨h₁,h₂⟩ := mass_factors f H p
  obtain ⟨k₁,k₂⟩ := mass_factors f H q
  rw [he,hb,hu.1] at k₁
  rw [he,← map_inv,inv_inv,hb,hu.2] at k₂
  obtain ⟨hh,hx,hs⟩ := hp
  obtain ⟨hk,hy,ht⟩ := hq
  rw [h₁,h₂] at hs
  rw [k₁,k₂] at ht
  rw [h₁] at hx
  rw [k₁] at hy
  push_cast at hs ht
  exact balance (by exact_mod_cast hx) (by exact_mod_cast hy) (by positivity)
    (by positivity) hh hk hs ht

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- BalancedIncidence
section




/-! # Weighted double counting along a symmetric relation -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

open Finset
variable {X : Type*} [Fintype X] {Λ : Type*}

def count (R : X → X → Prop) (p : X) := Nat.card {q // R p q}

theorem positive {R : X → X → Prop} {p : X} (he : ∃ q, R p q) : 0 < count R p := by
  haveI : Nonempty {q // R p q} := nonempty_subtype.mpr he
  exact Nat.card_pos

def row (R : X → X → Prop) (w : X → ℝ) (p q : X) :=
  if R p q then w p / (count R p : ℝ) else 0

theorem row_sum {R : X → X → Prop} (w : X → ℝ) {p : X} (he : ∃ q, R p q) :
    ∑ q, row R w p q = w p := by
  have h : (univ.filter (R p)).card = count R p := by
    rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hp : (count R p : ℝ) ≠ 0 := by exact_mod_cast (positive he).ne'
  unfold row
  rw [← sum_filter,sum_const,h,nsmul_eq_mul,mul_div_cancel₀ _ hp]

theorem double_count {R : X → X → Prop} (D : X → Λ) (w : Λ → ℝ)
    (h₀ : ∀ p, ∃ q, R p q) (hs : ∀ p q, R p q → R q p)
    (hw : ∀ p q, R p q → (count R q : ℝ)*w (D p) = (count R p : ℝ)*w (D q))
    {y z : Λ} (hd : ∀ p q, R p q → (D p = y ↔ D q = z)) :
    (Nat.card {p // D p = y} : ℝ)*w y = (Nat.card {p // D p = z} : ℝ)*w z := by
  let F (a : Λ) (p : X) := if D p = a then w (D p) else 0
  have h (a : Λ) : (Nat.card {p // D p = a} : ℝ)*w a = ∑ p, ∑ q, row R (F a) p q := by
    simp_rw [fun (p : X) ↦ row_sum (F a) (h₀ p)]
    unfold F
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_filter,
      sum_congr rfl (g:=fun _ ↦ w a) (fun i hi ↦ congrArg w (mem_filter.mp hi).2),
      sum_const,nsmul_eq_mul]
  rw [h y,h z,sum_comm]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  unfold row
  by_cases e : R q p
  · rw [if_pos e,if_pos (hs _ _ e)]
    unfold F
    rw [hd _ _ e]
    split
    · apply (div_eq_div_iff (by exact_mod_cast (positive (h₀ q)).ne')
          (by exact_mod_cast (positive (h₀ p)).ne')).mpr
      rw [mul_comm,mul_comm (w _)]
      exact hw q p e
    · simp
  · rw [if_neg e,if_neg (fun f ↦ e (hs _ _ f))]

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- ProjectedCells
section



/-! # The size of a double coset as a set of single cosets -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable (J : Subgroup G)

def block (x y : G) := ∃ a b : J, y = a.val*x*b.val

def image (x : G) : Set (G ⧸ J) :=
  Set.range fun a : J ↦ ((a.val*x : G) : G ⧸ J)

theorem image_iff {x y : G} : (y : G ⧸ J) ∈ image J x ↔ block J x y := by
  constructor
  · rintro ⟨a,e⟩
    exact ⟨a,⟨(a.val*x)⁻¹*y, QuotientGroup.eq.mp e⟩, (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left];exact b.property)⟩

theorem orbit_eq (x : G) (a b : J) :
    QuotientGroup.leftRel ((turn J x).subgroupOf J) a b ↔
      ((a.val*x : G) : G ⧸ J) = ((b.val*x : G) : G ⧸ J) := by
  rw [QuotientGroup.leftRel_apply, QuotientGroup.eq]
  change a.val⁻¹*b.val ∈ turn J x ↔ _
  rw [mem_turn,mul_inv_rev]
  simp only [mul_assoc]

theorem orbit_count (x : G) : Nat.card (image J x) = mass J x := by
  let v := fun a : J ↦ (⟨((a.val*x : G) : G ⧸ J),⟨a,rfl⟩⟩ : image J x)
  let f : (J ⧸ (turn J x).subgroupOf J) → image J x :=
    fun q ↦ Quotient.liftOn' q v (fun a b e ↦ Subtype.ext ((orbit_eq J x a b).mp e))
  symm
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · refine Quotient.ind' fun a ↦ ?_
    refine Quotient.ind' fun b ↦ ?_
    exact fun h ↦ Quotient.sound' ((orbit_eq J x a b).mpr (congrArg Subtype.val h))
  · rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩

def fibre {X : Type*} (m : X → G) (y : G) := {p // (m p : G ⧸ J) = y}

theorem count_block {X : Type*} (m : X → G) (x : G)
    (e : ∀ a : J, Nonempty (fibre J m (a.val*x) ≃ fibre J m x)) :
    Nat.card {p // block J x (m p)} = mass J x * Nat.card (fibre J m x) := by
  let T := Equiv.sigmaSubtypeFiberEquivSubtype (fun p ↦ (m p : G ⧸ J))
    (p:=fun p ↦ block J x (m p)) (q:=fun y ↦ y ∈ image J x)
    (fun _ ↦ (image_iff J).symm)
  have aux : ∀ y : image J x,
      Nonempty ({p // (m p : G ⧸ J) = y.val} ≃ fibre J m x) := by
    rintro ⟨_,a,rfl⟩
    exact e a
  rw [← orbit_count, ← Nat.card_prod]
  exact Nat.card_congr (T.symm.trans (Equiv.sigmaEquivProdOfEquiv (fun y ↦ (aux y).some)))

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- WallReversal
section



/-! # Pairing the projected double cosets under an anti-involution -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable {J : Subgroup M} {x y z : M}

theorem block_self (J : Subgroup M) (x : M) : block J x x :=
  ⟨1,1,by simp⟩

theorem block_back (h : block J x y) : block J y x := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨i⁻¹,j⁻¹,by simp only [coe_inv];group⟩

theorem block_step (h : block J x y) (e : block J y z) : block J x z := by
  obtain ⟨i,j,rfl⟩ := h
  obtain ⟨a,b,rfl⟩ := e
  exact ⟨a*i,j*b,by simp only [coe_mul,mul_assoc]⟩

theorem block_eq {H : Subgroup G} {f : G →* M}
    {Λ : Type*} {d : G → Λ} (hd : ∀ p q, f p = f q → d p = d q)
    (hi : ∀ (p : G) (a b : H), d (a.val*p*b.val) = d p)
    {p q : G} (e : block (H.map f) (f p) (f q)) : d q = d p := by
  obtain ⟨⟨_,a,ha,rfl⟩,⟨_,b,hb,rfl⟩,h⟩ := e
  apply Eq.trans _ (hi p ⟨a,ha⟩ ⟨b,hb⟩)
  apply hd
  rw [map_mul,map_mul]
  exact h

structure Flip (J : Subgroup M) where
  β : M ≃* M
  twice : Function.Involutive β
  compact : J.map β.toMonoidHom = J

namespace Flip
variable (e : Flip J)

def α (x : M) := e.β x⁻¹

theorem twice_apply (x : M) : e.α (e.α x) = x := by
  rw [α,α,← map_inv,inv_inv]
  exact e.twice x

theorem stable (a : J) : e.α a.val ∈ J := by
  have h : e.α a.val ∈ J.map e.β.toMonoidHom := ⟨_,J.inv_mem a.property,rfl⟩
  rwa [e.compact] at h

theorem pair (h : block J x y) : block J (e.α x) (e.α y) := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨⟨_,e.stable b⟩,⟨_,e.stable a⟩,?_⟩
  simp only [α,mul_inv_rev,map_mul,mul_assoc]

def hits (x y : M) := block J (e.α x) y

theorem hits_symm (h : e.hits x y) : e.hits y x := by
  have h' := block_back (e.pair h)
  rwa [e.twice_apply] at h'

theorem other (h : e.hits x y) : block J x (e.α y) := block_back (e.hits_symm h)

theorem exchange (x : M) : mass J (e.α x) = mass J x⁻¹ := by
  have h := mass_map e.β.toMonoidHom e.β.injective J x⁻¹
  rwa [e.compact] at h

end Flip

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- WeightedReversal
section


/-! # A finite reflection identity from equal fibres over projected cosets -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable {X : Type*} [Fintype X] {Λ : Type*}
variable {J : Subgroup M} (e : Flip J) (m : X → M) (d : X → Λ)
  (s : Λ → Λ) (w : Λ → ℝ)

def relation (p q : X) := e.hits (m p) (m q)

structure Matched : Prop where
  uniform : ∀ x : M, ∀ a : J, Nonempty (fibre J m (a.val*x) ≃ fibre J m x)
  reflect : ∀ p : X, Nonempty (fibre J m (e.α (m p)) ≃ fibre J m (m p))
  degree : ∀ p q, relation e m p q → d q = s (d p)
  ratio : ∀ p, (mass J (m p) : ℝ)*w (d p) = (mass J (m p)⁻¹ : ℝ)*w (s (d p))

namespace Matched
variable {e m d s w} (h : Matched e m d s w)

include h
theorem neighbour (p : X) : ∃ q, relation e m p q := by
  obtain ⟨q,hq⟩ := (h.reflect p).some.symm ⟨p,rfl⟩
  exact ⟨q,(image_iff J).mp ⟨1,by simpa using hq.symm⟩⟩

theorem valency (p : X) :
    count (relation e m) p = mass J (m p)⁻¹ * Nat.card (fibre J m (m p)) := by
  have t := count_block J m (e.α (m p)) (h.uniform _)
  rw [e.exchange, Nat.card_congr (h.reflect p).some] at t
  exact t

theorem opposite {p q : X} (hpq : relation e m p q) :
    count (relation e m) q = mass J (m p) * Nat.card (fibre J m (m p)) := by
  have u := e.other hpq
  have a : (fun t ↦ relation e m q t) = (fun t ↦ block J (m p) (m t)) := by
    funext t
    exact propext ⟨block_step u,block_step (block_back u)⟩
  unfold count
  change Nat.card (Subtype (fun t ↦ relation e m q t)) = _
  rw [a]
  exact count_block J m (m p) (h.uniform _)

theorem weighted {p q : X} (hpq : relation e m p q) :
    (count (relation e m) q : ℝ)*w (d p) = (count (relation e m) p : ℝ)*w (d q) := by
  rw [h.opposite hpq,h.valency,h.degree _ _ hpq,Nat.cast_mul,Nat.cast_mul,
    mul_right_comm,mul_right_comm _ _ (w _),h.ratio]

theorem same_sum (hs : Function.Involutive s) (y : Λ) :
    (Nat.card {p // d p = y} : ℝ)*w y = (Nat.card {p // d p = s y} : ℝ)*w (s y) := by
  refine double_count d w h.neighbour (fun _ _ ↦ e.hits_symm) (fun _ _ ↦ h.weighted) ?_
  intro p q he
  rw [h.degree p q he,hs.injective.eq_iff]

end Matched

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- RadicalFibres
section


/-! # Fibres of the map to single cosets of the projected compact -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable (i : G →* W) (f : G →* M) (K : Subgroup W)
abbrev compact := K.comap i
abbrev projected := (compact i K).map f
abbrev unip := f.ker.map i

theorem quotient_mul {x y k : W} :
    ((k*x : W) : W ⧸ K) = k*y ↔ (x : W ⧸ K) = y := by
  rw [QuotientGroup.eq,QuotientGroup.eq,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem projected_eq {p q : G} (hp : (i p : W ⧸ K) = i q) :
    (f p : M ⧸ projected i f K) = f q := by
  refine QuotientGroup.eq.mpr ⟨p⁻¹*q,?_,by rw [map_mul,map_inv]⟩
  change i (p⁻¹*q) ∈ K
  rw [map_mul,map_inv]
  exact QuotientGroup.eq.mp hp

def along (U : Subgroup W) (x y : W) : Prop :=
  ∃ u ∈ U, (x : W ⧸ K) = u*y

theorem along_iff (p q : G) :
    (f p : M ⧸ projected i f K) = f q ↔ along K (unip i f) (i p) (i q) := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := QuotientGroup.eq.mp h.symm
    refine ⟨_,⟨p*a⁻¹*q⁻¹,MonoidHom.mem_ker.mpr ?_,rfl⟩,?_⟩
    · rw [map_mul,map_mul,map_inv,map_inv,he]
      group
    · apply QuotientGroup.eq.mpr
      rw [map_mul,map_mul,map_inv,map_inv,mul_assoc _ (i q)⁻¹,inv_mul_cancel,mul_one,
        inv_mul_cancel_left]
      exact K.inv_mem ha
  · rintro ⟨_,⟨u,hu,rfl⟩,e⟩
    rw [← map_mul] at e
    have h := projected_eq i f K e
    rwa [map_mul,MonoidHom.mem_ker.mp hu,one_mul] at h

theorem along_right (U : Subgroup W) {x y y' : W}
    (e : (y : W ⧸ K) = y') : along K U x y ↔ along K U x y' := by
  exact exists_congr fun u ↦ and_congr_right fun _ ↦
    (congrArg _ ((quotient_mul K (k:=u)).mpr e)).to_iff

theorem along_left (U : Subgroup W) {x x' y : W}
    (e : (x : W ⧸ K) = x') : along K U x y ↔ along K U x' y := by
  unfold along
  rw [e]

theorem along_shift {U : Subgroup W} {k : W} (h : turn U k = U) (x y : W) :
    along K U (k*x) (k*y) ↔ along K U x y := by
  constructor
  · rintro ⟨u,hu,e⟩
    have hu' := (mem_turn.mp (show u ∈ turn U k from h.symm ▸ hu))
    refine ⟨_,hu',(quotient_mul K (k:=k)).mp ?_⟩
    rwa [← mul_assoc,← mul_assoc k,mul_inv_cancel_left,mul_assoc]
  · rintro ⟨u,hu,e⟩
    refine ⟨k*u*k⁻¹,h ▸ (show k*u*k⁻¹ ∈ turn U k from ⟨_,hu,rfl⟩),?_⟩
    rw [mul_assoc,inv_mul_cancel_left,mul_assoc]
    exact (quotient_mul K).mpr e

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- CompactTranslation
section


/-! # Compact translations identify the two fibres -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable {X : Type*} {Λ : Type*} {i : G →* W} {f : G →* M} {K : Subgroup W}
    {b : X → G} {d : G → Λ} {s : Λ → Λ} {w : Λ → ℝ}

structure Translating (i : G →* W) (K : Subgroup W) (b : X → G) where
  move : K → Equiv.Perm X
  coset : ∀ k : K, ∀ p, ((i (b (move k p))) : W ⧸ K) = k.val*i (b p)

structure Related (i : G →* W) (f : G →* M) (K : Subgroup W) (a c : G) : Prop where
  move : ∃ k l : K, turn (unip i f) k.val = unip i f ∧ turn (unip i f) l.val = unip i f ∧
    i c = k.val*i a*l.val

namespace Translating
variable (T : Translating i K b)

include T
theorem lifted {a c : G} (h : Related i f K a c) :
    Nonempty (fibre (projected i f K) (f ∘ b) (f c) ≃ fibre (projected i f K) (f ∘ b) (f a)) := by
  obtain ⟨k,l,hk,_,he⟩ := h.move
  have hh : (i c : W ⧸ K) = k.val*i a := by
    rw [he,eq_comm]
    exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left];exact l.property)
  refine ⟨(Equiv.subtypeEquiv (T.move k) ?_).symm⟩
  intro p
  change ((f (b p) : M ⧸ projected i f K) = f a) ↔
      ((f (b (T.move k p)) : M ⧸ projected i f K) = f c)
  rw [along_iff,along_iff,along_left K _ (T.coset k p),along_right K _ hh,along_shift K hk]

theorem even (f : G →* M) (x : M) (j : projected i f K) :
    Nonempty (fibre (projected i f K) (f ∘ b) (j.val*x) ≃ fibre (projected i f K) (f ∘ b) x) := by
  obtain ⟨a,ha,hj⟩ := j.property
  let k : K := ⟨i a,ha⟩
  refine ⟨(Equiv.subtypeEquiv (T.move k) ?_).symm⟩
  intro p
  have e : ((i (b (T.move k p))) : W ⧸ K) = i (a*b p) := by
    rw [map_mul]
    exact T.coset k p
  have h := projected_eq i f K e
  rw [map_mul,hj] at h
  change ((f (b p) : M ⧸ projected i f K) = x) ↔
    ((f (b (T.move k p)) : M ⧸ projected i f K) = j.val*x)
  rw [h,quotient_mul]

end Translating

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- ParabolicReflection
section


/-! # The normalized coefficient is unchanged by one reflection -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable {X : Type*} {Λ : Type*} {i : G →* W} {f : G →* M} {K : Subgroup W}
    {b : X → G} {d : G → Λ} {s : Λ → Λ} {w : Λ → ℝ}

structure Wall (i : G →* W) (f : G →* M) (K : Subgroup W)
    (d : G → Λ) (s : Λ → Λ) where
  flip : Flip (projected i f K)
  descends : ∀ p q, f p = f q → d p = d q
  lift : ∀ p, ∃ q, Related i f K p q ∧ f q = flip.α (f p) ∧ d q = s (d p)

structure Normalized (i : G →* W) (K : Subgroup W) (d : G → Λ) (w : Λ → ℝ) : Prop where
  inj : Function.Injective i
  units : ∀ p (a b : compact i K), d (a.val*p*b.val) = d p
  modulus : ∀ p, Ratio (compact i K) p (w (d p))

namespace Wall
variable (A : Wall i f K d s) (T : Translating i K b) (D : Normalized i K d w)

include A D in
theorem move_ratio (p : G) :
    (mass (projected i f K) (f p) : ℝ)*w (d p) =
      (mass (projected i f K) (f p)⁻¹ : ℝ)*w (s (d p)) := by
  obtain ⟨q,hq,e,he⟩ := A.lift p
  obtain ⟨k,l,hk,hl,ha⟩ := hq.move
  rw [← he]
  exact reflected f _ _ A.flip.compact (D.modulus p) (D.modulus q) e
    (kernel_fixed i D.inj K (U:=f.ker) (k:=k) (l:=l) hk hl ha)

include T D in
theorem matched : Matched A.flip (f ∘ b) (d ∘ b) s w where
  uniform := T.even f
  reflect p := by
    obtain ⟨q,hq,e,_⟩ := A.lift (b p)
    rw [Function.comp_apply,← e]
    exact T.lifted hq
  degree p q he := by
    obtain ⟨u,_,e,h⟩ := A.lift (b p)
    apply Eq.trans _ h
    exact block_eq A.descends D.units (p:=u) (q:=b q) (by rw [e];exact he)
  ratio p := A.move_ratio D (b p)

include A T D in
theorem invariant [Fintype X] (hs : Function.Involutive s) (y : Λ) :
    (Nat.card {p // d (b p) = y} : ℝ)*w y =
      (Nat.card {p // d (b p) = s y} : ℝ)*w (s y) :=
  (A.matched T D).same_sum hs y

end Wall

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- RankOneTorus
section


/-! # Cartan representatives and the central correction to inversion -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable {Λ : Type*} [AddCommGroup Λ] {s : Λ → Λ}
    {L : Subgroup M} {τ : Λ → M}

/-- A rank-one relative root, with the other torus factors retained.
The map ν is the valuation of the block determinant on a two by two linear block.
It vanishes on the final rank-one unitary block. -/
structure Cartan (L : Subgroup M) (τ : Λ → M) (s : Λ → Λ) where
  add : ∀ x y, τ (x+y) = τ x * τ y
  factor : ∀ m : M, ∃ y, block L (τ y) m
  representative : ∃ k : L, ∀ y, k.val * τ y * k.val⁻¹ = τ (s y)
  central : ∀ y m, Commute (τ (y+s y)) m
  ν : M → Λ
  linear : ∀ x y, ν (x*y) = ν x + ν y
  integral : ∀ k : L, ν k.val = 0
  torus : ∀ y, ν (τ y) = y+s y

namespace Cartan
variable (A : Cartan L τ s)

include A in
theorem zero : τ 0 = 1 := by
  have h := A.add 0 0
  rw [zero_add] at h
  exact (mul_left_cancel (h.symm.trans (mul_one _).symm))

def c (m : M) := τ (A.ν m)

theorem trivial (k : L) : A.c k.val = 1 := by rw [c,A.integral,A.zero]

theorem product (x y : M) : A.c (x*y) = A.c x*A.c y := by rw [c,A.linear,A.add];rfl

theorem inverse (x : M) : A.c x⁻¹ = (A.c x)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← A.product,mul_inv_cancel]
  exact A.trivial 1

theorem decomposition (x : M) : ∃ y, A.ν x = y+s y := by
  obtain ⟨y,k,l,rfl⟩ := A.factor x
  exact ⟨y,by rw [A.linear,A.linear,A.integral,A.integral,A.torus,zero_add,add_zero]⟩

theorem scalar (x y : M) : Commute (A.c x) y := by
  obtain ⟨z,hz⟩ := A.decomposition x
  rw [c,hz]
  exact A.central _ _

theorem square (hs : Function.Involutive s) (x : M) :
    A.c (A.c x) = A.c x * A.c x := by
  obtain ⟨y,hy⟩ := A.decomposition x
  unfold c
  rw [A.torus,hy]
  have h := A.torus (s y)
  rw [hs y,add_comm (s y)] at h
  have h' := A.torus (y+s y)
  rw [A.add,A.linear,A.torus,h] at h'
  rw [← h',A.add (y+s y)]

end Cartan

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- CentralReversal
section


/-! # A double coset is preserved by inversion with central correction -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable {Λ : Type*} [AddCommGroup Λ] {s : Λ → Λ}
    {L : Subgroup M} {τ : Λ → M}

namespace Cartan
variable (A : Cartan L τ s) (hs : Function.Involutive s)

def twist (x : M) := x*(A.c x)⁻¹

theorem twist_mul (x y : M) : A.twist (x*y) = A.twist x*A.twist y := by
  have h := ((A.scalar x (y*(A.c y)⁻¹)).inv_left).eq
  unfold twist
  rw [A.product,mul_inv_rev,mul_assoc,mul_assoc,h,mul_assoc y]

include hs in
theorem twist_twice : Function.Involutive A.twist := by
  intro x
  unfold twist
  rw [A.product,A.inverse,A.square hs]
  group

def twistEquiv : M ≃* M where
  toFun := A.twist
  invFun := A.twist
  left_inv := A.twist_twice hs
  right_inv := A.twist_twice hs
  map_mul' := A.twist_mul

def flip {J : Subgroup M} (h : ∀ u : J, A.c u.val = 1) : Flip J where
  β := A.twistEquiv hs
  twice := A.twist_twice hs
  compact := by
    have hu (u : J) : (A.twistEquiv hs).toMonoidHom u.val = u.val := by
      change A.twist _ = _
      rw [twist,h u,inv_one,mul_one]
    ext x
    constructor
    · rintro ⟨u,hu',rfl⟩
      rw [hu ⟨u,hu'⟩]
      exact hu'
    · intro h'
      exact ⟨_,h',hu ⟨x,h'⟩⟩

theorem twist_inv (x : M) : A.twist x⁻¹ = x⁻¹*A.c x := by rw [twist,A.inverse,inv_inv]

theorem chamber (x : M) : block L x (x⁻¹*A.c x) := by
  obtain ⟨y,k,l,rfl⟩ := A.factor x
  obtain ⟨a,ha⟩ := A.representative
  have hv : block L (τ y) (τ (s y)) := ⟨a,a⁻¹,(ha y).symm⟩
  refine block_step (block_back (block_step (block_self L (τ y)) ⟨k,l,rfl⟩)) (block_step hv ?_)
  refine ⟨l⁻¹,k⁻¹,?_⟩
  rw [A.product,A.product,A.trivial,A.trivial,one_mul,mul_one,
    mul_inv_rev,mul_inv_rev,coe_inv,coe_inv,mul_assoc,mul_assoc,
    (A.scalar _ _).symm.eq,c,A.torus,A.add,mul_assoc (τ y),inv_mul_cancel_left,mul_assoc]

end Cartan

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- ParabolicProjection
section


/-! # Lifting a compact double coset through the Levi projection -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable {X : Type*} {Λ : Type*} [AddCommGroup Λ] {i : G →* W} {j : M →* W} {f : G →* M} {K : Subgroup W}
    {b : X → G} {d : G → Λ} {s : Λ → Λ} {w : Λ → ℝ}
variable {t : Λ → G}

structure Levi (i : G →* W) (K : Subgroup W) (j : M →* W) (f : G →* M) : Prop where
  section_on : ∀ p, ∃ a, f a = f p ∧ i a = j (f p)
  stable : ∀ a : K.comap j, turn (unip i f) (j a.val) = unip i f

namespace Levi
variable (A : Levi i K j f)
include A

theorem radical (p : G) : i p*(j (f p))⁻¹ ∈ unip i f := by
  obtain ⟨a,ha,hi⟩ := A.section_on p
  refine ⟨p*a⁻¹,MonoidHom.mem_ker.mpr ?_,?_⟩
  · rw [map_mul,map_inv,ha,mul_inv_cancel]
  · rw [map_mul,map_inv,hi]

theorem compatible {p q : G} (e : block (K.comap j) (f p) (f q)) :
    ∃ q', Related i f K p q' ∧ f q' = f q := by
  obtain ⟨a,b,h⟩ := e
  have he : j a.val*(i p*(j (f p))⁻¹)*(j a.val)⁻¹ ∈ unip i f := by
    rw [← A.stable a]
    exact ⟨_,A.radical p,rfl⟩
  obtain ⟨u,hu,hi⟩ := he
  obtain ⟨v,hv,hi'⟩ := A.section_on q
  refine ⟨u*v,⟨⟨_,a.property⟩,⟨_,b.property⟩,A.stable a,A.stable b,?_⟩,?_⟩
  · rw [map_mul,hi,hi',h,map_mul,map_mul]
    group
  · rw [map_mul,MonoidHom.mem_ker.mp hu,hv,one_mul]

end Levi

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- LeviCartanWall
section


/-! # Obtaining the reflection data from a rank-one Levi and its Cartan decomposition -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable {X : Type*} {Λ : Type*} [AddCommGroup Λ] {i : G →* W} {j : M →* W} {f : G →* M} {K : Subgroup W}
    {b : X → G} {d : G → Λ} {s : Λ → Λ} {w : Λ → ℝ}
variable {t : Λ → G}

structure Lattice (i : G →* W) (K : Subgroup W) (d : G → Λ) (t : Λ → G) : Prop where
  linear : ∀ p q, d (p*q) = d p + d q
  integral : ∀ a : compact i K, d a.val = 0
  right : ∀ y, d (t y) = y

structure RankOne (i : G →* W) (K : Subgroup W) (d : G → Λ) (t : Λ → G) (s : Λ → Λ) where
  M : Type u
  [group : Group M]
  j : M →* W
  f : G →* M
  levi : Levi i K j f
  cartan : Cartan (K.comap j) (f ∘ t) s
  radical : ∀ p ∈ f.ker, d p = 0
  determinant : ∀ p, cartan.ν (f p) = d p + s (d p)

attribute [instance] RankOne.group

namespace Lattice
variable (D : Lattice i K d t)
include D

theorem inverse (p : G) : d p⁻¹ = -d p := by
  symm
  apply neg_eq_of_add_eq_zero_left
  rw [← D.linear,inv_mul_cancel]
  exact D.integral 1

theorem units (p : G) (a b : compact i K) : d (a.val*p*b.val) = d p := by
  rw [D.linear,D.linear,D.integral a,D.integral b,zero_add,add_zero]
end Lattice

namespace RankOne
variable (A : RankOne i K d t s) (D : Lattice i K d t)
    (hz : s 0 = 0) (hs : Function.Involutive s)

include D in
theorem descends (p q : G) (h : A.f p = A.f q) : d p = d q := by
  have e : p*q⁻¹ ∈ A.f.ker := MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,h,mul_inv_cancel])
  have r := A.radical _ e
  rwa [D.linear,D.inverse,← sub_eq_add_neg,sub_eq_zero] at r

include D hz in
theorem trivial (u : projected i A.f K) : A.cartan.c u.val = 1 := by
  obtain ⟨a,ha,he⟩ := u.property
  rw [← he,Cartan.c,A.determinant,D.integral ⟨a,ha⟩,hz,zero_add,A.cartan.zero]

include D hz hs in
def wall : Wall i A.f K d s where
  flip := A.cartan.flip hs (A.trivial D hz)
  descends := A.descends D
  lift p := by
    let q := p⁻¹ * t (d p+s (d p))
    have he : A.f q = (A.f p)⁻¹*A.cartan.c (A.f p) := by
      rw [Cartan.c,A.determinant]
      exact (map_mul _ _ _).trans (congrArg (· * A.f (t _)) (map_inv A.f p))
    have ht : block (K.comap A.j) (A.f p) (A.f q) := he.symm ▸ A.cartan.chamber (A.f p)
    obtain ⟨v,hv,he'⟩ := A.levi.compatible ht
    refine ⟨v,hv,?_,?_⟩
    · change A.f v = A.cartan.twist (A.f p)⁻¹
      rw [he',he,A.cartan.twist_inv]
    · rw [A.descends D _ _ he']
      unfold q
      rw [D.linear,D.inverse,D.right,neg_add_cancel_left]

end RankOne

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- IwasawaOrbit
section



/-! # The compact action on the finite support of a spherical indicator -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 410000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {n : ℕ}

open BUFM.Control.Adeles.SphericalHecke
namespace FiniteOrbit
variable (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (x : G)

def points := ((indicator hc x).coefficients ho).support

theorem move_mk (a : G) (q : G ⧸ K) :
    (MulAction.toPerm a) q = ((a*q.out : G) : G ⧸ K) := by
  change a • q = _
  exact (congrArg (fun t : G ⧸ K ↦ a • t) (Quotient.out_eq q)).symm

theorem stays (a : K) (q : G ⧸ K) :
    q ∈ points ho hc x ↔ (MulAction.toPerm a.val) q ∈ points ho hc x := by
  unfold points
  rw [coefficients_mem,coefficients_mem,move_mk]
  let t := a.val*q.out
  have h : (t : G ⧸ K) = ((t : G ⧸ K).out : G) := (Quotient.out_eq _).symm
  exact (cell_left x q.out a).symm.trans (related_cell h x)

def left (a : K) : Equiv.Perm (points ho hc x) :=
  Equiv.subtypeEquiv (MulAction.toPerm a.val) (stays ho hc x a)

variable (D : Chart K (Fin n))

def component (q : G ⧸ K) := (D.iwasawa q.out).choose

theorem from_component (q : G ⧸ K) :
    ((D.P.subtype (component D q)) : G ⧸ K) = q := by
  let y := component D q
  obtain ⟨k,hk⟩ := (D.iwasawa q.out).choose_spec
  change q.out = y.val*k.val at hk
  refine Eq.trans ?_ (Quotient.out_eq q)
  rw [hk]
  exact (QuotientGroup.mk_mul_of_mem _ k.property).symm

def action :
    Translating D.P.subtype K (fun q : points ho hc x ↦ component D q.val) where
  move := left ho hc x
  coset a p := by
    rw [from_component]
    change (MulAction.toPerm a.val) p.val = _
    rw [move_mk,quotient_mul,from_component]
    exact Quotient.out_eq _

theorem slice (x' y : Weight (Fin n)) :
    Nat.card {p : points ho hc (D.lift x').val // D.degree (component D p.val) = y} =
      (D.slice ho hc x' y).card := by
  let s := points ho hc (D.lift x').val
  have e : {p : s // D.degree (component D p.val) = y} ≃ ↥(D.slice ho hc x' y) :=
    { toFun := fun p ↦ ⟨p.val.val,(D.slice_iff ho hc x' y _).mpr ⟨(coefficients_mem ho hc _ _).mp p.val.property,p.property⟩⟩
      invFun := fun p ↦ ⟨⟨p.val,(coefficients_mem ho hc _ _).mpr ((D.slice_iff ho hc x' y _).mp p.property).1⟩,((D.slice_iff ho hc x' y _).mp p.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

end FiniteOrbit

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- SimpleOrbits
section



/-! # Simple cyclic subspaces and commuting actions -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}

def orbit (r : H →* End F V) (x : V) : Submodule F V :=
  Submodule.span F (Set.range fun g ↦ r g x)

def Stable (r : H →* End F V) (U : Submodule F V) : Prop :=
  ∀ g, ∀ x ∈ U, r g x ∈ U

def Simple (r : H →* End F V) : Prop :=
  ∀ U, Stable r U → U = ⊥ ∨ U = ⊤

def Minimal (r : H →* End F V) (x : V) : Prop :=
  ∀ y ∈ orbit r x, y ≠ 0 → x ∈ orbit r y

theorem move (r : H →* End F V) (x : V) (g : H) : r g x ∈ orbit r x :=
  Submodule.subset_span ⟨g,rfl⟩

theorem here (r : H →* End F V) (x : V) : x ∈ orbit r x := by
  simpa using move r x 1

theorem stable (r : H →* End F V) (x : V) : Stable r (orbit r x) := by
  intro g y hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a,rfl⟩ := h
    rw [← End.mul_apply,← map_mul]
    exact move _ _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem Stable.le {U : Submodule F V} (h : Stable r U) (hx : x ∈ U) :
    orbit r x ≤ U :=
  Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact h g _ hx)

theorem Simple.cyclic (h : Simple r) (hx : x ≠ 0) : orbit r x = ⊤ := by
  refine (h _ (stable r x)).resolve_left fun he ↦ hx ?_
  exact (Submodule.mem_bot F).mp (he ▸ here r x)

theorem Simple.all (h : Simple r) (hx : x ≠ 0) (y : V) : y ∈ orbit r x := by
  rw [h.cyclic hx]
  trivial

theorem Minimal.stable {U : Submodule F V} (h : Minimal r x) (hs : Stable r U)
    (h₁ : y ∈ orbit r x) (h₂ : y ∈ U) (hn : y ≠ 0) : orbit r x ≤ U :=
  hs.le (hs.le h₂ (h y h₁ hn))

def Central (r : H →* End F V) (A : End F V) : Prop :=
  ∀ g z, A (r g z) = r g (A z)

theorem image_orbit {T : End F V} (ht : Central r T) (x : V) :
    (orbit r x).map T = orbit r (T x) := by
  unfold orbit
  rw [Submodule.map_span, ← Set.range_comp]
  exact congrArg (fun f : H → V ↦ Submodule.span F (Set.range f)) (funext (fun g ↦ ht g x))

theorem Minimal.map (h : Minimal r x) {T : End F V} (ht : Central r T) :
    Minimal r (T x) := by
  intro y hy hn
  rw [← image_orbit ht] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  rw [← image_orbit ht]
  exact ⟨x, h z hz (fun he ↦ hn (he ▸ map_zero T)), rfl⟩

theorem Minimal.commuting {J : Type u} [Group J] (h : Minimal r x)
    {s : J →* End F V} (hc : ∀ a, Central r (s a)) (hy : y ∈ orbit s x) :
    Minimal r y := by
  suffices ∃ T : End F V, Central r T ∧ T x = y by
    obtain ⟨T,ht,rfl⟩ := this
    exact h.map ht
  induction hy using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨a,rfl⟩ := he
    exact ⟨s a,hc a,rfl⟩
  | zero => exact ⟨0,fun g z ↦ (map_zero (r g)).symm,rfl⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨A,hA,rfl⟩ := ha
    obtain ⟨B,hB,rfl⟩ := hb
    exact ⟨A+B,fun g z ↦ by simp only [LinearMap.add_apply,hA g,hB g,map_add],rfl⟩
  | smul a _ _ ha =>
    obtain ⟨A,hA,rfl⟩ := ha
    exact ⟨a • A,fun g z ↦ by simp only [LinearMap.smul_apply,hA g,map_smul],rfl⟩

end BUFM.Jacquet.Factors
end

end
