import BUFM.SteinbergUnits
import BUFM.PeriodFlag
import CoreBatch00191
import BUFM.SignedSource
import CoreBatch00201
import BUFM.AffineBraid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import BUFM.DeepTranslations


-- Positive.SteinbergSlopes
section



/-! # Ordered Weil slopes of a regular Steinberg parameter -/
noncomputable section
namespace BUFM.Periods
open Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] {q n : ℕ} {ν : Slope F q} {a : ℕ → F}

theorem split_steinberg (hn : 0 < n) (ha : a 0 ≠ 0)
    (hr : ∀ i, i+1 < n → a (i+1) = (q : F)*a i)
    (ht : (∑ i ∈ range n, ν.val (a i)) = (triangles n : ℚ)) :
    Split n ν a := by
  have he (i : ℕ) (hi : i < n) : a i = (q : F)^i * a 0 := by
    induction i with
    | zero => rw [pow_zero,one_mul]
    | succ i ih => rw [hr i hi,ih (by omega),pow_succ',mul_assoc]
  have hv (i : ℕ) (hi : i < n) : ν.val (a i) = i + ν.val (a 0) := by
    rw [he i hi,ν.product _ _ (pow_ne_zero i ν.residue) ha,ν.power]
  have hz : ν.val (a 0) = 0 := by
    rw [sum_congr (s₂ := range n) rfl (fun i hi ↦ hv i (mem_range.mp hi)),
      sum_add_distrib,sum_const,card_range,triangles,Nat.cast_sum] at ht
    have e : (n : ℚ) * ν.val (a 0) = 0 := by
      rw [← nsmul_eq_mul]
      exact add_left_cancel (ht.trans (add_zero _).symm)
    exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  intro i hi
  exact ⟨by rw [he i hi]; exact mul_ne_zero (pow_ne_zero i ν.residue) ha,
    by rw [hv i hi,hz,add_zero]⟩

end BUFM.Periods

end
end


-- Positive.RestrictMatching
section


/-! # Restriction of a linear representative and its pairing scalar -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

variable {G : Type w} [Group G] [TopologicalSpace G] {j : G →* Γ}
    {c : Γ} {D S : System δ ι k}

def Lift.restrict (d : Lift D S j c) {H : Type*} [Group H] [TopologicalSpace H]
    (m : H →* G) (hm : Continuous m) : Lift D S (j.comp m) c :=
  ⟨d.P,d.τ.comp m,d.b,d.cont.comp_continuous hm,fun g ↦ d.matchG (m g),d.matchC⟩


end BUFM.Dwork.Matching

end
end


-- Positive.ExtendMatching
section


/-! # Extension of the residue field after choosing the comparison component -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

variable {G : Type w} [Group G] [TopologicalSpace G] {j : G →* Γ}
    {c : Γ} {D S : System δ ι k} (f : k →+* L)

theorem twist_change (a : kˣ) (g : GL ι k) :
    GeneralLinearGroup.map f (Polar.twist a g) =
    Polar.twist (Units.map f.toMonoidHom a) (GeneralLinearGroup.map f g) := by
  apply Units.ext
  ext i j
  exact f.map_mul a.val (g.inv j i)

def System.extend (M : System δ ι k) : System δ ι L where
  ν := (Units.map f.toMonoidHom).comp M.ν
  mat g := GeneralLinearGroup.map f (M.mat g)
  one := by rw [M.one,map_one]
  mul g h := by
    rw [M.mul,map_mul,Polar.act,Polar.act]
    split
    · rfl
    rw [twist_change,MonoidHom.comp_apply]

theorem dilate_change (a : kˣ) :
    GeneralLinearGroup.map f (dilate ι a) = dilate ι (Units.map f.toMonoidHom a) := by
  change GeneralLinearGroup.map f (Polar.twist a (1 : GL ι k)) = _
  rw [twist_change,map_one]
  rfl

theorem reverse_change (g : GL ι k) :
    GeneralLinearGroup.map f (reverse g) = reverse (GeneralLinearGroup.map f g) := by
  change GeneralLinearGroup.map f (Polar.twist 1 g) = _
  rw [twist_change,map_one]
  rfl

def Lift.extend (d : Lift D S j c) {T : System δ ι L}
    (ht : ∀ g, GeneralLinearGroup.map f (S.mat g) = T.mat g) :
    Lift (D.extend f) T j c where
  P := GeneralLinearGroup.map f d.P
  τ := (Units.map f.toMonoidHom).comp d.τ
  b := Units.map f.toMonoidHom d.b
  cont := d.cont.comp (Units.map f.toMonoidHom)
  matchG g := by
    have h := congrArg (GeneralLinearGroup.map f) (d.matchG g)
    rw [map_mul,map_mul,map_inv,map_mul,dilate_change,ht] at h
    exact h
  matchC := by
    have h := congrArg (GeneralLinearGroup.map f) d.matchC
    rw [map_mul,map_mul,map_inv,map_mul,dilate_change,reverse_change,ht] at h
    exact h


end BUFM.Dwork.Matching

end
end


-- Positive.SignedPullback
section


/-! # Base change of the signed coordinates to the fundamental group -/
noncomputable section
namespace BUFM.Reduction.PairedModel.SignedSource
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {τ : G ≃* G} {B : Type v} [Group B]
    {Γ : Type w} [Group Γ]

def pull (s : SignedSource B τ) (pr : Γ →* B) : SignedSource Γ τ where
  sign := s.sign.comp pr
  part := s.part ∘ pr
  law x y := by simp only [Function.comp_apply,map_mul,s.law,MonoidHom.comp_apply]

theorem pull_sign {s : SignedSource B τ} {pr : Γ →* B}
    {x : Γ} (hx : pr x = 1) : (s.pull pr).sign x = 1 := by
  rw [pull,MonoidHom.comp_apply,hx,map_one]

theorem pull_part {s : SignedSource B τ} {pr : Γ →* B}
    {x : Γ} (hx : pr x = 1) : (s.pull pr).part x = 1 := by
  change s.part (pr x) = _
  rw [hx,s.at_one]

end BUFM.Reduction.PairedModel.SignedSource

end
end


-- Positive.WantedPullback
section



/-! # The dyadic target over the parameter line -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)


open Dwork Dwork.Matching
variable {Γ L : Type u} [Group Γ] [Field L] [NumberField L] (t : SignedSource (GK L) (D.conjugate c))
    {R : Type u} [CommRing R] [IsLocalRing R]
    (f : ResidueField U.D.D →+* ResidueField R) (pr : Γ →* GK L)
set_option synthInstance.maxHeartbeats 400000

omit [NumberField M] [NumberField L] in
theorem pulled_trivial (g : Γ) (h : pr g = 1) :
    (Y.want (t.pull pr) f).mat g = 1 := by
  apply Units.ext
  rw [Y.want_at _ _ _ (SignedSource.pull_sign h),SignedSource.pull_part h,
    map_one,map_one,Units.val_one]

omit [NumberField M] [NumberField L] in
theorem pulled_descends (g : Γ) (h : component (t.pull pr) g = 1) :
    ∃ m, ((Y.want (t.pull pr) f).mat g).val = f.mapMatrix m :=
  ⟨_,Y.want_at _ _ _ (Units.ext h)⟩

omit [NumberField M] [NumberField L] in
theorem pulled_lc [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hc : Continuous pr) (ht : Continuous t.part) (he : IsLocallyConstant t.sign) :
    IsLocallyConstant (component (t.pull pr)) ∧
    IsLocallyConstant (Y.want (t.pull pr) f).mat :=
  ⟨(he.comp_continuous hc).comp Units.val,
    Y.want_lc (t.pull pr) f (ht.comp hc) (he.comp_continuous hc)⟩

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ExtendDyadic
section



/-! # Transport of the dyadic comparison to the valuation ring used for normalization -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)


open Dwork Dwork.Matching
variable {Γ L : Type u} [Group Γ] [Field L] [NumberField L] (t : SignedSource (GK L) (D.conjugate c))
    {R : Type u} [CommRing R] [IsLocalRing R]
    (f : ResidueField U.D.D →+* ResidueField R) (pr : Γ →* GK L)
set_option synthInstance.maxHeartbeats 400000

variable {N : Type u} [Field N] {x : Γ} {a : GK N →* Γ}
    {D₀ : System (component (t.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField R)}
    {R₁ : Type u} [CommRing R₁] [IsLocalRing R₁]

def extendDyadic (d : Lift D₀ (Y.want (t.pull pr) f) a x)
    (q : ResidueField R →+* ResidueField R₁) :
    Lift (D₀.extend q) (Y.want (t.pull pr) (q.comp f)) a x := by
  refine d.extend q ?_
  intro g
  unfold want System.ofPoint
  dsimp only
  rw [GeneralLinearGroup.map_comp,MonoidHom.comp_apply]

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CenteredWeights
section


/-! # The conjugate sum and the weights of the two normalizing characters -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable (u : (ZMod m)ˣ)

theorem lower_sum (hs : ∑ i, s i = 0) (hn : ∀ i, s i ≠ 0) (ho : Odd m) :
    lowerEnd u s + lowerEnd (-u) s = (m : ℤ) - Fintype.card ι - 1 := by
  have h := carry_pair u hs hn
  obtain ⟨a,ha⟩ := ho
  unfold lowerEnd
  omega

def shift (s : ι → ZMod m) := -lowerEnd u s
def center (s : ι → ZMod m) (b : ℕ) := shift u s - b

theorem shift_sum (hs : ∑ i, s i = 0) (hn : ∀ i, s i ≠ 0) (ho : Odd m) :
    shift u s + shift (-u) s = (Fintype.card ι : ℤ) + 1 - m := by
  unfold shift
  have h := lower_sum u hs hn ho
  omega

theorem multiplier_weight (hs : ∑ i, s i = 0) (hn : ∀ i, s i ≠ 0) (ho : Odd m)
    {b : ℕ} (h : Fintype.card ι = 2*b+1) :
    center u s b + center (-u) s b + ((m:ℤ)-2) = 0 := by
  have a := shift_sum u hs hn ho
  unfold center
  omega

theorem normalized_interval (hs : ∑ i, s i = 0) (h : Function.Injective s)
    (ho : Odd m) :
    ∃ e : ι ≃ Fin (Fintype.card ι), ∀ i, hodgeAt u s i + shift u s = (e i).val := by
  obtain ⟨e,he⟩ := full_interval u hs h ho
  refine ⟨e,fun i ↦ ?_⟩
  rw [he,shift]
  ring

end BUFM.Dwork.Fermat

end
end


-- Positive.WeightDeterminant
section


/-! # The determinant of the centered system has weight zero at every embedding -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset
universe u v w
set_option maxHeartbeats 1200000

variable {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] {s : ι → ZMod m} 
open scoped Classical

variable (u : (ZMod m)ˣ) {b : ℕ}

theorem sum_centered (n : ℕ) (h : n = 2*b+1) :
    ∑ i : Fin n, ((i.val:ℤ)-b) = 0 := by
  let f : Fin n → ℤ := fun i ↦ i.val - (b:ℤ)
  have ht : ∑ i, f (Fin.revPerm i) = ∑ i, f i := Equiv.sum_comp _ f
  have he : (∑ i, f (Fin.revPerm i)) + (∑ i, f i) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    change ((i.rev.val:ℤ)-b) + (i.val-b) = 0
    rw [Fin.val_rev]
    omega
  change ∑ i, f i = 0
  omega

theorem determinant_weight (hs : ∑ i, s i = 0) (h : Function.Injective s)
    (ho : Odd m) (hr : Fintype.card ι = 2*b+1) :
    ∑ i, (hodgeAt u s i + center u s b) = 0 := by
  obtain ⟨e,he⟩ := normalized_interval u hs h ho
  simp only [center,← add_sub_assoc,he]
  exact (Equiv.sum_comp e (fun i ↦ (i.val:ℤ)-b)).trans (sum_centered _ hr)


end BUFM.Dwork.Fermat

end
end


-- Positive.AffineMonomials
section


/-! # Extended affine permutations with row valuations -/
noncomputable section
namespace BUFM.Iwahori.Alcove
open Finset Equiv
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u}

/-- The monomial matrix diag(π ^ z) P, with P the permutation matrix
whose column j has its nonzero entry in row P j. -/
@[ext] structure Element (ι : Type u) where
  z : ι → ℤ
  p : Equiv.Perm ι

instance : One (Element ι) := ⟨⟨fun _ ↦ 0,1⟩⟩
instance : Mul (Element ι) :=
  ⟨fun x y ↦ ⟨fun i ↦ x.z i + y.z (x.p⁻¹ i),x.p * y.p⟩⟩
instance : Inv (Element ι) := ⟨fun x ↦ ⟨fun i ↦ -x.z (x.p i),x.p⁻¹⟩⟩

variable (x y : Element ι) (i : ι)

@[simp] theorem z_one : (1 : Element ι).z i = 0 := rfl
@[simp] theorem p_one : (1 : Element ι).p = 1 := rfl
@[simp] theorem z_mul : (x*y).z i = x.z i + y.z (x.p⁻¹ i) := rfl
@[simp] theorem p_mul : (x*y).p = x.p*y.p := rfl
@[simp] theorem z_inv : x⁻¹.z i = -x.z (x.p i) := rfl
@[simp] theorem p_inv : x⁻¹.p = x.p⁻¹ := rfl

instance : Group (Element ι) where
  mul_assoc a b c := by ext <;> simp [mul_assoc,add_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

def translation (z : ι → ℤ) : Element ι := ⟨z,1⟩

def constant : Perm ι →* Element ι where
  toFun a := ⟨fun _ ↦ 0,a⟩
  map_one' := rfl
  map_mul' a b := by apply Element.ext <;> rfl

end BUFM.Iwahori.Alcove

end
end


-- Positive.AlcoveDepth
section


/-! # Signed changes of the Iwahori entry thresholds -/
noncomputable section
namespace BUFM.Iwahori.Alcove
open Finset Equiv
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u}

variable [LinearOrder ι] {x y : Element ι} {i j a b : ι}

def depth (i j : ι) : ℤ := if j < i then 1 else 0

def jump (x : Element ι) (i j : ι) :=
  x.z i - x.z j + depth (x.p⁻¹ i) (x.p⁻¹ j) - depth i j

theorem depth_total (h : i ≠ j) : depth i j + depth j i = 1 := by
  rcases lt_or_gt_of_ne h with h|h <;> simp [depth,h,h.le]

@[simp] theorem jump_self (x : Element ι) (i : ι) : jump x i i = 0 := by simp [jump,depth]

theorem jump_flip (x : Element ι) (i j : ι) : jump x j i = -jump x i j := by
  by_cases h : i = j
  · simp [h]
  have h₁ := depth_total h
  have h₂ := depth_total (show x.p⁻¹ i ≠ x.p⁻¹ j from x.p⁻¹.injective.ne h)
  unfold jump
  omega

@[simp] theorem jump_one (i j : ι) : jump (1 : Element ι) i j = 0 := by simp [jump]

theorem jump_comp (x y : Element ι) (i j : ι) :
    jump (x*y) i j = jump x i j + jump y (x.p⁻¹ i) (x.p⁻¹ j) := by
  simp only [jump,z_mul,p_mul,mul_inv_rev,Perm.mul_apply]
  omega

theorem jump_inv (x : Element ι) (i j : ι) :
    jump x⁻¹ (x.p⁻¹ i) (x.p⁻¹ j) = -jump x i j := by
  have h := jump_comp x x⁻¹ i j
  rw [mul_inv_cancel,jump_one] at h
  omega

theorem depth_triangle (i j k : ι) : depth i k ≤ depth i j + depth j k := by
  unfold depth
  split_ifs <;> try omega
  rename_i h₁ h₂ h₃
  exact (not_le_of_gt h₁ ((le_of_not_gt h₂).trans (le_of_not_gt h₃))).elim

theorem path (x : Element ι) {i j k : ι} (u : depth i k = depth i j + depth j k) :
    jump x i k ≤ jump x i j + jump x j k := by
  have h := depth_triangle (x.p⁻¹ i) (x.p⁻¹ j) (x.p⁻¹ k)
  unfold jump
  omega

end BUFM.Iwahori.Alcove

end
end


-- Positive.AffineLength
section



/-! # Length as a sum of nonnegative depths over ordered pairs -/
noncomputable section
namespace BUFM.Iwahori.Alcove
open Finset Equiv
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u}

variable [LinearOrder ι] {x y : Element ι} {i j a b : ι}

variable [Fintype ι]

def cost (x : Element ι) (t : ι × ι) := (jump x t.1 t.2).toNat

def len (x : Element ι) := ∑ t, cost x t

@[simp] theorem len_one : len (1 : Element ι) = 0 := by simp [len,cost]

theorem subtract (x y : Element ι) :
    len (x⁻¹*y) = ∑ t : ι × ι, (jump y t.1 t.2 - jump x t.1 t.2).toNat := by
  rw [len,← Equiv.sum_comp (x.p⁻¹.prodCongr x.p⁻¹)]
  apply Finset.sum_congr rfl
  intro t _
  change (jump (x⁻¹*y) (x.p⁻¹ t.1) (x.p⁻¹ t.2)).toNat = _
  rw [jump_comp,jump_inv,p_inv,inv_inv,Perm.apply_inv_self,Perm.apply_inv_self]
  simp only [sub_eq_add_neg,add_comm]

theorem len_inv (x : Element ι) : len x⁻¹ = len x := by
  rw [← mul_one x⁻¹,subtract,len,← Equiv.sum_comp (Equiv.prodComm ι ι) (cost x)]
  apply Finset.sum_congr rfl
  intro t _
  change _ = (jump x t.2 t.1).toNat
  rw [jump_one,zero_sub,jump_flip x t.1 t.2]

theorem len_triangle (x y : Element ι) : len (x*y) ≤ len x + len y := by
  rw [len,len,len,← Equiv.sum_comp ((x.p⁻¹).prodCongr x.p⁻¹) (cost y),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  change (jump (x*y) t.1 t.2).toNat ≤ (jump x t.1 t.2).toNat +
    (jump y (x.p⁻¹ t.1) (x.p⁻¹ t.2)).toNat
  rw [jump_comp]
  omega

theorem len_zero (hx : len x = 0) (y : Element ι) : len (x*y) = len y := by
  have h := len_triangle x y
  have k := len_triangle x⁻¹ (x*y)
  rw [inv_mul_cancel_left,len_inv] at k
  omega

theorem positive (hx : len x ≠ 0) : ∃ i j, 0 < jump x i j := by
  by_contra! h
  apply hx
  exact Finset.sum_eq_zero fun t _ ↦ Int.toNat_eq_zero.mpr (h _ _)

end BUFM.Iwahori.Alcove

end
end


-- Positive.SimpleWall
section


/-! # Adjacent rows, including the wall across the last and first rows -/
noncomputable section
namespace BUFM.Iwahori.Alcove
open Finset Equiv
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u}

variable [LinearOrder ι] {x y : Element ι} {i j a b : ι}

def Edge (i j : ι) : Prop :=
  (i < j ∧ ∀ k, i < k → k < j → False) ∨
  (j < i ∧ (∀ k, k ≤ i) ∧ ∀ k, j ≤ k)

theorem Edge.ne (h : Edge i j) : i ≠ j := by
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · exact h.ne
  · exact h.ne'

theorem Edge.outside (h : Edge i j) (ha : a ≠ i) (_hb : a ≠ j) :
    depth j a + depth i j = depth i a := by
  rcases h with ⟨h,h'⟩|⟨h,hi,hj⟩
  · rcases lt_or_gt_of_ne ha with l|l
    · simp [depth,l,l.trans h,h.le]
    have t := le_of_not_gt (h' a l)
    simp [depth,not_lt_of_ge h.le,not_lt_of_ge t,not_lt_of_ge l.le]
  · have hk := lt_of_le_of_ne (hi a) ha
    simp [depth,h,hk,not_lt_of_ge (hj a)]

def reflect (i j : ι) : Element ι :=
  ⟨fun k ↦ if k = i then depth i j else if k = j then -depth i j else 0, swap i j⟩

theorem twice (i j : ι) : reflect i j * reflect i j = 1 := by
  by_cases h : i = j
  · subst j
    ext <;> simp [reflect,depth]
  apply Element.ext
  · funext k
    by_cases hi : k = i
    · subst k
      simp [reflect,Ne.symm h]
    by_cases hj : k = j
    · subst k
      simp [reflect,Ne.symm h]
    simp [reflect,hi,hj,swap_apply_of_ne_of_ne hi hj]
  · exact swap_mul_self _ _

theorem reflect_inv (i j : ι) : (reflect i j)⁻¹ = reflect i j :=
  inv_eq_of_mul_eq_one_right (twice _ _)

theorem jump_wall (h : i ≠ j) : jump (reflect i j) i j = 1 := by
  have t := depth_total h
  simp [jump,reflect,swap_inv,swap_apply_left,swap_apply_right,h.symm]
  omega

theorem Edge.off_left (h : Edge i j) (ha : a ≠ i) (hb : a ≠ j) :
    jump (reflect i j) i a = 0 := by
  have t := h.outside ha hb
  simp [jump,reflect,swap_inv,swap_apply_left,swap_apply_of_ne_of_ne ha hb,
    ha,hb]
  omega

theorem Edge.off_right (h : Edge i j) (ha : a ≠ i) (hb : a ≠ j) :
    jump (reflect i j) j a = 0 := by
  have t := h.outside ha hb
  simp [jump,reflect,swap_inv,swap_apply_right,swap_apply_of_ne_of_ne ha hb,
    h.ne.symm,ha,hb]
  omega

theorem Edge.off (h : Edge i j) (hab : (a,b) ≠ (i,j)) (hba : (a,b) ≠ (j,i)) :
    jump (reflect i j) a b = 0 := by
  by_cases e : a = b
  · exact e ▸ jump_self _ _
  by_cases ai : a = i
  · subst a
    exact h.off_left (Ne.symm e) (fun t ↦ hab (by rw [t]))
  by_cases aj : a = j
  · subst a
    exact h.off_right (fun t ↦ hba (by rw [t])) (Ne.symm e)
  by_cases bi : b = i
  · subst b
    rw [jump_flip _ i a,h.off_left ai aj,neg_zero]
  by_cases bj : b = j
  · subst b
    rw [jump_flip _ j a,h.off_right ai aj,neg_zero]
  simp [jump,reflect,ai,aj,bi,bj,swap_apply_of_ne_of_ne ai aj,swap_apply_of_ne_of_ne bi bj]

end BUFM.Iwahori.Alcove

end
end


-- Positive.LengthStep
section



/-! # The two possible length changes at a simple wall -/
noncomputable section
namespace BUFM.Iwahori.Alcove
open Finset Equiv
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u}

variable [LinearOrder ι] {x y : Element ι} {i j a b : ι}

variable [Fintype ι]

theorem split_pair (h : i ≠ j) (f : ι × ι → ℕ) :
    ∑ t, f t = f (i,j) + f (j,i) +
      ∑ t ∈ (univ.erase (i,j)).erase (j,i), f t := by
  have a := sum_erase_add univ f (mem_univ (i,j))
  have b := sum_erase_add (univ.erase (i,j)) f
    (show (j,i) ∈ univ.erase (i,j) by simp [h])
  omega

theorem Edge.length (h : Edge i j) : len (reflect i j) = 1 := by
  rw [len,split_pair h.ne]
  have e : ∑ t ∈ (univ.erase (i,j)).erase (j,i), cost (reflect i j) t = 0 := by
    apply sum_eq_zero
    rintro ⟨a,b⟩ ht
    obtain ⟨ha,hb,_⟩ := (show (a,b) ≠ (j,i) ∧ (a,b) ≠ (i,j) ∧ (a,b) ∈ univ by
      simpa only [mem_erase] using ht)
    unfold cost
    rw [h.off hb ha]
    rfl
  rw [e]
  simp only [cost,jump_flip (reflect i j) i j,jump_wall h.ne]
  decide

theorem Edge.change (h : Edge i j) (y : Element ι) :
    (0 < jump y i j → len y = 1 + len (reflect i j*y)) ∧
    (jump y i j ≤ 0 → len (reflect i j*y) = 1 + len y) := by
  have e : len (reflect i j*y) =
      ∑ t : ι × ι, (jump y t.1 t.2 - jump (reflect i j) t.1 t.2).toNat := by
    simpa only [reflect_inv] using subtract (reflect i j) y
  rw [e,len,split_pair h.ne,split_pair h.ne (fun t ↦
    (jump y t.1 t.2 - jump (reflect i j) t.1 t.2).toNat)]
  have f : (∑ t ∈ (univ.erase (i,j)).erase (j,i),
      (jump y t.1 t.2 - jump (reflect i j) t.1 t.2).toNat) =
        ∑ t ∈ (univ.erase (i,j)).erase (j,i), cost y t := by
    apply sum_congr rfl
    rintro ⟨a,b⟩ ht
    simp only [mem_erase] at ht
    rw [h.off ht.2.1 ht.1,sub_zero]
    rfl
  rw [f]
  simp only [cost,jump_flip y i j,jump_flip (reflect i j) i j,jump_wall h.ne]
  omega

theorem Edge.step (h : Edge i j) (y : Element ι) :
    len (reflect i j*y) = 1 + len y ∨ len y = 1 + len (reflect i j*y) := by
  rcases le_or_gt (jump y i j) 0 with a|a
  · exact .inl ((h.change y).2 a)
  · exact .inr ((h.change y).1 a)

end BUFM.Iwahori.Alcove

end
end


-- Positive.LengthDescent
section


/-! # Every positive length element has a simple left descent -/
noncomputable section
namespace BUFM.Iwahori.Alcove
open Finset Equiv
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u}

variable [LinearOrder ι] {x y : Element ι} {i j a b : ι}

variable [Fintype ι]

theorem ascending (h : ∀ i j, Edge i j → jump x i j ≤ 0) (l : i ≤ j) :
    jump x i j ≤ 0 := by
  by_contra! t
  have lt : i < j := lt_of_le_of_ne l (fun e ↦ by subst j; simp at t)
  let T := univ.filter fun z ↦ i < z ∧ 0 < jump x i z
  obtain ⟨z,hz,mz⟩ := T.exists_min_image id ⟨j,mem_filter.mpr ⟨mem_univ _,lt,t⟩⟩
  obtain ⟨_,iz,pz⟩ := mem_filter.mp hz
  obtain ⟨k,hk,mk⟩ := (univ.filter (· < z)).exists_max_image id
    ⟨i,mem_filter.mpr ⟨mem_univ _,iz⟩⟩
  have kz := (mem_filter.mp hk).2
  have ik : i ≤ k := mk i (mem_filter.mpr ⟨mem_univ _,iz⟩)
  have e : Edge k z := Or.inl ⟨kz,fun a ka az ↦ not_le_of_gt ka
    (mk a (mem_filter.mpr ⟨mem_univ _,az⟩))⟩
  have u : jump x i k ≤ 0 := by
    rcases ik.eq_or_lt with rfl|ik
    · simp
    exact le_of_not_gt (fun s ↦ not_le_of_gt kz (mz k
      (mem_filter.mpr ⟨mem_univ _,ik,s⟩)))
  have v := h k z e
  have w := path x (i:=i) (j:=k) (k:=z)
    (by simp [depth,not_lt_of_ge ik,not_lt_of_ge iz.le,not_lt_of_ge kz.le])
  omega

theorem descending (h : ∀ i j, Edge i j → jump x i j ≤ 0) (l : j < i) :
    jump x i j ≤ 0 := by
  obtain ⟨a,_,ma⟩ := (univ : Finset ι).exists_max_image id ⟨i,mem_univ _⟩
  obtain ⟨b,_,mb⟩ := (univ : Finset ι).exists_min_image id ⟨i,mem_univ _⟩
  have hi : ∀ k, k ≤ a := fun k ↦ ma k (mem_univ _)
  have hj : ∀ k, b ≤ k := fun k ↦ mb k (mem_univ _)
  have ja := lt_of_lt_of_le l (hi i)
  have ba := lt_of_le_of_lt (hj j) ja
  have u := ascending h (hi i)
  have v := ascending h (hj j)
  have w := h a b (.inr ⟨ba,hi,hj⟩)
  have t := path x (i:=i) (j:=a) (k:=j) (by simp [depth,l,not_lt_of_ge (hi i),ja])
  have s := path x (i:=a) (j:=b) (k:=j) (by simp [depth,ja,ba,not_lt_of_ge (hj j)])
  omega

theorem descent (hx : len x ≠ 0) : ∃ i j, Edge i j ∧ 0 < jump x i j := by
  obtain ⟨i,j,t⟩ := positive hx
  by_contra! h
  rcases le_or_gt i j with a|a
  · exact not_le_of_gt t (ascending h a)
  · exact not_le_of_gt t (descending h a)

def length (ι : Type u) [LinearOrder ι] [Fintype ι] : Length (Element ι) where
  len := len
  simple := {s | ∃ i j, Edge i j ∧ s = reflect i j}
  inv := len_inv
  zero := len_zero
  right := by rintro _ ⟨i,j,_,rfl⟩; exact twice i j
  one := by rintro _ ⟨i,j,h,rfl⟩; exact h.length
  step := by rintro _ ⟨i,j,h,rfl⟩; exact h.step
  lower x hx := by
    obtain ⟨i,j,h,t⟩ := descent hx
    exact ⟨_,⟨i,j,h,rfl⟩,(h.change x).1 t⟩

end BUFM.Iwahori.Alcove

end
end


-- Positive.ProductAlcove
section


/-! # The product length at a finite set of auxiliary places -/
noncomputable section
namespace BUFM.Iwahori.Alcove
open Finset Equiv
universe u v w
set_option maxHeartbeats 150000

variable {ι : Type u}

variable [LinearOrder ι] {x y : Element ι} {i j a b : ι}

variable [Fintype ι]

variable {J : Type u} [DecidableEq J] [Fintype J] {X Y : J → Element ι}

def total (X : J → Element ι) := ∑ k, len (X k)

theorem total_single (k : J) (x : Element ι) :
    total (Pi.mulSingle k x : J → Element ι) = len x := by
  rw [total,sum_eq_single k]
  · rw [Pi.mulSingle_eq_same]
  · intro a _ h
    rw [Pi.mulSingle_eq_of_ne h,len_one]
  · simp

theorem single_add (k : J) (x : Element ι) (Y : J → Element ι) :
    total (Pi.mulSingle k x * Y) = len (x * Y k) + ∑ a ∈ univ.erase k, len (Y a) := by
  rw [total,← sum_erase_add _ _ (mem_univ k),add_comm]
  congr 1
  · rw [Pi.mul_apply,Pi.mulSingle_eq_same]
  apply sum_congr rfl
  intro a ha
  rw [Pi.mul_apply,Pi.mulSingle_eq_of_ne (mem_erase.mp ha).1,one_mul]

theorem single_lower (k : J) (x : Element ι) (Y : J → Element ι)
    (h : len (Y k) = 1 + len (x*Y k)) : total Y = 1 + total (Pi.mulSingle k x * Y) := by
  rw [single_add,total,← sum_erase_add _ _ (mem_univ k)]
  omega

def product (J ι : Type u) [DecidableEq J] [Fintype J] [LinearOrder ι] [Fintype ι] :
    Length (J → Element ι) where
  len := total
  simple := {s | ∃ (k : J) (i j : ι), Edge i j ∧ s = Pi.mulSingle k (reflect i j)}
  inv X := by simp [total,len_inv]
  zero := by
    intro X h Y
    have a := (sum_eq_zero_iff_of_nonneg (f:=fun k ↦ len (X k))
      (s:=univ) (fun _ _ ↦ Nat.zero_le _)).mp h
    exact sum_congr rfl fun k hk ↦ len_zero (a k hk) _
  right := by
    rintro _ ⟨k,i,j,_,rfl⟩
    rw [← Pi.mulSingle_mul,twice,Pi.mulSingle_one]
  one := by
    rintro _ ⟨k,i,j,h,rfl⟩
    rw [total_single,h.length]
  step := by
    rintro _ ⟨k,i,j,h,rfl⟩ Y
    rcases h.step (Y k) with hz|hz
    · left
      rw [single_add,total,← sum_erase_add _ _ (mem_univ k)]
      omega
    · exact .inr (single_lower _ _ _ hz)
  lower := by
    intro X h
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero (s:=univ) (f:=fun k ↦ len (X k)) h
    obtain ⟨i,j,e,t⟩ := descent hk
    exact ⟨_,⟨k,i,j,e,rfl⟩,single_lower k _ X ((e.change _).1 t)⟩

omit [DecidableEq J] in
theorem component_add (h : total (X*Y) = total X + total Y) (k : J) :
    len (X k * Y k) = len (X k) + len (Y k) := by
  unfold total at h
  rw [← sum_add_distrib] at h
  exact (sum_eq_sum_iff_of_le (s:=univ) (fun a _ ↦ len_triangle (X a) (Y a))).mp h k
    (mem_univ _)

def degree (q : J → ℕ) (X : J → Element ι) := ∏ k, q k ^ len (X k)

omit [DecidableEq J] in
theorem degree_mul (q : J → ℕ) (h : total (X*Y) = total X + total Y) :
    degree q (X*Y) = degree q X * degree q Y := by
  simp [degree,component_add h,pow_add,prod_mul_distrib]

end BUFM.Iwahori.Alcove

end
end


-- Positive.DominantCoordinates
section



/-! # Explicit positive translations and their normalizing powers -/
noncomputable section
namespace BUFM.Iwahori.Alcove
open Finset Equiv
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u}

variable [LinearOrder ι] {x y : Element ι} {i j a b : ι}

variable [Fintype ι]

variable {J : Type u} [DecidableEq J] [Fintype J] {X Y : J → Element ι}

omit [Fintype ι] in
theorem jump_translation (z : ι → ℤ) (i j : ι) :
    jump (translation z) i j = z i - z j := by
  simp [jump,translation]

theorem dominant {z d : ι → ℤ} (hz : Antitone z) (hd : Antitone d) :
    len (translation z * translation d) = len (translation z) + len (translation d) := by
  rw [len,len,len,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [cost,jump_comp,jump_translation,show (translation z).p = 1 from rfl,
    inv_one,Perm.one_apply]
  rcases le_total i j with h|h
  · have a := hz h
    have b := hd h
    omega
  · have a := hz h
    have b := hd h
    omega

def initial (i : ι) (b : Bool) (a : ι) : Prop := if b then a ≤ i else a < i

instance (i : ι) (b : Bool) (a : ι) : Decidable (initial i b a) := by
  unfold initial
  split <;> infer_instance

def rows (r : J × ι) (b : Bool) (k : J) (a : ι) : ℤ :=
  if k = r.1 ∧ initial r.2 b a then 1 else 0

omit [Fintype ι] [Fintype J] in
theorem rows_antitone (r : J × ι) (b : Bool) (k : J) : Antitone (rows r b k) := by
  intro a c h
  unfold rows
  split
  · rename_i u
    rw [if_pos (show k = r.1 ∧ initial r.2 b a from ⟨u.1,by
      have t := u.2
      cases b <;> simp [initial] at *
      · exact lt_of_le_of_lt h t
      · exact h.trans t⟩)]
  · split <;> decide

def chain (r : J × ι) (b : Bool) (k : J) := translation (rows r b k)

theorem chain_add (r : J × ι) (b : Bool) (s : J × ι) (d : Bool) :
    total (chain r b * chain s d) = total (chain r b) + total (chain s d) := by
  rw [total,total,total,← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ dominant (rows_antitone _ _ _) (rows_antitone _ _ _)

omit [Fintype ι] [Fintype J] in
theorem chain_commute (r : J × ι) (b : Bool) (s : J × ι) (d : Bool) :
    Commute (chain r b) (chain s d) := by
  change chain r b * chain s d = _
  ext <;> simp [chain,translation,add_comm]

def exponent (i : ι) (b : Bool) :=
  let m := (univ.filter (initial i b)).card
  m * (m-1) / 2

structure Parameters (J O : Type u) [CommRing O] (p j : ℕ) where
  q : J → ℕ
  pos : ∀ k, 0 < q k
  deep : ∀ k, p^(3*j) ∣ q k - 1
  twist : J → Oˣ

def Parameters.coweights {O : Type u} [CommRing O] {p j : ℕ}
    (D : Parameters J O p j) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    Coweights p j (product J ι) (J × ι) O where
  c := chain
  add_len := chain_add
  commute := chain_commute
  q i := D.q i.1
  pos i := D.pos i.1
  deep i := D.deep i.1
  power i := exponent i.2
  twist i := D.twist i.1

end BUFM.Iwahori.Alcove

end
end
