import CoreBatch00227
import BUFM.IntegralModel
import CoreBatch00121
import CoreBatch00178
import Mathlib.Tactic.Ring


-- Positive.AlcoveCoordinates
section



/-! # Weyl conjugation of the inverse coordinate translations -/
noncomputable section
namespace BUFM.Iwahori.Alcove
open Finset Equiv
universe u v w
set_option maxHeartbeats 1200000

variable {ι : Type u}

open Diagonal Patch
variable {J : Type u} {m : ℕ}

def embed : WeylGroup J ι →* (J → Element ι) where
  toFun h k := constant (h k)
  map_one' := rfl
  map_mul' h g := funext fun k ↦ map_mul constant (h k) (g k)

def onRows (X : J → Element ι) : Perm (J × ι) where
  toFun i := (i.1,(X i.1).p i.2)
  invFun i := (i.1,(X i.1).p⁻¹ i.2)
  left_inv i := by simp
  right_inv i := by simp

def onUnits (X : J → Element ι) : Perm (GroupOf (J × ι) m) where
  toFun := permute (onRows X)
  invFun := permute (onRows X).symm
  left_inv g := by funext a; simp [permute]
  right_inv g := by funext a; simp [permute]

variable [DecidableEq J] [LinearOrder ι]

theorem trivial_onUnits (r : J × ι) (b : Bool) :
    onUnits (m:=m) (chain r b) = Equiv.refl _ := by
  ext g i
  rfl

theorem rows_diff (r : J × ι) (k : J) (i : ι) :
    (((chain r true)⁻¹ * chain r false : J → Element ι) k).z i =
      if (k,i) = r then -1 else 0 := by
  rcases r with ⟨a,b⟩
  by_cases h : k = a
  · subst k
    rcases lt_trichotomy i b with l|rfl|l
    · simp [chain,translation,rows,initial,l,l.le,l.ne]
    · simp [chain,translation,rows,initial]
    · simp [chain,translation,rows,initial,not_le_of_gt l,not_lt_of_ge l.le,l.ne']
  · simp [chain,translation,rows,h]

theorem coordinate (h : WeylGroup J ι) (r : J × ι) :
    embed h * ((chain r true)⁻¹ * chain r false) =
      ((chain (onRows (embed h) r) true)⁻¹ * chain (onRows (embed h) r) false) * embed h := by
  funext k
  apply Element.ext
  · funext i
    let a := (chain r true)⁻¹ * chain r false
    let b := (chain (onRows (embed h) r) true)⁻¹ * chain (onRows (embed h) r) false
    change (embed h k * a k).z i = (b k * embed h k).z i
    rw [z_mul (embed h k) (a k),z_mul (b k) (embed h k)]
    dsimp only [a,b]
    rw [rows_diff, rows_diff]
    have e : ((k,(embed h k).p⁻¹ i) = r) ↔ (k,i) = onRows (embed h) r :=
      by
        change (onRows (embed h)).symm (k,i) = r ↔ _
        exact Equiv.symm_apply_eq _
    simp only [e,show ∀ j, (embed h k).z j = 0 from fun _ ↦ rfl,zero_add,add_zero]
  · simp [chain,translation]

end BUFM.Iwahori.Alcove

end
end


-- Positive.WallDegree
section



/-! # Indices at length zero and at the simple walls -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000


open Iwahori Iwahori.Alcove Diagonal Patch
variable {G J ι O : Type u} [Group G] [LinearOrder ι] [Fintype ι] [DecidableEq J]
    [Fintype J] [CommRing O] {p j : ℕ}
    {U : Subgroup G} {χ : U →* GroupOf (J × ι) (p^(2*j))}
    {m : (J → Element ι) →* G} {P : Parameters J O p j}
    {X Y : J → Element ι}


namespace Panel

omit [DecidableEq J] in
theorem begin_index (q : J → ℕ) (hx : total X = 0)
    (hz : ∀ a : U, ∃ b : U, a.val*m X = m X*b.val) :
    ∃ (I : Type u) (_ : Fintype I), Fintype.card I = degree q X ∧
      Nonempty (OrdinaryReps U (m X) I) := by
  refine ⟨PUnit,inferInstance,?_,⟨⟨fun _ ↦ 1,?_,fun _ _ _ _ ↦ Subsingleton.elim _ _⟩⟩⟩
  · have h := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
      (f:=fun k ↦ len (X k)) (fun _ _ ↦ Nat.zero_le _)).mp hx
    simp [degree,fun k ↦ h k (Finset.mem_univ k)]
  · intro a
    obtain ⟨b,hb⟩ := hz a
    exact ⟨PUnit.unit,b,by simpa only [Subgroup.coe_one,one_mul] using hb⟩

theorem simple_index (q : J → ℕ) (k : J) {a b : ι} (h : Edge a b) :
    degree q (Pi.mulSingle k (reflect a b)) = q k := by
  rw [degree,Finset.prod_eq_single k]
  · rw [Pi.mulSingle_eq_same,h.length,pow_one]
  · intro c _ hc
    rw [Pi.mulSingle_eq_of_ne hc,len_one,pow_zero]
  · simp

theorem simple_up (k : J) {a b : ι} (h : Edge a b)
    (u : total (Pi.mulSingle k (reflect a b) * X) = 1 + total X) :
    jump (X k) a b ≤ 0 := by
  by_contra! t
  have f := single_lower k _ X ((h.change (X k)).1 t)
  omega

omit [DecidableEq J] in
theorem advance_index {q : J → ℕ} (e : total (Y*X) = total Y + total X)
    (w : Y*Y = 1) (h : OrdinaryReps.Cross U (m Y) (m X))
    {I : Type u} [Fintype I] (R : OrdinaryReps U (m Y) I) (hi : R.Inside (m X))
    (hc : Fintype.card I = degree q Y)
    (u : ∃ (T : Type u) (_ : Fintype T), Fintype.card T = degree q X ∧
      Nonempty (OrdinaryReps U (m X) T)) :
    ∃ (T : Type u) (_ : Fintype T), Fintype.card T = degree q (Y*X) ∧
      Nonempty (OrdinaryReps U (m (Y*X)) T) := by
  obtain ⟨T,hT,t,⟨B⟩⟩ := u
  refine ⟨I × T,inferInstance,?_,?_⟩
  · rw [Fintype.card_prod,hc,t,degree_mul _ e]
  · rw [map_mul]
    exact R.compose_on_ascent B (by rw [← map_mul,w,map_one]) hi h

end Panel

end BUFM.Control

end
end


-- Positive.PanelCharts
section



/-! # Data on the simple rank-one subgroups -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000


open Iwahori Iwahori.Alcove Diagonal Patch
variable {G J ι O : Type u} [Group G] [LinearOrder ι] [Fintype ι] [DecidableEq J]
    [Fintype J] [CommRing O] {p j : ℕ}
    {U : Subgroup G} {χ : U →* GroupOf (J × ι) (p^(2*j))}
    {m : (J → Element ι) →* G} {P : Parameters J O p j}
    {X Y : J → Element ι}


namespace Panel
variable {k : J} {a b : ι}
abbrev wall (k : J) (a b : ι) : J → Element ι := Pi.mulSingle k (reflect a b)

inductive Chart (P : Parameters J O p j) (χ : U →* GroupOf (J × ι) (p^(2*j)))
    (m : (J → Element ι) →* G) (k : J) (a b : ι) : Prop
  | localBlock {R K D : Type u} [CommRing R] [Field K] [Fintype K] [DecidableEq K]
      [Group D] [Fintype D] {δ : Kˣ →* D} {pair : D → D → GroupOf (J × ι) (p^(2*j))}
      {S : Common χ (m (wall k a b)) (Option Kˣ)} (H : SimpleCoordinates R S δ pair)
      (card : Fintype.card K = P.q k) (hd : Nat.card D = p^(2*j)) (onto : Function.Surjective δ)
      (inside : ∀ X : J → Element ι, jump (X k) a b ≤ 0 →
        ∀ y, ∃ v : U, (S.c y).val*m X = m X*v.val)

structure Atlas (P : Parameters J O p j) (χ : U →* GroupOf (J × ι) (p^(2*j)))
    (m : (J → Element ι) →* G) : Prop where
  normal : ∀ X (u v : U), u.val*m X = m X*v.val → χ u = onUnits X (χ v)
  fix : ∀ X d, ∃ u v : U, u.val*m X = m X*v.val ∧ χ u = d
  zero : ∀ X, total X = 0 → ∀ u : U, ∃ v : U, u.val*m X = m X*v.val
  cross : ∀ k a b, Edge a b → ∀ X : J → Element ι, jump (X k) a b ≤ 0 →
    OrdinaryReps.Cross U (m (wall k a b)) (m X)
  chart : ∀ k a b, Edge a b → Chart P χ m k a b

theorem Atlas.onto (H : Atlas P χ m) : Function.Surjective χ := by
  intro d
  obtain ⟨u,_,_,h⟩ := H.fix 1 d
  exact ⟨_,h⟩

theorem Chart.index (h : Chart P χ m k a b) (e : Edge a b) (t : jump (X k) a b ≤ 0) :
    ∃ (I : Type u) (_ : Fintype I) (R : OrdinaryReps U (m (wall k a b)) I),
      R.Inside (m X) ∧ Fintype.card I = degree P.q (wall k a b) := by
  cases h with
  | @localBlock R K D _ _ _ _ _ _ δ pair S H card hd onto inside =>
    refine ⟨Option Kˣ,inferInstance,⟨S.c,S.cover,S.unique⟩,inside _ t,?_⟩
    rw [wall,simple_index _ _ e,Fintype.card_option,Fintype.card_units,← card,
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr inferInstance)]

end Panel
end BUFM.Control

end
end


-- Positive.PanelCosets
section


/-! # Recovering all monomial degrees and the operator on the diagonal kernel -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 180000


open Iwahori Iwahori.Alcove Diagonal Patch
variable {G J ι O : Type u} [Group G] [LinearOrder ι] [Fintype ι] [DecidableEq J]
    [Fintype J] [CommRing O] {p j : ℕ}
    {U : Subgroup G} {χ : U →* GroupOf (J × ι) (p^(2*j))}
    {m : (J → Element ι) →* G} {P : Parameters J O p j}
    {X Y : J → Element ι}


namespace Panel
variable {k : J} {a b : ι}
variable {M Z : Type u} [MulAction G M] [MulAction (GroupOf (J × ι) (p^(2*j))) Z]
    {L : Adeles.Level M Z} {A : Module.End O (Z → O)}

theorem Atlas.count (H : Atlas P χ m) (X : J → Element ι) :
    ∃ (I : Type u) (_ : Fintype I), Fintype.card I = degree P.q X ∧
      Nonempty (OrdinaryReps U (m X) I) := by
  induction X using WellFounded.induction (measure (total (ι:=ι) (J:=J))).wf with
  | h X ih =>
    by_cases h : total X = 0
    · exact begin_index _ h (H.zero X h)
    obtain ⟨s,hs,hx⟩ := (product J ι).lower X h
    have hh := (product J ι).right hs
    have hi := (product J ι).one hs
    change total s = 1 at hi
    change total X = 1 + total (s*X) at hx
    have hlt : total (s*X) < total X := by omega
    have he : s*(s*X) = X := by rw [← mul_assoc,hh,one_mul]
    have hu : total (s*(s*X)) = 1 + total (s*X) := by rw [he,hx]
    have ht := ih (s*X) hlt
    have hq : total (s*(s*X)) = total s + total (s*X) := by rw [hi,hu]
    obtain ⟨k,a,b,e,rfl⟩ := hs
    have t := simple_up k (X:=wall k a b * X) e hu
    obtain ⟨I,i,R,r,hc⟩ := (H.chart k a b e).index e t
    have hi' := advance_index hq hh (H.cross k a b e _ t) R r hc ht
    rwa [he] at hi'

omit [MulAction (GroupOf (J × ι) (p^(2*j))) Z] in
theorem Atlas.exists_op (H : Atlas P χ m) (hk : Adeles.Kernel L χ)
    (X : J → Element ι) :
    ∃ A : Module.End O (Z → O), OnCoset χ L.π (m X) (degree P.q X) (onUnits X) A := by
  obtain ⟨I,i,h,⟨R⟩⟩ := H.count X
  rw [← h]
  exact Common.from_ordinary hk R _ (H.normal X) (H.fix X)

def Atlas.op (H : Atlas P χ m) (hk : Adeles.Kernel L χ)
    (X : J → Element ι) : Module.End O (Z → O) :=
  Classical.choose (H.exists_op hk X)

def Atlas.action (H : Atlas P χ m) (hk : Adeles.Kernel L χ)
    (ha : ∀ u : U, ∀ z, L.π (u.val⁻¹ • z) = χ u • L.π z) :
    IwahoriAction χ L.π m (product J ι) (H.op hk) where
  onto := L.onto
  quotient := H.onto
  action := ha
  σ := onUnits
  degree := degree P.q
  unit := by simp [degree]
  multiply _ _ := degree_mul _
  reps X := Classical.choose_spec (H.exists_op hk X)

end Panel
end BUFM.Control

end
end


-- Positive.PanelCoordinates
section


/-! # The monomial and Weyl data from the panel charts -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000


open Iwahori Iwahori.Alcove Diagonal Patch
variable {G J ι O : Type u} [Group G] [LinearOrder ι] [Fintype ι] [DecidableEq J]
    [Fintype J] [CommRing O] {p j : ℕ}
    {U : Subgroup G} {χ : U →* GroupOf (J × ι) (p^(2*j))}
    {m : (J → Element ι) →* G} {P : Parameters J O p j}
    {X Y : J → Element ι}


namespace Panel
variable {k : J} {a b : ι}
variable {M Z : Type u} [MulAction G M] [MulAction (GroupOf (J × ι) (p^(2*j))) Z]
    {L : Adeles.Level M Z} {A : Module.End O (Z → O)}

omit [MulAction (GroupOf (J × ι) (p^(2*j))) Z] [Fintype ι] [Fintype J] in
theorem Chart.root (h : Chart P χ m k a b) (hk : Adeles.Kernel L χ)
    {r : ℕ} {σ} (hf : OnCoset χ L.π (m (wall k a b)) r σ A) :
    RootData p j χ L.π (m (wall k a b)) A := by
  cases h with
  | @localBlock R K D _ _ _ _ _ _ δ pair S H card hd onto inside =>
    obtain ⟨_,_,T,_,_,hT⟩ := hf
    exact .coord H hd (by rw [Nat.card_eq_fintype_card,card]; exact P.deep k)
      onto (hT.replace hk S)

theorem Atlas.coordinates (H : Atlas P χ m) (hk : Adeles.Kernel L χ)
    (ha : ∀ u : U, ∀ z, L.π (u.val⁻¹ • z) = χ u • L.π z) :
    WeylCoordinates (H.action hk ha) (P.coweights ι) embed Prod.fst where
  roots := by
    rintro _ ⟨k,a,b,h,rfl⟩
    exact (H.chart k a b h).root hk ((H.action hk ha).reps _)
  translates := trivial_onUnits
  permutes h := ⟨onRows (embed h),fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,coordinate h⟩

end Panel
end BUFM.Control

end
end


-- Positive.PanelLocalField
section


/-! # Integrality, units and residue at a split auxiliary place -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

/-- Only the uniformizer and residue properties are needed. -/
structure Place where
  F : Type u
  [field : Field F]
  O : Subring F
  π : F
  nonzero : π ≠ 0
  integral : π ∈ O
  K : Type u
  [residue : Field K]
  [fin : Fintype K]
  red : O →+* K
  onto : Function.Surjective red
  unit : ∀ r, red r ≠ 0 → IsUnit r
  kernel : ∀ r : O, red r = 0 ↔ ∃ a : O, r.val = π * a.val

attribute [instance] Place.field Place.residue Place.fin

namespace Place
variable {P : Place.{u}} {d e : ℤ} {x y : P.F}

def layer (P : Place.{u}) (d : ℤ) (x : P.F) : Prop := ∃ a : P.O, x = P.π ^ d * a.val
def unitEntry (P : Place.{u}) (x : P.F) : Prop := ∃ a : P.Oˣ, x = a.val.val

theorem layer_zero (P : Place.{u}) (d : ℤ) : P.layer d 0 :=
  ⟨0,by simp⟩

theorem layer_mono (h : d ≤ e) (he : P.layer e x) : P.layer d x := by
  obtain ⟨a,rfl⟩ := he
  have g : P.π^(e-d) ∈ P.O := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr h),zpow_natCast]
    exact P.O.pow_mem P.integral _
  refine ⟨⟨_,P.O.mul_mem g a.prop⟩,?_⟩
  change P.π ^ e * a.val = P.π^d * (P.π^(e-d)*a.val)
  rw [← mul_assoc,← zpow_add₀ P.nonzero,add_sub_cancel]

theorem layer_scale (P : Place.{u}) (d e : ℤ) (x : P.F) :
    P.layer (d+e) (P.π^d*x) ↔ P.layer e x := by
  simp only [layer,zpow_add₀ P.nonzero,mul_assoc,
    mul_right_inj' (zpow_ne_zero d P.nonzero)]

theorem layer_plain (P : Place.{u}) (x : P.F) : P.layer 0 x ↔ x ∈ P.O := by
  simp [layer]

theorem unit_layer (h : P.unitEntry x) : P.layer 0 x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u.val,by simp⟩

theorem layer_succ (P : Place.{u}) (d : ℤ) (z : P.O) :
    P.layer (d+1) (P.π^d*z.val) ↔ P.red z = 0 := by
  rw [layer_scale,P.kernel]
  simp [layer]

def residueUnits (P : Place.{u}) : P.Oˣ →* P.Kˣ := Units.map P.red.toMonoidHom

@[simp] theorem residueUnits_coe (P : Place.{u}) (u : P.Oˣ) :
    (P.residueUnits u).val = P.red u.val := rfl

theorem onto_units (P : Place.{u}) : Function.Surjective P.residueUnits := by
  intro y
  obtain ⟨r,hr⟩ := P.onto y.val
  obtain ⟨a,rfl⟩ := P.unit r (hr.symm ▸ y.ne_zero)
  exact ⟨a,Units.ext hr⟩

theorem minus (P : Place.{u}) : P.residueUnits (-1) = -1 := by
  apply Units.ext
  simp
end Place

end BUFM.Control.Panel

end
end


-- Positive.PanelMonomials
section


/-! # Uniformizer monomial matrices at one auxiliary place -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

def mat (P : Place.{u}) (x : Element ι) : Matrix ι ι P.F :=
  Matrix.of fun i j ↦ if x.p j = i then P.π ^ x.z i else 0

omit [Fintype ι] in
theorem mat_one (P : Place.{u}) : P.mat (1 : Element ι) = 1 := by
  ext i j
  simp [mat,Matrix.one_apply,eq_comm]

theorem mat_left (x : Element ι) (A : Matrix ι ι P.F) (i j : ι) :
    (P.mat x * A) i j = P.π^x.z i * A (x.p⁻¹ i) j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (x.p⁻¹ i)]
  · simp [mat]
  · intro k _ h
    have e : x.p k ≠ i := fun g ↦ h (by rw [← g,Equiv.Perm.inv_apply_self])
    simp [mat,e]
  · simp

theorem mat_right (x : Element ι) (A : Matrix ι ι P.F) (i j : ι) :
    (A * P.mat x) i (x.p⁻¹ j) = A i j * P.π^x.z j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [mat]
  · intro k _ h
    simp [mat,Ne.symm h]
  · simp

theorem mat_mul (P : Place.{u}) (x y : Element ι) : P.mat (x*y) = P.mat x * P.mat y := by
  ext i j
  rw [mat_left]
  have e : x.p (y.p j) = i ↔ y.p j = x.p⁻¹ i := by
    exact x.p.apply_eq_iff_eq_symm_apply
  simp [mat,e,zpow_add₀ P.nonzero]

def mono (P : Place.{u}) : Element ι →* (Matrix ι ι P.F)ˣ where
  toFun x := ⟨P.mat x,P.mat x⁻¹,by rw [← mat_mul,mul_inv_cancel,mat_one],
    by rw [← mat_mul,inv_mul_cancel,mat_one]⟩
  map_one' := Units.ext P.mat_one
  map_mul' x y := Units.ext (P.mat_mul x y)

theorem conjugate (A B : (Matrix ι ι P.F)ˣ) (x : Element ι)
    (h : A * P.mono x = P.mono x * B) (i j : ι) :
    A.val i j = P.π^(x.z i - x.z j) * B.val (x.p⁻¹ i) (x.p⁻¹ j) := by
  have t : (A.val*P.mat x) i (x.p⁻¹ j) = (P.mat x*B.val) i (x.p⁻¹ j) :=
    congrArg (fun u : (Matrix ι ι P.F)ˣ ↦ u.val i (x.p⁻¹ j)) h
  rw [mat_right,mat_left] at t
  rw [zpow_sub₀ P.nonzero,div_mul_eq_mul_div,eq_div_iff (zpow_ne_zero _ P.nonzero)]
  exact t

end Place
end BUFM.Control.Panel

end
end


-- Positive.PanelShapes
section


/-! # Entry inequalities for monomial conjugates of an upper Iwahori -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

variable {A B : (Matrix ι ι P.F)ˣ}

def ordinary (P : Place.{u}) (A : (Matrix ι ι P.F)ˣ) : Prop :=
  (∀ i, P.unitEntry (A.val i i)) ∧ ∀ i j, P.layer (depth i j) (A.val i j)

def shape (P : Place.{u}) (x : Element ι) (A : (Matrix ι ι P.F)ˣ) : Prop :=
  (∀ i, P.unitEntry (A.val i i)) ∧
    ∀ i j, P.layer (jump x i j + depth i j) (A.val i j)

theorem diag_eq (h : A * P.mono x = P.mono x * B) (i : ι) :
    A.val i i = B.val (x.p⁻¹ i) (x.p⁻¹ i) := by
  rw [conjugate A B x h i i,sub_self,zpow_zero,one_mul]

theorem ordinary_iff (h : A * P.mono x = P.mono x * B) :
    P.shape x A ↔ P.ordinary B := by
  have v (i j : ι) : P.layer (jump x i j + depth i j) (A.val i j) ↔
      P.layer (depth (x.p⁻¹ i) (x.p⁻¹ j)) (B.val (x.p⁻¹ i) (x.p⁻¹ j)) := by
    rw [conjugate A B x h i j,jump,sub_add_cancel,layer_scale]
  constructor
  · intro ha
    constructor
    · intro i
      simpa only [diag_eq h,Equiv.Perm.inv_apply_self] using ha.1 (x.p i)
    intro i j
    simpa only [Equiv.Perm.inv_apply_self] using (v _ _).mp (ha.2 (x.p i) (x.p j))
  · intro hb
    exact ⟨fun i ↦ by rw [diag_eq h]; exact hb.1 _,fun i j ↦ (v i j).mpr (hb.2 _ _)⟩

theorem shape_zero (h : len x = 0) (ha : P.ordinary A) : P.shape x A := by
  refine ⟨ha.1,fun i j ↦ layer_mono ?_ (ha.2 i j)⟩
  have g := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (f:=cost x) (fun _ _ ↦ Nat.zero_le _)).mp h (i,j) (Finset.mem_univ _)
  exact add_le_of_nonpos_left (Int.toNat_eq_zero.mp g)

theorem shape_edge (e : Edge a b) (h : P.ordinary A) :
    P.shape (reflect a b) A ↔ P.layer (depth a b + 1) (A.val a b) := by
  constructor
  · intro f
    simpa only [jump_wall e.ne,add_comm] using f.2 a b
  intro f
  refine ⟨h.1,?_⟩
  intro i j
  by_cases hij : (i,j) = (a,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
    rw [jump_wall e.ne,add_comm]
    exact f
  by_cases hji : (i,j) = (b,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hji
    exact layer_mono (by rw [jump_flip _ _ _,jump_wall e.ne];omega) (h.2 _ _)
  rw [e.off hij hji,zero_add]
  exact h.2 _ _

theorem shape_cross (e : Edge a b) (t : jump x a b ≤ 0)
    (hs : P.shape (reflect a b) A) (hx : P.shape x A) : P.ordinary A := by
  refine ⟨hs.1,?_⟩
  intro i j
  by_cases hij : (i,j) = (a,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
    exact layer_mono (by rw [jump_wall e.ne];omega) (hs.2 _ _)
  by_cases hji : (i,j) = (b,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hji
    exact layer_mono (by rw [jump_flip x _ _];omega) (hx.2 _ _)
  simpa only [e.off hij hji,zero_add] using hs.2 i j

end Place
end BUFM.Control.Panel

end
end


-- Positive.ScaledBlock
section



/-! # The two rows of the scaled rank-one inclusion -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

open RootBlock
variable {R : Matrix (Fin 2) (Fin 2) P.O}

def scale (P : Place.{u}) (a b : ι) := P.π ^ depth a b

omit [Fintype ι] in
theorem scale_ne (P : Place.{u}) (a b : ι) : P.scale a b ≠ 0 := zpow_ne_zero _ P.nonzero

def insert (P : Place.{u}) (a b : ι) (A : Matrix (Fin 2) (Fin 2) P.O) : Matrix ι ι P.F :=
  Matrix.of fun i j ↦
    if i = a then
      if j = a then (A 0 0).val else if j = b then P.scale a b * (A 0 1).val else 0
    else if i = b then
      if j = a then (P.scale a b)⁻¹ * (A 1 0).val else if j = b then (A 1 1).val else 0
    else if i = j then 1 else 0

omit [Fintype ι] in
theorem insert_one (P : Place.{u}) (a b : ι) :
    P.insert a b 1 = 1 := by
  ext i j
  by_cases hi : i = a
  · subst i
    simp [insert,Matrix.one_apply,eq_comm]
  by_cases h : i = b
  · subst i
    by_cases g : j = a
    · subst j
      simp [insert,Matrix.one_apply,hi]
    simp [insert,Matrix.one_apply,hi,g,Ne.symm hi,Ne.symm g,eq_comm]
  simp [insert,hi,h,Matrix.one_apply]

theorem row_first (h : a ≠ b) (A : Matrix (Fin 2) (Fin 2) P.O) (B : Matrix ι ι P.F)
    (j : ι) : (P.insert a b A * B) a j =
      (A 0 0).val * B a j + P.scale a b * (A 0 1).val * B b j := by
  rw [Matrix.mul_apply,Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) h]
  · simp [insert,h.symm]
  · rintro k _ ⟨ha,hb⟩
    simp [insert,ha,hb]

theorem row_second (h : a ≠ b) (A : Matrix (Fin 2) (Fin 2) P.O) (B : Matrix ι ι P.F)
    (j : ι) : (P.insert a b A * B) b j =
      (P.scale a b)⁻¹ * (A 1 0).val * B a j + (A 1 1).val * B b j := by
  rw [Matrix.mul_apply,Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) h]
  · simp [insert,h.symm]
  · rintro k _ ⟨ha,hb⟩
    simp [insert,h.symm,ha,hb]

theorem row_outside (hi : i ≠ a) (hj : i ≠ b) (A : Matrix (Fin 2) (Fin 2) P.O)
    (B : Matrix ι ι P.F) (j : ι) : (P.insert a b A * B) i j = B i j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · simp [insert,hi,hj]
  · intro k _ h
    simp [insert,hi,hj,Ne.symm h]
  · simp

end Place
end BUFM.Control.Panel

end
end


-- Positive.ScaledEmbedding
section


/-! # Embedding a two by two block at an arbitrary simple wall -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

open RootBlock
variable {R : Matrix (Fin 2) (Fin 2) P.O}

omit [Fintype ι] in
theorem cancel_scale (P : Place.{u}) (a b : ι) (x y : P.F) :
    P.scale a b * x * ((P.scale a b)⁻¹ * y) = x*y := by
  rw [mul_mul_mul_comm,mul_inv_cancel₀ (P.scale_ne _ _),one_mul]

theorem insert_mul (h : a ≠ b) (A B : Matrix (Fin 2) (Fin 2) P.O) :
    P.insert a b (A*B) = P.insert a b A * P.insert a b B := by
  ext i j
  by_cases u : i = a
  · subst i
    rw [row_first h]
    by_cases t : j = a
    · subst j
      simp [insert,h.symm,Matrix.mul_apply,Fin.sum_univ_two,cancel_scale]
    by_cases e : j = b
    · subst j
      simp [insert,h.symm,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    simp [insert,h.symm,t,e]
  by_cases v : i = b
  · subst i
    rw [row_second h]
    by_cases t : j = a
    · subst j
      simp [insert,h.symm,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    by_cases e : j = b
    · subst j
      simp [insert,h.symm,Matrix.mul_apply,Fin.sum_univ_two,
        mul_mul_mul_comm (P.scale a b)⁻¹ _ (P.scale a b),inv_mul_cancel₀ (P.scale_ne a b)]
    simp [insert,h.symm,t,e]
  rw [row_outside u v]
  simp [insert,u,v]

def block (P : Place.{u}) (h : a ≠ b) : Block P.O →* (Matrix ι ι P.F)ˣ :=
  Units.map (⟨⟨P.insert a b,P.insert_one _ _⟩,insert_mul h⟩ :
    Matrix (Fin 2) (Fin 2) P.O →* Matrix ι ι P.F)

theorem block_val (h : a ≠ b) (g : Block P.O) :
    (P.block h g).val = P.insert a b g.val := rfl

theorem block_swap (P : Place.{u}) (h : a ≠ b) :
    P.block h (RootBlock.swap P.O) = P.mono (reflect a b) := by
  apply Units.ext
  change P.insert a b _ = P.mat _
  ext i j
  by_cases hi : i = a
  · subst i
    have e : Equiv.swap a b j = a ↔ j = b :=
      by rw [Equiv.apply_eq_iff_eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_left]
    by_cases t : j = a
    · subst j
      simp [insert,mat,reflect,h.symm,RootBlock.swap]
    simp [insert,mat,reflect,scale,t,e,RootBlock.swap]
  by_cases hj : i = b
  · subst i
    have e : Equiv.swap a b j = b ↔ j = a :=
      by rw [Equiv.apply_eq_iff_eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_right]
    simp [insert,mat,reflect,scale,h.symm,e,RootBlock.swap,zpow_neg]
  have e : Equiv.swap a b j = i ↔ j = i := by
    rw [Equiv.apply_eq_iff_eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne hi hj]
  simp [insert,mat,reflect,hi,hj,e,show i = j ↔ j = i from eq_comm]

end Place
end BUFM.Control.Panel

end
end


-- Positive.PanelUnipotent
section


/-! # The residue representatives lie in the conjugated Iwahori on an ascent -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

open RootBlock
variable {R : Matrix (Fin 2) (Fin 2) P.O}

theorem ordinary_one (P : Place.{u}) : P.ordinary (1 : (Matrix ι ι P.F)ˣ) := by
  constructor
  · intro i
    exact ⟨1,by simp⟩
  intro i j
  by_cases h : i = j
  · subst j
    exact ⟨1,by simp [Iwahori.Alcove.depth]⟩
  simpa only [Units.val_one,Matrix.one_apply,if_neg h] using P.layer_zero (depth i j)

theorem shape_one (P : Place.{u}) (x : Element ι) :
    P.shape x (1 : (Matrix ι ι P.F)ˣ) :=
  (ordinary_iff (x:=x) (A:=1) (B:=1) (by rw [one_mul,mul_one])).mpr P.ordinary_one

theorem n_entry (h : a ≠ b) (r : P.O) (i j : ι) :
    (P.block h (n r)).val i j =
      if i = j then 1 else if i = a ∧ j = b then P.scale a b * r.val else 0 := by
  rw [block_val]
  by_cases u : i = a
  · subst i
    by_cases t : j = a
    · subst j
      simp [insert,n]
    simp [insert,t,Ne.symm t,n]
  by_cases v : i = b
  · subst i
    by_cases t : j = a
    · subst j
      simp [insert,h.symm,n]
    simp [insert,h.symm,n,t,show b = j ↔ j = b from eq_comm]
  simp [insert,u,v]

theorem n_inside (h : a ≠ b) (r : P.O) (t : jump x a b ≤ 0) :
    P.shape x (P.block h (n r)) := by
  constructor
  · intro i
    exact ⟨1,by simp [n_entry]⟩
  intro i j
  rw [n_entry]
  split
  · subst j
    exact ⟨1,by simp [Iwahori.Alcove.depth]⟩
  split
  · rename_i g
    obtain ⟨rfl,rfl⟩ := g
    exact layer_mono (add_le_of_nonpos_left t) ⟨r,rfl⟩
  · exact P.layer_zero _

theorem n_ok (h : a ≠ b) (r : P.O) : P.ordinary (P.block h (n r)) := by
  have t := n_inside (P:=P) (x:=1) h r (by simp)
  simpa only [shape,jump_one,zero_add,ordinary] using t

theorem n_rule (h : a ≠ b) (r : P.O) (A : (Matrix ι ι P.F)ˣ) :
    (P.block h (n r)*A).val a b = A.val a b + P.scale a b * r.val * A.val b b := by
  rw [Units.val_mul,block_val,row_first h]
  simp [n]

end Place
end BUFM.Control.Panel

end
end


-- Positive.PanelTorus
section


/-! # Diagonal matrices and their rank-two specializations -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

open RootBlock
variable {R : Matrix (Fin 2) (Fin 2) P.O}

def torus (P : Place.{u}) (d : ι → P.Oˣ) : (Matrix ι ι P.F)ˣ where
  val := diagonal fun i ↦ (d i).val.val
  inv := diagonal fun i ↦ (d i).inv.val
  val_inv := by
    rw [diagonal_mul_diagonal]
    have h : (fun i ↦ (d i).val.val*(d i).inv.val) = fun _ ↦ 1 := by
      funext i
      rw [← Subring.coe_mul,Units.val_inv,Subring.coe_one]
    rw [h,diagonal_one]
  inv_val := by
    rw [diagonal_mul_diagonal]
    have h : (fun i ↦ (d i).inv.val*(d i).val.val) = fun _ ↦ 1 := by
      funext i
      rw [← Subring.coe_mul,Units.inv_val,Subring.coe_one]
    rw [h,diagonal_one]

theorem torus_at (P : Place.{u}) (d : ι → P.Oˣ) (i : ι) :
    (P.torus d).val i i = (d i).val.val := diagonal_apply_eq _ _

theorem torus_shape (P : Place.{u}) (d : ι → P.Oˣ) (x : Element ι) :
    P.shape x (P.torus d) := by
  refine ⟨fun i ↦ ⟨d i,P.torus_at _ _⟩,?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    exact ⟨(d i).val,by simp [torus_at,Iwahori.Alcove.depth]⟩
  rw [show (P.torus d).val i j = 0 from diagonal_apply_ne _ h]
  exact P.layer_zero _

theorem torus_ok (P : Place.{u}) (d : ι → P.Oˣ) : P.ordinary (P.torus d) := by
  simpa only [shape,jump_one,zero_add,ordinary] using P.torus_shape d 1

def two {D : Type u} [One D] (a b : ι) (r s : D) (i : ι) :=
  if i = a then r else if i = b then s else 1

theorem block_torus (h : a ≠ b) (r s : P.Oˣ) :
    P.block h (d r s) = P.torus (two a b r s) := by
  apply Units.ext
  rw [block_val]
  ext i j
  by_cases hi : i = a
  · subst i
    simp [torus,insert,diagonal_apply,d,two,show a = j ↔ j = a from eq_comm]
  by_cases hj : i = b
  · subst i
    by_cases t : j = a
    · subst j
      simp [torus,insert,diagonal_apply,d,two,h.symm]
    simp [torus,insert,diagonal_apply,d,two,h.symm,t,show b = j ↔ j = b from eq_comm]
  simp [torus,insert,diagonal_apply,two,hi,hj]

end Place
end BUFM.Control.Panel

end
end


-- Positive.PanelResidues
section


/-! # Lifting residue classes for a simple reflection -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

open RootBlock
variable {R : Matrix (Fin 2) (Fin 2) P.O}

def lift (P : Place.{u}) (y : P.Kˣ) := Classical.choose (P.onto_units y)

theorem lifted (P : Place.{u}) (y : P.Kˣ) : P.residueUnits (P.lift y) = y :=
  Classical.choose_spec (P.onto_units y)

def rep (P : Place.{u}) : Option P.Kˣ → P.O
  | none => 0
  | some y => (P.lift y).val

theorem rep_bijective (P : Place.{u}) : Function.Bijective (P.red ∘ P.rep) := by
  have v (y : P.Kˣ) : P.red (P.rep (some y)) = y.val :=
    congrArg Units.val (P.lifted y)
  constructor
  · intro x y h
    cases x <;> cases y <;> simp only [Function.comp_apply,v,Option.some.injEq] at h ⊢
    · exact False.elim (Units.ne_zero _ ((map_zero P.red).symm.trans h).symm)
    · exact False.elim (Units.ne_zero _ (h.trans (map_zero P.red)))
    · exact Units.ext h
  intro y
  by_cases h : y = 0
  · exact ⟨none,by simp [rep,h]⟩
  exact ⟨some (Units.mk0 y h),v _⟩

theorem n_inverse (r : P.O) : (n r)⁻¹ = n (-r) := by
  apply Units.ext
  rfl

theorem n_zero (P : Place.{u}) : n (0 : P.O) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n,one_apply]

theorem n_choose (h : a ≠ b) {A : (Matrix ι ι P.F)ˣ} (ha : P.ordinary A) :
    ∃ y, P.layer (depth a b + 1) (((P.block h (n (P.rep y)))⁻¹*A).val a b) := by
  obtain ⟨r,hr⟩ := ha.2 a b
  obtain ⟨u,hu⟩ := ha.1 b
  have t : P.red u.val ≠ 0 := (P.residueUnits u).ne_zero
  obtain ⟨y,hy⟩ := P.rep_bijective.2 (P.red r / P.red u.val)
  have g : P.red (r + -(P.rep y)*u.val) = 0 := by
    rw [map_add,map_mul,map_neg,neg_mul,show P.red (P.rep y) = _ from hy,
      div_mul_cancel₀ _ t,add_neg_cancel]
  refine ⟨y,?_⟩
  rw [← map_inv,n_inverse,n_rule,hr,hu,scale,mul_assoc (P.π^_),← mul_add,← Subring.coe_mul,
    ← Subring.coe_add,layer_succ]
  exact g

theorem n_unique (h : a ≠ b) (u v : Option P.Kˣ)
    (H : P.layer (depth a b + 1)
      (((P.block h (n (P.rep v)))⁻¹*P.block h (n (P.rep u))).val a b)) :
    u = v := by
  rw [← map_inv,n_inverse,n_rule,n_entry,n_entry,if_neg h,if_pos ⟨rfl,rfl⟩,if_pos rfl,
    mul_one,scale,← mul_add,← Subring.coe_add,layer_succ,map_add,map_neg,
    ← sub_eq_add_neg,sub_eq_zero] at H
  exact P.rep_bijective.1 H

end Place
end BUFM.Control.Panel

end
end


-- Positive.PanelProduct
section



/-! # The product of the local general linear groups at auxiliary places -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


abbrev ProductGroup (L : J → Place.{u}) (ι : Type u) [Fintype ι] [LinearOrder ι] :=
  ∀ k, (Matrix ι ι (L k).F)ˣ

def monomials (L : J → Place.{u}) : (J → Element ι) →* ProductGroup L ι where
  toFun X k := (L k).mono (X k)
  map_one' := funext fun k ↦ map_one (L k).mono
  map_mul' _ _ := funext fun k ↦ map_mul (L k).mono _ _

abbrev Component (p j : ℕ) := Multiplicative (ZMod (p^(2*j)))

structure Levels (P : Parameters J O p j) (L : J → Place.{u}) (ι : Type u)
    [Fintype ι] [LinearOrder ι] where
  card : ∀ k, Fintype.card (L k).K = P.q k
  δ : ∀ k, (L k).Kˣ →* Component p j
  onto : ∀ k, Function.Surjective (δ k)
  U : Subgroup (ProductGroup L ι)
  membership : ∀ A, A ∈ U ↔ ∀ k, (L k).ordinary (A k)
  χ : U →* GroupOf (J × ι) (p^(2*j))
  read : ∀ (A : U) k i (r : (L k).Oˣ), (A.val k).val i i = r.val.val →
    χ A (k,i) = δ k ((L k).residueUnits r)

namespace Levels
variable {A B : ProductGroup L ι} {X : J → Element ι} {S : Levels P L ι}

theorem entries (A : S.U) (k : J) : (L k).ordinary (A.val k) :=
  (S.membership _).mp A.prop k

theorem normal (X : J → Element ι) (A B : S.U)
    (h : A.val*monomials L X = monomials L X*B.val) :
    S.χ A = onUnits X (S.χ B) := by
  funext z
  obtain ⟨k,i⟩ := z
  have e : A.val k * (L k).mono (X k) = (L k).mono (X k)*B.val k := congrFun h k
  obtain ⟨r,g⟩ := (entries A k).1 i
  change S.χ A (k,i) = S.χ B (k,(X k).p⁻¹ i)
  rw [S.read A k i r g,S.read B k _ r ((Place.diag_eq e i).symm.trans g)]

theorem in_shape (h : A*monomials L X = monomials L X*B) :
    B ∈ S.U ↔ ∀ k, (L k).shape (X k) (A k) := by
  rw [S.membership]
  exact forall_congr' fun k ↦ (Place.ordinary_iff (P:=L k) (A:=A k) (B:=B k)
    (x:=X k) (congrFun h k)).symm

theorem across (A : S.U) (X : J → Element ι) :
    (∃ B : S.U, A.val*monomials L X = monomials L X*B.val) ↔
    ∀ k, (L k).shape (X k) (A.val k) := by
  refine ⟨fun ⟨B,h⟩ ↦ (in_shape (S:=S) h).mp B.prop,fun h ↦ ?_⟩
  have e : A.val*monomials L X = monomials L X*
      ((monomials L X)⁻¹*(A.val*monomials L X)) := (mul_inv_cancel_left _ _).symm
  exact ⟨⟨_,(in_shape (S:=S) e).mpr h⟩,e⟩

end Levels

end BUFM.Control.Panel

end
end


-- Positive.PanelMoving
section


/-! # Diagonal adjustment, zero-length normalizers and wall crossing -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


variable {A B : ProductGroup L ι} {X : J → Element ι} {k : J} {a b : ι}
    {S : Levels P L ι}


namespace Levels

theorem fix (S : Levels P L ι) (X : J → Element ι)
    (d : GroupOf (J × ι) (p^(2*j))) :
    ∃ A B : S.U, A.val*monomials L X = monomials L X*B.val ∧ S.χ A = d := by
  choose t ht using fun k i ↦ ((S.onto k).comp (L k).onto_units) (d (k,i))
  let A : S.U := ⟨fun k ↦ (L k).torus (t k),
    (S.membership _).mpr (fun k ↦ (L k).torus_ok (t k))⟩
  obtain ⟨B,hB⟩ := (across A X).mpr fun k ↦ (L k).torus_shape (t k) _
  refine ⟨A,B,hB,?_⟩
  funext z
  rcases z with ⟨k,i⟩
  rw [S.read A k i (t k i) ((L k).torus_at (t k) i)]
  exact ht k i

theorem zero_length [Fintype J] (h : total X = 0) (A : S.U) :
    ∃ B : S.U, A.val*monomials L X = monomials L X*B.val := by
  have t := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (f:=fun k ↦ len (X k)) (fun _ _ ↦ Nat.zero_le _)).mp h
  exact (across _ _).mpr fun k ↦ Place.shape_zero (t k (Finset.mem_univ _)) (entries A k)

variable [DecidableEq J]

theorem wall_square (L : J → Place.{u}) (k : J) (a b : ι) :
    monomials L (wall k a b) * monomials L (wall k a b) = 1 := by
  rw [← map_mul,wall,← Pi.mulSingle_mul,Alcove.twice,Pi.mulSingle_one,map_one]

theorem cross (S : Levels P L ι) (e : Edge a b) (t : jump (X k) a b ≤ 0) :
    OrdinaryReps.Cross S.U (monomials L (wall k a b)) (monomials L X) := by
  intro A B h
  let s := monomials L (wall k a b)
  let C := s*(A.val*s)
  have hs : s*s = 1 := wall_square _ _ _ _
  have cs : C*s = s*A.val := by simp only [C,mul_assoc,hs,mul_one]
  have cx : C*monomials L X = monomials L X*B.val := by
    change A.val*(s*monomials L X) = s*monomials L X*B.val at h
    rw [show C = s*(A.val*s) from rfl,mul_assoc,mul_assoc,h,← mul_assoc,← mul_assoc,hs,one_mul]
  have H : C ∈ S.U := by
    apply (S.membership _).mpr
    intro l
    have g := (in_shape (S:=S) cs).mp A.prop l
    by_cases hkl : l = k
    · subst l
      rw [wall,Pi.mulSingle_eq_same] at g
      exact Place.shape_cross e t g ((in_shape (S:=S) cx).mp B.prop k)
    simpa only [wall,Pi.mulSingle_eq_of_ne hkl,Place.shape,jump_one,zero_add,Place.ordinary] using g
  exact ⟨⟨C,H⟩,by change A.val*s = s*C; rw [show C = s*(A.val*s) from rfl,← mul_assoc,hs,one_mul]⟩

end Levels
end BUFM.Control.Panel

end
end
