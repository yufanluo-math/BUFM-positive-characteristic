import CoreBatch00247
import CoreBatch00248
import BUFM.ContractingReps
import Positive.LocalOrbit
import CoreBatch00113
import BUFM.SpectralList


-- Positive.IntegralTranslations
section



/-! # An integral matrix test for right cosets at a hyperspecial subgroup -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

def integral (P : Panel.Place.{u}) (s : GL ι P.F) : Prop := ∀ i l, s.val i l ∈ P.O

theorem hyp_iff :
    s ∈ P.hyp ι ↔ integral P s ∧ integral P s⁻¹ := by
  refine ⟨fun h ↦ ⟨Panel.Place.hyp_entry h,Panel.Place.hyp_entry ((P.hyp ι).inv_mem h)⟩,?_⟩
  rintro ⟨h₁,h₂⟩
  let A : Matrix ι ι P.O := Matrix.of fun i l ↦ ⟨_,h₁ i l⟩
  let B : Matrix ι ι P.O := Matrix.of fun i l ↦ ⟨_,h₂ i l⟩
  have hA : P.O.subtype.mapMatrix A = s.val := rfl
  have hB : P.O.subtype.mapMatrix B = s.inv := rfl
  have inj : Function.Injective (P.O.subtype.mapMatrix : Matrix ι ι P.O →+* Matrix ι ι P.F) :=
    Matrix.map_injective (f:=P.O.subtype) Subtype.val_injective
  refine ⟨⟨A,B,inj ?_,inj ?_⟩,Units.ext hA⟩
  · rw [map_mul,map_one,hA,hB,s.val_inv]
  rw [map_mul,map_one,hA,hB,s.inv_val]

def vector (P : Panel.Place.{u}) (J : Finset ι) (i : ι) : P.Fˣ :=
  if i ∈ J then P.uniformizer else 1

def step (P : Panel.Place.{u}) (J : Finset ι) : GL ι P.F :=
  P.fullTorus ι (vector P J)

theorem coordinate (s : GL ι P.F) (I J : Finset ι) (i l : ι) :
    ((step P J)⁻¹ * s * step P I).val i l =
      (vector P J i).val⁻¹ * s.val i l * (vector P I l).val := by
  rw [step,step,← map_inv,Units.val_mul,Units.val_mul,Panel.Place.torus_matrix,Panel.Place.torus_matrix,
    mul_diagonal,diagonal_mul,Pi.inv_apply,Units.val_inv_eq_inv_val]

end BUFM.Isobaric.Chamber

end
end


-- Positive.LatticeCriterion
section


/-! # Rescaled lattices and the corresponding pair of residue planes -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

theorem vanishes (g : P.hyp ι) (i l : ι) :
    P.π⁻¹ * g.val.val i l ∈ P.O ↔ (P.reduction g).val i l = 0 := by
  let r : P.O := ⟨_,Panel.Place.hyp_entry g.prop i l⟩
  rw [Panel.Place.reduction_entry g i l r rfl,P.kernel]
  constructor
  · exact fun h ↦ ⟨⟨_,h⟩,(mul_inv_cancel_left₀ P.nonzero _).symm⟩
  rintro ⟨a,ha⟩
  change P.π⁻¹ * r.val ∈ P.O
  rw [ha,inv_mul_cancel_left₀ P.nonzero]
  exact a.prop

theorem pushed (g : P.hyp ι) (I J : Finset ι) :
    integral P ((step P J)⁻¹ * g.val * step P I) ↔
    move (P.reduction g) (flat P.K I) ≤ flat P.K J := by
  rw [move_le]
  constructor
  · intro h i hi l hl
    have e := h i l
    rw [coordinate,vector,vector,if_pos hi,if_neg hl,Units.val_one,mul_one] at e
    exact (vanishes g i l).mp e
  intro h i l
  have he := Panel.Place.hyp_entry g.prop i l
  rw [coordinate,vector,vector]
  by_cases hi : i ∈ J
  · rw [if_pos hi]
    by_cases hl : l ∈ I
    · rw [if_pos hl]
      change P.π⁻¹ * g.val.val i l * P.π ∈ P.O
      rwa [mul_right_comm,inv_mul_cancel₀ P.nonzero,one_mul]
    rw [if_neg hl,Units.val_one,mul_one]
    exact (vanishes g i l).mpr (h i hi l hl)
  rw [if_neg hi,Units.val_one,inv_one,one_mul]
  by_cases hl : l ∈ I
  · rw [if_pos hl]
    exact P.O.mul_mem he P.integral
  rwa [if_neg hl,Units.val_one,mul_one]

theorem same_step (g : P.hyp ι) (I J : Finset ι) :
    (step P J)⁻¹ * g.val * step P I ∈ P.hyp ι ↔
    move (P.reduction g) (flat P.K I) = flat P.K J := by
  rw [hyp_iff,pushed,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,move_eq,← map_inv]
  exact and_congr_right' (pushed g⁻¹ J I)

theorem same_coset (g h : P.hyp ι) (I J : Finset ι) :
    (h.val * step P J)⁻¹ * (g.val * step P I) ∈ P.hyp ι ↔
    move (P.reduction g) (flat P.K I) = move (P.reduction h) (flat P.K J) := by
  rw [_root_.mul_inv_rev,mul_assoc,← mul_assoc h.val⁻¹,← mul_assoc]
  rw [← Subgroup.coe_inv,← Subgroup.coe_mul,same_step,map_mul,map_inv,move_mul,move_inv]

end BUFM.Isobaric.Chamber

end
end


-- Positive.EchelonLift
section


/-! # Upper triangular lifts with prescribed pivot positions -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

def liftDigits (P : Panel.Place.{u}) (z : Digits P.K J) : Digits P.F J :=
  fun a ↦ (P.onto (z a)).choose.val

def upperLift (P : Panel.Place.{u}) (z : Digits P.K J) : GL ι P.F :=
  ⟨1 + entry (liftDigits P z),1 - entry (liftDigits P z),
    by rw [add_mul,one_mul,mul_sub,mul_one,square_zero,sub_zero,sub_add_cancel],
    by rw [sub_mul,one_mul,mul_add,mul_one,square_zero,add_zero,add_sub_cancel_right]⟩

theorem integral_lift (P : Panel.Place.{u}) (z : Digits P.K J) :
    upperLift P z ∈ P.hyp ι := by
  have he (i l : ι) : entry (liftDigits P z) i l ∈ P.O := by
    by_cases h : (i,l) ∈ free J
    · rw [entry_free _ h]
      exact (P.onto _).choose.prop
    rw [show entry (liftDigits P z) i l = 0 from dif_neg h]
    exact P.O.zero_mem
  have hi := Panel.Place.hyp_entry ((P.hyp ι).one_mem)
  rw [hyp_iff]
  exact ⟨fun i l ↦ P.O.add_mem (hi i l) (he i l),
    fun i l ↦ P.O.sub_mem (hi i l) (he i l)⟩

def lifted (P : Panel.Place.{u}) (z : Digits P.K J) : P.hyp ι :=
  ⟨_,integral_lift P z⟩

theorem reduction_lift (P : Panel.Place.{u}) (z : Digits P.K J) :
    (P.reduction (lifted P z)).val = 1 + entry z := by
  ext i l
  by_cases h : (i,l) ∈ free J
  · have hn := (mem_free.mp h).2.ne
    rw [Panel.Place.reduction_entry _ _ _ (P.onto (z ⟨(i,l),h⟩)).choose
      (show (1 + entry (liftDigits P z)) i l = _ by
        rw [Matrix.add_apply,one_apply_ne hn,zero_add,entry_free _ h];rfl),
      (P.onto _).choose_spec,Matrix.add_apply,one_apply_ne hn,zero_add,entry_free _ h]
  rw [Matrix.add_apply,show entry z i l = 0 from dif_neg h,add_zero]
  have hh : (lifted P z).val.val i l = (1 : GL ι P.F).val i l := by
    change (1 + entry (liftDigits P z)) i l = (1 : Matrix ι ι P.F) i l
    rw [Matrix.add_apply,show entry (liftDigits P z) i l = 0 from dif_neg h,add_zero]
  have hi := Panel.Place.hyp_entry ((P.hyp ι).one_mem) i l
  rw [Panel.Place.reduction_entry _ _ _ ⟨_,hi⟩ hh,
    ← Panel.Place.reduction_entry (1 : P.hyp ι) _ _ ⟨_,hi⟩ rfl,map_one,Units.val_one]

end BUFM.Isobaric.Chamber

end
end


-- Positive.MinusculeOrbit
section



/-! # Parametrizing any spherical transversal by echelon data -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

def matrix (P : Panel.Place.{u}) (a : Chart ι P.K j) : P.standardB ι :=
  ⟨(lifted P a.2).val * step P a.1.val,by
    apply (P.standardB ι).mul_mem _ (Panel.Place.torus_upper _)
    change (1 + entry (liftDigits P a.2)).BlockTriangular id
    apply blockTriangular_one.add
    intro i l hl
    by_contra hn
    exact (not_lt.mpr (le_of_lt hl)) (entry_of_nonzero hn).2⟩

theorem diagonal_matrix (P : Panel.Place.{u}) (a : Chart ι P.K j) :
    P.diagonalMap ι (matrix P a) = vector P a.1.val := by
  ext i
  have he : entry (liftDigits P a.2) i i = 0 := by
    by_contra h
    exact lt_irrefl _ (entry_of_nonzero h).2
  change ((1 + entry (liftDigits P a.2)) * (P.fullTorus ι (vector P a.1.val)).val) i i = _
  rw [Panel.Place.torus_matrix,mul_diagonal,Matrix.add_apply,he,add_zero,
    Matrix.one_apply_eq,one_mul]

theorem reaches (P : Panel.Place.{u}) (D : Places ι j) (a : Chart ι P.K j) :
    ∃ g : P.hyp ι, move (P.reduction g) (flat P.K D.val) = plane a := by
  obtain ⟨u,hu⟩ := flat_transitive P.K ((size D).trans (size a.1).symm)
  obtain ⟨h,rfl⟩ := P.reduce_onto u
  exact ⟨lifted P a.2 * h,by
    rw [map_mul,move_mul,hu]
    exact shear_graph (reduction_lift P a.2)⟩

def index (R : OrdinaryReps (P.hyp ι) (step P D.val) X) (x : X) : Chart ι P.K j :=
  (cells ι P.K j).symm ⟨move (P.reduction (R.c x)) (flat P.K D.val),by
    rw [move_dim,flat,graph_dim,card_compl,size,Nat.sub_add_cancel (size D ▸ D.val.card_le_univ)]⟩

theorem read_index (R : OrdinaryReps (P.hyp ι) (step P D.val) X) (x : X) :
    plane (index R x) = move (P.reduction (R.c x)) (flat P.K D.val) :=
  congrArg Subtype.val ((cells ι P.K j).apply_symm_apply _)

end BUFM.Isobaric.Chamber

end
end


-- Positive.MinusculeReindex
section


/-! # Uniqueness and exhaustivity for an arbitrary choice of representatives -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

theorem distinct (R : OrdinaryReps (P.hyp ι) (step P D.val) X) :
    Function.Injective (index R) := by
  intro x y he
  have hm := congrArg plane he
  rw [read_index,read_index] at hm
  have h := (same_coset (R.c x) (R.c y) D.val D.val).mpr hm
  exact R.unique x y ⟨_,h⟩ (mul_inv_cancel_left _ _).symm

theorem all_indices (R : OrdinaryReps (P.hyp ι) (step P D.val) X) :
    Function.Surjective (index R) := by
  intro a
  obtain ⟨g,hg⟩ := reaches P D a
  obtain ⟨x,v,hv⟩ := R.cover g
  have hm : ((R.c x).val * step P D.val)⁻¹ * (g.val * step P D.val) ∈ P.hyp ι := by
    rw [hv,inv_mul_cancel_left]
    exact v.property
  refine ⟨x,unique ?_⟩
  rw [read_index,← hg]
  exact ((same_coset g (R.c x) D.val D.val).mp hm).symm

def enumeration (R : OrdinaryReps (P.hyp ι) (step P D.val) X) :
    X ≃ Chart ι P.K j := Equiv.ofBijective _ ⟨distinct R,all_indices R⟩

theorem choose_matrix (R : OrdinaryReps (P.hyp ι) (step P D.val) X) (x : X) :
    ∃ k : P.hyp ι, R.line x = (matrix P (enumeration R x)).val * k.val := by
  let a := index R x
  have he : move (P.reduction (R.c x)) (flat P.K D.val) =
      move (P.reduction (lifted P a.2)) (flat P.K a.1.val) := by
    rw [shear_graph (reduction_lift P a.2)]
    exact (read_index R x).symm
  exact ⟨⟨_,(same_coset _ _ _ _).mpr he⟩,(mul_inv_cancel_left _ _).symm⟩

end BUFM.Isobaric.Chamber

end
end


-- Positive.UnramifiedBorel
section



/-! # Normalized induction from unramified characters of the diagonal torus -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

def orders (d : P.Valuation) (b : P.standardB ι) (i : ι) : ℤ :=
  d.order (P.diagonalMap ι b i)

theorem orders_mul (d : P.Valuation) (b c : P.standardB ι) :
    orders d (b*c) = orders d b + orders d c := by
  ext i
  rw [orders,map_mul,Pi.mul_apply,d.mul]
  rfl

theorem additive (a b : ι → ℤ) : orderSum (a+b) = orderSum a + orderSum b := by
  rw [orderSum,orderSum,orderSum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : i < l <;> simp [h]
  ring

def inducing (d : P.Valuation) (w : Fˣ) (z : ι → F) (hz : ∀ i, z i ≠ 0) :
    P.standardB ι →* F where
  toFun b := w.val ^ orderSum (orders d b) * ∏ i, z i ^ orders d b i
  map_one' := by simp [orders,orderSum,d.toDiscrete.one]
  map_mul' b c := by
    simp only [orders_mul,additive,zpow_add₀ w.ne_zero, Pi.add_apply, zpow_add₀ (hz _),
      Finset.prod_mul_distrib]
    ring

theorem on_step (d : P.Valuation) (a : Chart ι P.K j) :
    orders d (matrix P a) = mask a.1.val := by
  ext i
  rw [orders,diagonal_matrix,vector,mask]
  split
  · exact d.uniformizer
  exact d.toDiscrete.one

theorem eval_step (d : P.Valuation) (w : Fˣ) (hz : ∀ i, z i ≠ 0)
    (a : Chart ι P.K j) : inducing d w z hz (matrix P a) = value w z a.1.val := by
  change w.val ^ orderSum (orders d _) * ∏ i, z i ^ orders d (matrix P a) i = _
  rw [on_step,count_oriented,value]
  congr 1
  calc
    _ = ∏ i, if i ∈ a.1.val then z i else 1 := by
      refine prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ a.1.val <;> simp [mask,hi]
    _ = _ := by rw [← Finset.prod_filter,filter_univ_mem]

end BUFM.Isobaric.Chamber

end
end


-- Positive.SatakeOnFunctions
section



/-! # The spherical operator on right invariant functions in normalized induction -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}

theorem at_identity (R : OrdinaryReps (P.hyp ι) (step P D.val) X)
    (hq : w.val ^ 2 = (Fintype.card P.K : F))
    (h : LeftRule (inducing d w z hz) f) (hf : RightRule (P.hyp ι) f) :
    ∑ x, f (R.line x) = sphericalValues w z j * f 1 := by
  rw [← normalized hq,Finset.sum_mul]
  refine Fintype.sum_equiv (enumeration R) _ _ fun x ↦ ?_
  obtain ⟨k,hk⟩ := choose_matrix R x
  rw [hk,hf,← eval_step d w hz]
  simpa only [mul_one] using h (matrix P (enumeration R x)) 1

theorem spherical_action (R : OrdinaryReps (P.hyp ι) (step P D.val) X)
    (hq : w.val ^ 2 = (Fintype.card P.K : F))
    (hi : FactorsThrough (P.standardB ι) (P.hyp ι))
    (h : LeftRule (inducing d w z hz) f) (hf : RightRule (P.hyp ι) f) (g : GL ι P.F) :
    ∑ x, f (g * R.line x) = sphericalValues w z j * f g := by
  obtain ⟨b,k,rfl⟩ := hi g
  obtain ⟨e,v,he⟩ := (Adeles.steady_step _ _).permute R k
  simp_rw [mul_assoc b.val,h b]
  rw [← Finset.mul_sum,mul_left_comm (sphericalValues w z j),show f k.val = f 1 by simpa only [one_mul] using hf k 1,
    ← at_identity R hq h hf]
  congr 1
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  rw [OrdinaryReps.line,he,hf]
  rfl

end BUFM.Isobaric.Chamber

end
end


-- Positive.ValuationPivot
section


/-! # A pivot of least valuation among the available columns -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}

theorem divides (d : P.Valuation) (a b : P.Fˣ) (h : d.order b ≤ d.order a) :
    ∃ x : P.O, a.val = b.val * x.val := by
  have he : (b⁻¹*a).val ∈ P.O := by
    rw [d.integral_iff,d.mul,d.inverse]
    omega
  refine ⟨⟨_,he⟩,?_⟩
  change a.val = b.val * (b⁻¹*a).val
  rw [← Units.val_mul,mul_inv_cancel_left]

theorem pivot (d : P.Valuation) (v : ι → P.F) (i : ι) :
    ∃ l ≤ i, ∀ m ≤ i, ∃ x : P.O, v m = v l * x.val := by
  classical
  by_cases h : ∃ l ≤ i, v l ≠ 0
  · let S := univ.filter (fun l ↦ l ≤ i ∧ v l ≠ 0)
    let u (l : ↥S) := Units.mk0 (v l.val) (mem_filter.mp l.property).2.2
    have nh : (univ : Finset ↥S).Nonempty := by
      obtain ⟨l,hl⟩ := h
      exact ⟨⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩,mem_univ _⟩
    obtain ⟨l,_,hl⟩ := exists_min_image _ (fun x ↦ d.order (u x)) nh
    refine ⟨l.val,(mem_filter.mp l.property).2.1,fun m hm ↦ ?_⟩
    by_cases he : v m = 0
    · exact ⟨0,by simp [he]⟩
    let t : ↥S := ⟨m,mem_filter.mpr ⟨mem_univ _,hm,he⟩⟩
    exact divides d (u t) (u l) (hl _ (mem_univ t))
  push_neg at h
  exact ⟨i,le_rfl,fun m hm ↦ ⟨0,by simp [h m hm]⟩⟩

end BUFM.Isobaric.Chamber

end
end


-- Positive.IntegralShear
section


/-! # Integral column operations for reduction to the upper Borel -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}

def rowMatrix (l : ι) (c : ι → P.O) : Matrix ι ι P.F :=
  Matrix.of fun a b ↦ if a = l then (c b).val else 0

theorem mul_row (D : Matrix ι ι P.F) (l : ι) (c : ι → P.O) (x y : ι) :
    (D * rowMatrix l c) x y = D x l * (c y).val := by
  rw [Matrix.mul_apply,Finset.sum_eq_single l]
  · simp [rowMatrix]
  · intro a _ ha
    simp [rowMatrix,ha]
  simp

theorem nil_row (l : ι) (c : ι → P.O) (hc : c l = 0) :
    rowMatrix l c * rowMatrix l c = 0 := by
  ext x y
  rw [mul_row]
  simp [rowMatrix,hc]

def clearColumns (l : ι) (c : ι → P.O) (hc : c l = 0) : P.hyp ι := by
  let g : GL ι P.F := ⟨1-rowMatrix l c,1+rowMatrix l c,
    by rw [sub_mul,one_mul,mul_add,mul_one,nil_row l c hc,add_zero,add_sub_cancel_right],
    by rw [add_mul,one_mul,mul_sub,mul_one,nil_row l c hc,sub_zero,sub_add_cancel]⟩
  have hm (a b : ι) : rowMatrix l c a b ∈ P.O := by
    by_cases h : a = l
    · rw [rowMatrix,Matrix.of_apply,if_pos h]
      exact (c b).prop
    simp [rowMatrix,h]
    exact P.O.zero_mem
  have hi := Panel.Place.hyp_entry ((P.hyp ι).one_mem)
  exact ⟨g,hyp_iff.mpr ⟨fun a b ↦ P.O.sub_mem (hi a b) (hm a b),
    fun a b ↦ P.O.add_mem (hi a b) (hm a b)⟩⟩

def flip (P : Panel.Place.{u}) (σ : Equiv.Perm ι) : P.hyp ι := by
  have hi (τ : Equiv.Perm ι) (a b : ι) : (Pattern.perm τ : Matrix ι ι P.F) a b ∈ P.O := by
    simp only [Pattern.perm,Matrix.of_apply]
    split
    · exact P.O.one_mem
    exact P.O.zero_mem
  exact ⟨⟨Pattern.perm σ,Pattern.perm σ.symm,Pattern.perm_reverse σ,Pattern.perm_reverse σ.symm⟩,
    hyp_iff.mpr ⟨hi σ,hi σ.symm⟩⟩

theorem cleared_entry (s : GL ι P.F) (l : ι) (c : ι → P.O) (hc : c l = 0)
    (σ : Equiv.Perm ι) (a b : ι) :
    (s*(clearColumns l c hc * flip P σ).val).val a b =
      s.val a (σ b) - s.val a l * (c (σ b)).val := by
  change (s.val * ((1 - rowMatrix l c)*(Pattern.perm σ : Matrix ι ι P.F))) a b = _
  rw [← Matrix.mul_assoc,Pattern.perm_apply,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,mul_row]

end BUFM.Isobaric.Chamber

end
end


-- Positive.SphericalSubquotient
section



/-! # Descent of the spherical scalar with unrestricted multiplicity -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}

variable {W : Type u} [AddCommGroup W] [Module F W] {r : GL ι P.F →* Module.End F W}

/-- A subrepresentation of the principal series with a generating family
of equivariant maps to the automorphic summand. Smoothness is only needed
on the maximal compact subgroup. -/
structure PrincipalImage (d : P.Valuation) (w : Fˣ) (z : ι → F)
    (r : GL ι P.F →* Module.End F W) where
  hz : ∀ i, z i ≠ 0
  V : Type u
  [add : AddCommGroup V]
  [mod : Module F V]
  t : GL ι P.F →* Module.End F V
  smooth : Smooth (t.comp (P.hyp ι).subtype)
  realize : V →ₗ[F] (GL ι P.F → F)
  faithful : Function.Injective realize
  left : ∀ v, LeftRule (inducing d w z hz) (realize v)
  translate : ∀ g v x, realize (t g v) x = realize v (x*g)
  B : Type u
  maps : B → V →ₗ[F] W
  intertwine : ∀ b g v, maps b (t g v) = r g (maps b v)
  generated : Jacquet.Generated maps

attribute [instance] PrincipalImage.add PrincipalImage.mod

namespace PrincipalImage
variable (M : PrincipalImage d w z r)

theorem right (v : M.V) (hv : v ∈ FixSpace (M.t.comp (P.hyp ι).subtype)) :
    RightRule (P.hyp ι) (M.realize v) := by
  intro k x
  rw [← M.translate,show M.t k.val v = v from hv k]

theorem on_source (R : OrdinaryReps (P.hyp ι) (step P D.val) X)
    (hq : w.val ^ 2 = (Fintype.card P.K : F))
    (hi : FactorsThrough (P.standardB ι) (P.hyp ι))
    (v : M.V) (hv : v ∈ FixSpace (M.t.comp (P.hyp ι).subtype)) :
    (∑ x, M.t (R.line x)) v = sphericalValues w z j • v := by
  apply M.faithful
  ext g
  rw [LinearMap.sum_apply,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    ← spherical_action R hq hi (M.left v) (M.right v hv)]
  exact Finset.sum_congr rfl fun x _ ↦ M.translate _ _ _

include M in
theorem on_target [CharZero F] (R : OrdinaryReps (P.hyp ι) (step P D.val) X)
    (hq : w.val ^ 2 = (Fintype.card P.K : F))
    (hi : FactorsThrough (P.standardB ι) (P.hyp ι))
    (y : W) (hy : y ∈ FixSpace (r.comp (P.hyp ι).subtype)) :
    (∑ x, r (R.line x)) y = sphericalValues w z j • y := by
  have h : fixedImages M.maps (M.t.comp (P.hyp ι).subtype) =
      FixSpace (r.comp (P.hyp ι).subtype) :=
    generates_fixed M.smooth M.generated (fun i g ↦ M.intertwine i g.val)
  rw [← h] at hy
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,v,hv,rfl⟩ := ha
    rw [← map_smul,← M.on_source R hq hi v hv,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (M.intertwine _ _ _).symm
  | zero => rw [map_zero,smul_zero]
  | add _ _ _ _ hx hy => rw [map_add,hx,hy,smul_add]
  | smul _ _ _ hx => rw [map_smul,hx,smul_comm]

end PrincipalImage

end BUFM.Isobaric.Chamber

end
end


-- Positive.ValuedIwasawa
section


/-! # Iwasawa decomposition over a discretely valued field -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}

omit [Fintype ι] in
theorem swapped_le {a b x y : ι} (ha : a ≤ y) (hb : b ≤ y) (hx : x ≤ y) :
    Equiv.swap a b x ≤ y := by
  rw [Equiv.swap_apply_def]
  split
  · exact hb
  split
  · exact ha
  exact hx

theorem clear_row (d : P.Valuation) (s : GL ι P.F) (i : ι) :
    ∃ g : P.hyp ι, (∀ b < i, (s*g.val).val i b = 0) ∧
      ∀ a, i < a → (∀ b < a, s.val a b = 0) → ∀ b < a, (s*g.val).val a b = 0 := by
  obtain ⟨l,hl,hx⟩ := pivot d (s.val i) i
  have ex (m : ι) : ∃ x : P.O, (m = l → x = 0) ∧
      (m ≤ i → m ≠ l → s.val i m = s.val i l * x.val) := by
    by_cases hm : m ≤ i ∧ m ≠ l
    · obtain ⟨x,h⟩ := hx m hm.1
      exact ⟨x,fun e ↦ (hm.2 e).elim,fun _ _ ↦ h⟩
    exact ⟨0,fun _ ↦ rfl,fun h hn ↦ (hm ⟨h,hn⟩).elim⟩
  choose c hc using ex
  let σ := Equiv.swap i l
  refine ⟨clearColumns l c ((hc l).1 rfl) * flip P σ,fun b hb ↦ ?_,fun a ha h b hb ↦ ?_⟩
  · have hn : σ b ≠ l := fun he ↦ hb.ne (σ.injective (he.trans (Equiv.swap_apply_left i l).symm))
    rw [cleared_entry,sub_eq_zero]
    exact (hc _).2 (swapped_le le_rfl hl hb.le) hn
  have h₀ : σ b < a := by
    unfold σ
    rw [Equiv.swap_apply_def]
    split
    · exact lt_of_le_of_lt hl ha
    split
    · exact ha
    exact hb
  rw [cleared_entry,h _ h₀,h _ (lt_of_le_of_lt hl ha),zero_mul,sub_zero]

theorem triangularize (d : P.Valuation) (s : GL ι P.F) (I : Finset ι) :
    ∃ g : P.hyp ι, ∀ i ∈ I, ∀ b < i, (s*g.val).val i b = 0 := by
  induction I using Finset.induction_on_min with
  | h0 => exact ⟨1,by simp⟩
  | step i I hi ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨h,hh,ht⟩ := clear_row d (s*g.val) i
    refine ⟨g*h,fun a ha ↦ ?_⟩
    rw [Subgroup.coe_mul,← mul_assoc]
    rcases mem_insert.mp ha with rfl|ha
    · exact hh
    exact ht a (hi a ha) (hg _ ha)

theorem iwasawa (d : P.Valuation) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    Jacquet.Series.FactorsThrough (P.standardB ι) (P.hyp ι) := by
  intro s
  obtain ⟨g,hg⟩ := triangularize d s univ
  exact ⟨⟨s*g.val,fun {a b} h ↦ hg a (mem_univ _) b h⟩,g⁻¹,(mul_inv_cancel_right _ _).symm⟩

end BUFM.Isobaric.Chamber

end
end


-- Positive.RecoveringThePolynomialFromTheSphericalOperators
section



/-! # Recovering the full polynomial from the minuscule Hecke eigenvalues -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}


theorem diagonal_eq {y : ι → F}
    (he : ∀ j, 0 < j → j ≤ Fintype.card ι → sphericalValues w z j = sphericalValues w y j) :
    (diagonal z).charpoly = (diagonal y).charpoly := by
  apply Polynomial.ext
  intro k
  rcases lt_trichotomy k (Fintype.card ι) with hk|hk|hk
  · let j := Fintype.card ι - k
    have hj : j ≤ Fintype.card ι := Nat.sub_le _ _
    have hu := he j (Nat.sub_pos_of_lt hk) hj
    rw [sphericalValues,sphericalValues,
      ← Patch.eigen_coeff (M:=diagonal z) rfl hj,← Patch.eigen_coeff (M:=diagonal y) rfl hj,
      show Fintype.card ι - j = k by unfold j; omega] at hu
    exact mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero))
      (mul_left_cancel₀ (pow_ne_zero _ w.ne_zero) hu)
  · rw [hk,← charpoly_natDegree_eq_dim (diagonal z),(diagonal z).charpoly_monic.coeff_natDegree,
      charpoly_natDegree_eq_dim,← charpoly_natDegree_eq_dim (diagonal y),
      (diagonal y).charpoly_monic.coeff_natDegree]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; exact hk),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; exact hk)]

end BUFM.Isobaric.Chamber

end
end


-- Positive.TransposeAndInverseTransposeOnTheIntegralGroup
section


/-! # Transposition preserves the hyperspecial subgroup -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}


open scoped Classical
set_option maxHeartbeats 3600000
def trUnit (s : GL ι P.F) : GL ι P.F :=
  ⟨s.valᵀ,s⁻¹.valᵀ,
    by rw [← transpose_mul,Units.inv_mul,transpose_one],
    by rw [← transpose_mul,Units.mul_inv,transpose_one]⟩

theorem trUnit_mul (s t : GL ι P.F) :
    trUnit (s*t) = trUnit t * trUnit s := Units.ext (transpose_mul _ _)

theorem trUnit_twice (s : GL ι P.F) : trUnit (trUnit s) = s :=
  Units.ext (transpose_transpose _)

def trHyp (g : P.hyp ι) : P.hyp ι := by
  have ha := (hyp_iff.mp g.prop).1
  have hb := (hyp_iff.mp g.prop).2
  exact ⟨trUnit g.val,hyp_iff.mpr ⟨fun a b ↦ ha b a,fun a b ↦ hb b a⟩⟩

def invTr (P : Panel.Place.{u}) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    GL ι P.F →* GL ι P.F where
  toFun s := trUnit s⁻¹
  map_one' := Units.ext (by change ((1 : GL ι P.F)⁻¹.val)ᵀ = _;simp)
  map_mul' a b := by rw [_root_.mul_inv_rev,trUnit_mul]

theorem invTr_twice (P : Panel.Place.{u}) :
    Function.Involutive (invTr P ι) := fun _ ↦ Units.ext (transpose_transpose _)

end BUFM.Isobaric.Chamber

end
end


-- Positive.RemovingAnIsolatedRowAndColumnFromTheIndexSet
section


/-! # Transposition and restriction of the active set of indices -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}


open scoped Classical
set_option maxHeartbeats 3600000
def isolatedAway (s : GL ι P.F) (I : Finset ι) : Prop :=
  ∀ a, a ∉ I → ∀ b, a ≠ b → s.val a b = 0 ∧ s.val b a = 0

theorem isolatedAway.tr (h : isolatedAway s I) : isolatedAway (trUnit s) I :=
  fun a ha b hb ↦ (h a ha b hb).symm

theorem isolatedAway.shrink (h : isolatedAway s I)
    (hi : ∀ b, b ≠ i → s.val i b = 0)
    (hj : ∀ a, a ≠ i → s.val a i = 0) :
    isolatedAway s (I.erase i) := by
  intro a ha b hab
  by_cases e : a = i
  · subst a
    exact ⟨hi b hab.symm,hj b hab.symm⟩
  exact h a (fun h ↦ ha (mem_erase.mpr ⟨e,h⟩)) b hab

omit [Fintype ι] in
theorem swap_in_set (hi : i ∈ I) (hl : l ∈ I) (hm : m ∈ I) :
    Equiv.swap i l m ∈ I := by
  rw [Equiv.swap_apply_def]
  split
  · exact hl
  split
  · exact hi
  exact hm

end BUFM.Isobaric.Chamber

end
end


-- Positive.IntegralColumnOperationsPreservingPreviouslyClearedIndices
section


/-! # No change to any isolated row or column outside the active set -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}


open scoped Classical
set_option maxHeartbeats 3600000
theorem isolatedAway.clear (hs : isolatedAway s I) (hi : i ∈ I) (hl : l ∈ I)
    (c : ι → P.O) (hc : c l = 0) (hz : ∀ a, a ∉ I → c a = 0) :
    isolatedAway (s * (clearColumns l c hc * flip P (Equiv.swap i l)).val) I := by
  intro a ha b hab
  have e : Equiv.swap i l a = a := Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ ha (h.symm ▸ hi)) (fun h ↦ ha (h.symm ▸ hl))
  have ne : a ≠ Equiv.swap i l b :=
    fun h ↦ hab ((Equiv.swap i l).injective (e.trans h))
  have hn : a ≠ l := fun h ↦ ha (h.symm ▸ hl)
  constructor
  · rw [cleared_entry,(hs a ha _ ne).1,(hs a ha _ hn).1,zero_mul,sub_zero]
  rw [cleared_entry,e,(hs a ha _ hab).2,hz a ha]
  simp

end BUFM.Isobaric.Chamber

end
end


-- Positive.APivotDividingEveryEntryOfTheActiveSubmatrix
section


/-! # A pivot on any remaining set of rows and columns -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}


open scoped Classical
set_option maxHeartbeats 3600000
theorem rectangle_pivot (d : P.Valuation) (s : GL ι P.F) (hI : I.Nonempty) :
    ∃ i ∈ I, ∃ l ∈ I, ∀ a ∈ I, ∀ b ∈ I, ∃ x : P.O, s.val a b = s.val i l * x.val := by
  by_cases h : ∃ i ∈ I, ∃ l ∈ I, s.val i l ≠ 0
  · let S := (I ×ˢ I).filter (fun t ↦ s.val t.1 t.2 ≠ 0)
    let u (t : ↥S) := Units.mk0 (s.val t.val.1 t.val.2) (mem_filter.mp t.prop).2
    have he : (univ : Finset ↥S).Nonempty := by
      obtain ⟨i,hi,l,hl,hne⟩ := h
      exact ⟨⟨(i,l),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hl⟩,hne⟩⟩,mem_univ _⟩
    obtain ⟨t,_,ht⟩ := exists_min_image _ (fun q ↦ d.order (u q)) he
    obtain ⟨hi,hl⟩ := mem_product.mp (mem_filter.mp t.prop).1
    refine ⟨t.val.1,hi,t.val.2,hl,fun a ha b hb ↦ ?_⟩
    by_cases h₀ : s.val a b = 0
    · exact ⟨0,by simp [h₀]⟩
    let z : ↥S := ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h₀⟩⟩
    exact divides d (u z) (u t) (ht _ (mem_univ z))
  push_neg at h
  obtain ⟨a,ha⟩ := hI
  exact ⟨a,ha,a,ha,fun i hi l hl ↦ ⟨0,by simp [h i hi l hl]⟩⟩

end BUFM.Isobaric.Chamber

end
end
