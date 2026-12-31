import CoreBatch00621



/-! # The topology on the central fibre
The quotient used for singular chains is compact Hausdorff. We separate
lines by their rank-one matrices divided by the squared sup norm. -/

noncomputable section
namespace BUFM.Singular.Fermat
open Finset
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 490000
universe u
variable {J : Type u} [Fintype J] {m : ℕ}

namespace Lines
def scale (x : Cone m J) : ℂ := (‖x.val‖ : ℂ) ^ 2

theorem nz (x : Cone m J) : scale x ≠ 0 :=
  pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.prop.1))

def entry (x : Cone m J) (i j : J) : ℂ := coord x i * conj (coord x j) / scale x

theorem entry_eq (x y : Cone m J) (h : Rel x y) : entry x = entry y := by
  obtain ⟨a,ha,h⟩ := h
  have e : y.val = a • x.val := funext h
  have d : scale y = (a * conj a) * scale x := by
    unfold scale
    rw [e,norm_smul,Complex.ofReal_mul,mul_pow,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have ha' : a * conj a ≠ 0 :=
    mul_ne_zero ha ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr ha)
  funext i j
  unfold entry
  rw [h i,h j,map_mul,d,show a * coord x i * (conj a * conj (coord x j)) =
    a * conj a * (coord x i * conj (coord x j)) by ring,mul_div_mul_left _ _ ha']

def matrix : Fibre m J → J → J → ℂ := Quot.lift entry entry_eq

theorem continuous_matrix : Continuous (matrix (m:=m) (J:=J)) := by
  apply continuous_quot_lift
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((coord_continuous i).mul (Complex.continuous_conj.comp (coord_continuous j))).div
    ((Complex.continuous_ofReal.comp continuous_subtype_val.norm).pow 2) nz

theorem injective : Function.Injective (matrix (m:=m) (J:=J)) := by
  intro X Y
  induction X using Quot.inductionOn with
  | _ x =>
    induction Y using Quot.inductionOn with
    | _ y =>
      intro E
      have h : ∀ i j, coord x i * conj (coord x j) * scale y =
          coord y i * conj (coord y j) * scale x :=
        fun i j ↦ (div_eq_div_iff (nz x) (nz y)).mp (congrFun (congrFun E i) j)
      obtain ⟨j,hj⟩ : ∃ j, coord x j ≠ 0 := by
        by_contra! h0
        exact x.prop.1 (funext h0)
      have hc : conj (coord x j) ≠ 0 :=
        (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hj
      have hd : conj (coord y j) * scale x ≠ 0 := by
        intro h0
        have hp := h j j
        rw [mul_assoc (coord y j),h0,mul_zero] at hp
        exact mul_ne_zero (mul_ne_zero hj hc) (nz y) hp
      apply same (a:=conj (coord x j) * scale y / (conj (coord y j) * scale x))
        (div_ne_zero (mul_ne_zero hc (nz y)) hd)
      intro i
      rw [div_mul_eq_mul_div,eq_div_iff hd]
      calc
        _ = coord x i * conj (coord x j) * scale y := by
          rw [← mul_assoc,← h i j]
        _ = _ := by ring

theorem hausdorff : T2Space (Fibre m J) :=
  T2Space.of_injective_continuous injective continuous_matrix

def unitCone (m : ℕ) (J : Type u) [Fintype J] : Set (J → ℂ) :=
  Metric.sphere (0 : J → ℂ) 1 ∩ {x | ∑ i, x i ^ m = 0}

theorem unit_compact : IsCompact (unitCone m J) := by
  apply (isCompact_sphere (0 : J → ℂ) 1).inter_right
  exact isClosed_eq (continuous_finset_sum _ fun i _ ↦ (continuous_apply i).pow m) continuous_const

def point (x : unitCone m J) : Cone m J :=
  ⟨x.val,by
    have hx := x.prop.1
    rw [Metric.mem_sphere,dist_zero_right] at hx
    exact norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero), x.prop.2⟩

theorem surj : Function.Surjective (fun x : unitCone m J ↦ line (point x)) := by
  intro z
  induction z using Quot.inductionOn with
  | _ x =>
    let a := (‖x.val‖ : ℂ)⁻¹
    have hx := norm_ne_zero_iff.mpr x.prop.1
    have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hx)
    have ey : a • x.val ∈ unitCone m J := by
      constructor
      · rw [Metric.mem_sphere,dist_zero_right,norm_smul]
        simp only [a,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ hx]
      · change ∑ i, (a * x.val i) ^ m = 0
        simp only [mul_pow,← Finset.mul_sum,x.prop.2,mul_zero]
    exact ⟨⟨_,ey⟩,(same (x:=x) (y:=point ⟨_,ey⟩) ha fun _ ↦ rfl).symm⟩

theorem compact : IsCompact (Set.univ : Set (Fibre m J)) := by
  let f := fun x : unitCone m J ↦ line (point x)
  have hf : Continuous f := continuous_quot_mk.comp
    (continuous_subtype_val.subtype_mk (fun x : unitCone m J ↦ (point x).prop))
  rw [← Set.range_eq_univ.mpr (show Function.Surjective f from surj)]
  letI : CompactSpace (unitCone m J) := isCompact_iff_compactSpace.mp unit_compact
  exact isCompact_range hf

end Lines
end BUFM.Singular.Fermat
end
