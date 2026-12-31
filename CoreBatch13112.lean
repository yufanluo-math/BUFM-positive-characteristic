import InertialOpens
import CoreBatch10201


-- CommonResidues
section


/-! # Lifting residue classes by inertia-fixed elements -/

noncomputable section
namespace BUFM.Sen.Concrete
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false
open BUFM.PositiveBG
open BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial RationalSen
open BUFM.PositiveBG.Crystalline.Rational OverUnramified
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.Sen BUFM.FixedField
open scoped Classical
attribute [local instance] cpBase
variable {p : ℕ} [hp : Fact p.Prime] {M : IntermediateField ℚ_[p] (A p)}
attribute [local instance] compact_full compact ultra
variable [FiniteDimensional ℚ_[p] M]
open Logarithm.Change.Ground Radicals Tilt Division Fontaine
open IsLocalRing
attribute [local instance] perfect_residue

theorem residue_small {x : Inertial.O p} (h : residue _ x = 0) :
    ‖emb (standardCp p) x.val‖ < 1 := by
  have hle := norm_of_integer x
  by_contra! hg
  have he := le_antisymm hle hg
  have hn : x.val ≠ 0 := by
    intro hz
    rw [hz,map_zero,norm_zero] at he
    exact zero_ne_one he
  have hint : IsIntegral ℤ_[p] (x.val⁻¹) :=
    integral_of_norm (by rw [map_inv₀,norm_inv,he,inv_one])
  let y : Inertial.O p := ⟨x.val⁻¹,hint⟩
  have hy : x*y = 1 := Subtype.ext (mul_inv_cancel₀ hn)
  have h' := congrArg (residue (Inertial.O p)) hy
  rw [map_mul,h,zero_mul,map_one] at h'
  exact zero_ne_one h'

theorem lift_unit (x : C p) (hx : ‖x‖ = 1) :
    ∃ y : C p, (∀ g : group M, σ g y = y) ∧ ‖y-x‖ < 1 := by
  obtain ⟨a,ha⟩ := (dense (standardCp p)).exists_dist_lt x one_pos
  rw [dist_eq_norm,norm_sub_rev] at ha
  have hb : ‖emb (standardCp p) a‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (emb (standardCp p) a-x) x
    rw [sub_add_cancel,hx] at h
    exact h.trans (max_le ha.le le_rfl)
  let v : Inertial.O p := ⟨a,integral_of_norm hb⟩
  have hv : residue _ v ≠ 0 := by
    intro h
    have h' := residue_small h
    change ‖emb (standardCp p) a‖ < 1 at h'
    have ht := IsUltrametricDist.norm_add_le_max (x-emb (standardCp p) a) (emb (standardCp p) a)
    rw [sub_add_cancel,hx,norm_sub_rev] at ht
    exact (not_lt.mpr ht) (max_lt ha h')
  obtain ⟨b,y,_,hy,hy'⟩ := root_lift hv
  refine ⟨emb (standardCp p) b.val,?_,?_⟩
  · intro g
    rw [hy]
    exact (on_base _ g.val _).trans (congrArg (emb (standardCp p))
      ((inertia_iff g.val).mp g.property.1 y))
  · have hs := residue_small (x:=b-v) (by rw [map_sub,hy',sub_self])
    change ‖emb (standardCp p) (b.val-a)‖ < 1 at hs
    rw [map_sub] at hs
    rw [← sub_add_sub_cancel _ (emb (standardCp p) a) x]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hs ha)

end BUFM.Sen.Concrete
end

end


-- NormDiscreteness
section



/-! # Discrete value groups from actual unramified Witt vectors -/

noncomputable section
namespace BUFM.Sen.Concrete
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false
open BUFM.PositiveBG
open BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial RationalSen
open BUFM.PositiveBG.Crystalline.Rational OverUnramified
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.Sen BUFM.FixedField
open scoped Classical
attribute [local instance] cpBase
variable {p : ℕ} [hp : Fact p.Prime] {M : IntermediateField ℚ_[p] (A p)}
attribute [local instance] compact_full compact ultra
variable [FiniteDimensional ℚ_[p] M]
open Logarithm.Change.Ground Radicals Tilt Division Fontaine
open IsLocalRing
attribute [local instance] perfect_residue

theorem p_pos (p : ℕ) [Fact p.Prime] : 0 < depth (p:C p) :=
  (depth_gt (p_nonzero p)).mpr (small_p p)

theorem fixed_gap {x : C p} (hx : ∀ g : G p, Inertia g → operation (standardCp p) g x = x)
    (hne : x ≠ 0) (hs : 0 < depth x) : depth (p:C p) ≤ depth x := by
  obtain ⟨z,rfl⟩ := (cp_inertia x).mp hx
  have hz := ((depth_gt hne).mp hs).le
  obtain ⟨a,ha⟩ := integral_value (w p) (p_norm p) (by rw [map_natCast];exact small_p p)
    WittVector.exists_eq_pow_p_mul' w_bound (nr p) nr_witt z hz
  rw [← ha] at hne hs ⊢
  have ha' : a ≠ 0 := fun e ↦ hne (by rw [e,map_zero])
  obtain ⟨n,u,rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha'
  rw [map_mul,map_pow,map_natCast,
    depth_mul (pow_ne_zero _ (p_nonzero p)) (u.isUnit.map (w p)).ne_zero,
    depth_pow,show depth ((w p) u.val) = 0 by simp [depth,unit_norm (w p) w_bound u],add_zero] at hs ⊢
  have hn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at hs
    exact lt_irrefl _ hs
  exact le_mul_of_one_le_left (p_pos p).le (by exact_mod_cast hn)

abbrev reps (U : OpenSubgroup (group M)) : Sheet (above U) ⊤ := Sheet.choose le_top

theorem top_fixed {U : OpenSubgroup (group M)} {x : C p} (hx : x ∈ invariants σ U)
    (g : G p) (hg : Inertia g) :
    let P := ∏ t ∈ (reps U).pts, operation (standardCp p) t.val x
    operation (standardCp p) g P = P := by
  let ρ := (operation (standardCp p)).comp (subgroup p).subtype
  have hv : ∀ i ∈ above U, ρ i x = x := by
    intro i hi
    obtain ⟨j,hj,he⟩ := (show i.val ∈ up U from hi)
    change operation (standardCp p) i.val x = x
    rw [← show j.val = i.val from he]
    exact hx j hj
  exact product_fixed (reps U) ρ x hv ⟨g,hg⟩

theorem gap (U : OpenSubgroup (group M)) : ∃ d : ℝ, 0 < d ∧
    ∀ x ∈ invariants σ U, x ≠ 0 → 0 < depth x → d ≤ depth x := by
  have h : 0 < ((reps U).pts.card:ℝ) := Nat.cast_pos.mpr (reps U).pos
  refine ⟨_,div_pos (p_pos p) h,?_⟩
  intro x hx hn hs
  let f (t : subgroup p) := operation (standardCp p) t.val x
  have hne : ∀ t ∈ (reps U).pts, f t ≠ 0 := fun _ _ ↦ (map_ne_zero _).mpr hn
  have he : depth (∏ t ∈ (reps U).pts, f t) = (reps U).pts.card * depth x := by
    rw [depth_prod _ hne]
    have he' : ∀ t, depth (f t) = depth x := fun t ↦ depth_norm (norm_action _ t.val _)
    simp [he']
  have h' := fixed_gap (x:=∏ t ∈ (reps U).pts, f t) (top_fixed hx)
    (Finset.prod_ne_zero_iff.mpr hne) (by rw [he];exact mul_pos h hs)
  rw [he,mul_comm] at h'
  exact (div_le_iff₀ h).mpr h'

end BUFM.Sen.Concrete
end

end
