import InertialOpens



/-! # One approximation constant for every open subgroup of actual inertia -/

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

theorem bounded (U : OpenSubgroup (group M)) (x : C p) (d : ℝ)
    (h : ∀ g ∈ U, Deep d (σ g x-x))
    (g : A p ≃ₐ[field U] A p) (z : A p) :
    ‖emb (standardCp p) (g z)-x‖ ≤ max ‖emb (standardCp p) z-x‖ (Real.exp (-d)) := by
  let v : G p := g.restrictScalars ℚ_[p]
  have hv : v ∈ (field U).fixingSubgroup :=
    ((field U).mem_fixingSubgroup_iff _).mpr (fun z hz ↦ g.commutes (⟨z,hz⟩:field U))
  rw [fixes U] at hv
  obtain ⟨t,ht,he⟩ := hv
  have he' : σ t (emb (standardCp p) z) = emb (standardCp p) (g z) := by
    rw [show g z = t.val z from DFunLike.congr_fun he.symm z]
    exact on_base _ _ _
  have hx := h t ht
  have hr : ‖σ t (emb (standardCp p) z-x)‖ = ‖emb (standardCp p) z-x‖ :=
    norm_action _ _ _
  rw [← he',← sub_add_sub_cancel (σ t (emb (standardCp p) z)) (σ t x) x,← map_sub]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  exact max_le_max hr.le hx

theorem accuracy (U : OpenSubgroup (group M)) (x : C p) (d : ℝ)
    (h : ∀ g ∈ U, Deep d (σ g x-x)) :
    ∃ y ∈ invariants σ U, Deep (d-(p:ℝ)^2) (y-x) := by
  letI : IsAlgClosure (field U) (A p) := ⟨inferInstance,inferInstance⟩
  have hε := Real.exp_pos (-d)
  obtain ⟨a,ha⟩ := (dense (standardCp p)).exists_dist_lt x hε
  rw [dist_eq_norm,norm_sub_rev] at ha
  have hb (n : ℕ) : Real.exp (-d) ≤ radius p (Real.exp (-d)) n :=
    le_mul_of_one_le_right hε.le (Real.one_le_exp (by positivity))
  obtain ⟨b,hb⟩ := bounded_descent (field U) (digits (standardCp p)) hε (bounded U x d h) a
    (ha.le.trans (hb _))
  refine ⟨emb (standardCp p) b.val,?_,?_⟩
  · intro g hg
    exact (on_base _ g.val _).trans (congrArg (emb (standardCp p))
      ((IntermediateField.mem_fixedField_iff (up U) _).mp b.property g.val (mem_up.mpr hg)))
  · rw [Deep,show -(d-(p:ℝ)^2) = -d + (p:ℝ)^2 by ring,Real.exp_add]
    rw [radius,Nat.cast_one,div_one] at hb
    exact hb

end BUFM.Sen.Concrete
end
