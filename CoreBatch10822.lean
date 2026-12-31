import CoreBatch00711
import Packed743.B0071
import AxIsometry
import CoreBatch00715
import Packed743.B0038


-- AxNorm
section



/-! # The two valuation estimates and the closed finite subfields -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial.RationalSen
variable (D : Cp.{0} p)

theorem cast_norm (n : ℕ) : ‖(n : D.C)‖ = ‖(n : ℚ_[p])‖ := by
  simpa only [map_natCast] using rational_magnitude D (n:ℚ_[p])

theorem ultra : IsUltrametricDist D.C := by
  refine isUltrametricDist_iff_forall_norm_natCast_le_one.mpr ?_
  intro n
  rw [cast_norm]
  exact IsUltrametricDist.norm_natCast_le_one ℚ_[p] n

theorem digits : digitBound D.C p := by
  intro n hn hv
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  rw [cast_norm,Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn.ne' : (n:ℚ_[p]) ≠ 0),
    Padic.valuation_natCast,zpow_neg,zpow_natCast,inv_mul_eq_div]
  apply (one_le_div (by positivity)).mpr
  exact (pow_le_pow_right₀ hp' hv).trans_eq (pow_one _)

theorem finite_closed (L : IntermediateField ℚ_[p] (A p)) [FiniteDimensional ℚ_[p] L] :
    IsClosed (Set.range fun z : L ↦ emb D z.val) := by
  letI := inducedField D L
  letI := inducedAlgebra D L
  haveI : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  exact (inclusion_isometry D L).isClosedEmbedding.isClosed_range

end BUFM.FixedField
end

end


-- AxCompleted
section





/-! # The finite local fixed fields in the completed algebraic closure -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial.RationalSen
variable (D : Cp.{0} p)

/-- The fixed-field assertion for any compatible completion.
The action is defined by continuous extension from the algebraic closure. -/
theorem fixed (L : IntermediateField ℚ_[p] (A p)) [FiniteDimensional ℚ_[p] L] (x : D.C)
    (hx : ∀ g ∈ L.fixingSubgroup, operation D g x = x) :
    ∃ z : L, emb D z.val = x := by
  letI : IsUltrametricDist D.C := ultra D
  letI : IsAlgClosure L (A p) := ⟨inferInstance,inferInstance⟩
  have h : x ∈ closure (Set.range fun z : L ↦ emb D z.val) :=
    approximates L (digits D) (dense D) (distances D L x hx)
  rwa [(finite_closed D L).closure_eq] at h

theorem completed (p : ℕ) [Fact p.Prime] :
    PositiveBG.Crystalline.Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p :=
  fun L _ x hx ↦ fixed (standardCp p) L x hx

#print axioms completed

end BUFM.FixedField
end

end


-- AxInfinite
section


/-! # Invariants for arbitrary algebraic intermediate fields -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial.RationalSen
variable (D : Cp.{0} p)

/-- The fixed field of every algebraic intermediate extension is its
closure in the chosen completion. -/
theorem fixed_iff (L : IntermediateField ℚ_[p] (A p)) (x : D.C) :
    (∀ g ∈ L.fixingSubgroup, operation D g x = x) ↔
    x ∈ closure (Set.range fun z : L ↦ emb D z.val) := by
  constructor
  · intro hx
    letI : IsUltrametricDist D.C := ultra D
    letI : IsAlgClosure L (A p) := ⟨inferInstance,inferInstance⟩
    exact approximates L (digits D) (dense D) (distances D L x hx)
  intro hx g hg
  change x ∈ {y | action D g y = y}
  refine closure_minimal ?_ (isClosed_eq (action_cont D g) continuous_id) hx
  rintro _ ⟨z,rfl⟩
  exact (on_base D g _).trans (congrArg (emb D) ((L.mem_fixingSubgroup_iff g).mp hg z z.property))

end BUFM.FixedField
end

end
