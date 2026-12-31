import CoreBatch10002



/-! # Finite image for a rational system with a full frame of periods -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime]
set_option linter.unusedSectionVars false
variable {ι : Type w} [Fintype ι] [DecidableEq ι] [ContinuousInv G]
open Matrix
variable {C : Type u} [NormedField C] [IsUltrametricDist C]
variable {A : Action G C} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {D : System G ι p} {E : Scalars A p}
namespace Frame
variable (F : Frame D E κ) {V : OpenSubgroup G}

variable [ContinuousMul G] [CompactSpace G] [CompleteSpace C]

include F in
theorem kernel (R : Roots C p) (hz : R.z ∈ A.K V)
    {c : ℝ} (hc : 0 ≤ c) (hA : A.Approx c) (hg : g ∈ D.H V 2) : D.M g = 1 := by
  have h : ∀ n, R.z ∈ A.K (D.H V n) :=
    fun n ↦ A.of_le (fun _ h ↦ ((D.mem V n).mp h).1) hz
  have h₀ : D.d g = 0 := by
    ext i j
    apply rigid
    intro n hn
    have hx : g ∈ D.H V n := A.stable_at_two R hc hA h (D.lifts V) (F.all_periods V hA) hn hg
    exact ((D.mem V n).mp hx).2.1 i j
  exact sub_eq_zero.mp h₀

include F in
theorem finite (R : Roots C p) (hz : R.z ∈ A.K V)
    {c : ℝ} (hc : 0 ≤ c) (hA : A.Approx c) : (Set.range D.M).Finite := by
  let S := Sheet.choose (show D.H V 2 ≤ ⊤ from le_top)
  refine ((Finset.finite_toSet S.pts).image D.M).subset ?_
  rintro _ ⟨g,rfl⟩
  obtain ⟨i,hi,he⟩ := S.hit g (by simp)
  refine ⟨i,hi,?_⟩
  have hh := F.kernel R hz hc hA (qe.mp he)
  have h := D.op i (i⁻¹*g)
  rw [mul_inv_cancel_left,hh,Matrix.one_mul] at h
  exact h.symm

end BUFM.Sen.Rational.Frame
end
