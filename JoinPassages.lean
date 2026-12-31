import CircuitTrip



/-! # Joining, reversing and restricting transports of an entire fibre -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace LocalSystem
universe z
variable {B : Type u} {E : Type v} {F : Type w} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace F] {p : E → B}
    {b : B} {n : ℕ}
open scoped unitInterval
variable {l r q : B} {U : Set B}
namespace Passage
variable {f : C(F,Over p l)} {g : C(F,Over p r)} {h : C(F,Over p q)}

def forget (f : C(F,Over p l)) : C(F,E) :=
  ⟨fun x ↦ (f x).val,f.continuous.subtype_val⟩

def asHomotopy (a : Passage p U f g) : (forget f).Homotopy (forget g) where
  toContinuousMap := a.move
  map_zero_left := a.beginAt
  map_one_left := a.endAt

def join (a : Passage p U f g) (d : Passage p U g h) : Passage p U f h where
  path := a.path.trans d.path
  inside t := by
    rw [Path.trans_apply]
    split
    · apply a.inside
    · apply d.inside
  move := (a.asHomotopy.trans d.asHomotopy).toContinuousMap
  above t x := by
    change p ((a.asHomotopy.trans d.asHomotopy) (t,x)) = _
    rw [ContinuousMap.Homotopy.trans_apply,Path.trans_apply]
    dsimp only
    split
    · apply a.above
    · apply d.above
  beginAt := (a.asHomotopy.trans d.asHomotopy).map_zero_left
  endAt := (a.asHomotopy.trans d.asHomotopy).map_one_left

def back (a : Passage p U f g) (j : C(F,F)) : Passage p U (g.comp j) (f.comp j) where
  path := a.path.symm
  inside t := a.inside _
  move := ⟨fun z ↦ a.move (unitInterval.symm z.1,j z.2),
    a.move.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (j.continuous.comp continuous_snd))⟩
  above _ _ := a.above _ _
  beginAt x := by
    change a.move (unitInterval.symm 0,j x) = _
    rw [unitInterval.symm_zero]
    exact a.endAt _
  endAt x := by
    change a.move (unitInterval.symm 1,j x) = _
    rw [unitInterval.symm_one]
    exact a.beginAt _

def portion (i k : I) (e : i ≤ k) (s : I) : I :=
  ⟨(i:ℝ) + s.val * (k.val-i.val),by
    have w := sub_nonneg.mpr (show i.val ≤ k.val from e)
    exact ⟨add_nonneg i.prop.1 (mul_nonneg s.prop.1 w),
      by linarith [mul_le_of_le_one_left w s.prop.2,k.prop.2]⟩⟩

theorem portion_range {i k : I} (e : i ≤ k) (s : I) : portion i k e s ∈ Icc i k := by
  have w := sub_nonneg.mpr (show i.val ≤ k.val from e)
  exact ⟨le_add_of_nonneg_right (mul_nonneg s.prop.1 w),
    show i.val + s.val * (k.val-i.val) ≤ k.val by linarith [mul_le_of_le_one_left w s.prop.2]⟩

theorem portion_zero {i k : I} (e : i ≤ k) : portion i k e 0 = i := by
  ext
  simp [portion]

theorem portion_one {i k : I} (e : i ≤ k) : portion i k e 1 = k := by
  ext
  simp [portion]

theorem continuous_portion {i k : I} (e : i ≤ k) : Continuous (portion i k e) :=
  (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _

end Passage

end LocalSystem
end BUFM.Singular
end
