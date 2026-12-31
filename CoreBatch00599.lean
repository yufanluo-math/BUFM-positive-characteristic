import CoreBatch00576
import CoreBatch00582
import CoreBatch00575
import CoreBatch00587
import Mathlib.RingTheory.TensorProduct.Finite


-- WeightedColumns
section




/-! # The Whittaker character along successive partial columns -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {A K : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Field K] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
namespace Data
variable (D : Data K A)

def rational (g : Mat K n) : Mat A n := GeneralLinearGroup.map D.ι g

theorem rational_mul (g h : Mat K n) : D.rational (g*h) = D.rational g * D.rational h :=
  map_mul _ _ _

theorem rational_one : D.rational (1 : Mat K n) = 1 := map_one _

def phase (g : Mat A n) : ℂ := D.χ (simpleSum g)

theorem phase_mul {g h : Mat A n} (hg : UnitUpper g) (hh : UnitUpper h) :
    D.phase (g*h) = D.phase g * D.phase h := by
  unfold phase
  rw [hg.add hh,D.add]

theorem phase_nz (g : Mat A n) : D.phase g ≠ 0 := D.nz _

theorem phase_one : D.phase (1 : Mat A n) = 1 := by
  rw [phase,simpleSum_one,D.zero]

theorem phase_rat (g : Mat K n) : D.phase (D.rational g) = 1 := by
  rw [phase,rational,simpleSum_map,D.one]

def segment (j : Index.{u} n) (s : ℕ) : D.Flow (Index.{u} n) (Mat A n) where
  u := column j s
  θ x := (D.phase (column j s x))⁻¹
  cont := col_cont _ _
  cθ := (D.cont.comp (simpleSum_continuous.comp (col_cont j s))).inv₀ (fun _ ↦ D.nz _)
  add := col_sum _ _
  zero := col_zero _ _
  mult x y := by rw [col_sum,D.phase_mul (upper_col _ _ _) (upper_col _ _ _),mul_inv]
  trivial t := by
    change (D.phase (column j s (fun a ↦ D.ι (t a))))⁻¹ = 1
    rw [← col_map,← rational,D.phase_rat,inv_one]
  nz x := inv_ne_zero (D.phase_nz _)

def slab (n s t : ℕ) : D.Flow (Cells.{u} n) (Mat A n) where
  u := rect s t
  θ _ := 1
  cont := sheet_cont s (fun k : Index.{u} n ↦ idx k < t)
  cθ := continuous_const
  add := sheet_sum s (fun k : Index.{u} n ↦ idx k < t)
  zero := sheet_zero s (fun k : Index.{u} n ↦ idx k < t)
  mult _ _ := (one_mul _).symm
  trivial _ := rfl
  nz _ := one_ne_zero

theorem segment_sub {j : Index.{u} n} {s t : ℕ} (h : s ≤ t) :
    (D.segment j s).Included (D.segment j t) := by
  intro x
  refine ⟨fun a ↦ if idx a < s then x a else 0,col_extend j h x,?_⟩
  exact congrArg (fun g ↦ (D.phase g)⁻¹) (col_extend j h x)

theorem segment_trivial {j : Index.{u} n} {s : ℕ} (h : s < idx j) (x : Index.{u} n → A) :
    (D.segment j s).θ x = 1 := by
  change (D.χ (simpleSum (column j s x)))⁻¹ = 1
  rw [zero_super h,D.zero,inv_one]

theorem segment_last {j : Index.{u} n} (h : 0 < idx j) (x : Index.{u} n → A) :
    (D.segment j (idx j)).θ x = (D.χ (x (previous j)))⁻¹ := by
  change (D.χ (simpleSum (column j (idx j) x)))⁻¹ = _
  rw [simple_column h]

theorem slab_sub {j : Index.{u} n} {s : ℕ} (h : s ≤ idx j) :
    (D.slab n s (idx j)).Included (D.slab n s (idx j+1)) := by
  intro z
  obtain ⟨y,hy⟩ := rect_included j h z
  exact ⟨y,hy,rfl⟩

theorem part_sub {j : Index.{u} n} {s : ℕ} (h : s < idx j) :
    (D.segment j s).Included (D.slab n s (idx j+1)) := by
  intro x
  obtain ⟨y,hy⟩ := col_included j h.le x
  exact ⟨y,hy,(D.segment_trivial h x).symm⟩

end Data
end BUFM.Fourier
end

end


-- LowerConstantTerms
section


/-! # Cuspidality of the successive Whittaker coefficients -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {A K : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Field K] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
namespace Data
variable (D : Data K A)

/-- The finite active block with its last row fixed. -/
structure Mirabolic (m : ℕ) (r : Mat K n) : Prop where
  corner : Active m r
  line : ∀ a b, m ≤ idx a + 1 →
    r.val a b = (1 : Matrix (Index.{u} n) (Index.{u} n) K) a b

theorem one_more {m : ℕ} {r : Mat K n} (h : Active m r) : Mirabolic (m+1) r where
  corner := h.weaken (Nat.le_succ _)
  line i k hi := h i k (.inl (Nat.succ_le_succ_iff.mp hi))

theorem mir_col (j : Index.{u} n) (s : ℕ) (x : Index.{u} n → K) :
    Mirabolic (idx j+1) (column j s x) where
  corner := active_col _ _ _
  line i b hi := by
    rw [col_entry,if_neg,add_zero]
    omega

theorem mir_slab {m s : ℕ} (hs : s ≤ m) (z : Cells.{u} n → K) :
    Mirabolic m (rect s m z) where
  corner := active_rect hs z
  line i b hi := by
    rw [rect_entry,if_neg,add_zero]
    omega

def Stable (m : ℕ) (f : Mat A n → ℂ) : Prop :=
  ∀ r : Mat K n, Mirabolic m r → ∀ g, f (D.rational r * g) = f g

def Cusp (m : ℕ) (f : Mat A n → ℂ) : Prop :=
  ∀ s : ℕ, 0 < s → s < m → (D.slab n s m).apply f = 0

abbrev projectColumn (j : Index.{u} n) (f : Mat A n → ℂ) := (D.segment j (idx j)).apply f

variable {D} {j : Index.{u} n} {f : Mat A n → ℂ} {s : ℕ}

theorem Stable.col (h : D.Stable (idx j+1) f) (c : Continuous f) (k : ℕ) :
    (D.segment j k).Allowed f := by
  refine ⟨c,fun t g ↦ ?_⟩
  change f (column j k (fun i ↦ D.ι (t i)) * g) = _
  rw [← col_map]
  exact h _ (mir_col j k t) _

theorem Stable.cut {m : ℕ} (h : D.Stable m f) (c : Continuous f) (hs : s ≤ m) :
    (D.slab n s m).Allowed f := by
  refine ⟨c,fun z g ↦ ?_⟩
  change f (sheet s (fun b : Index.{u} n ↦ idx b < m) (fun p ↦ D.ι (z p)) * g) = _
  rw [← sheet_map]
  exact h _ (mir_slab hs z) _

theorem Stable.short (h : D.Stable (idx j+1) f) (c : Continuous f) (hs : s < idx j) :
    (D.slab n s (idx j)).Allowed f :=
  Stable.cut (fun r e g ↦ h r (one_more e.corner) g) c hs.le

theorem segment_rectangle (h : D.Stable (idx j+1) f) (c : Continuous f) (hs : s < idx j) :
    (D.slab n s (idx j)).apply ((D.segment j s).apply f) =
      (D.slab n s (idx j+1)).apply f := by
  apply Flow.split (h.short c hs) (h.col c s) (h.cut c (hs.le.trans (Nat.le_succ _)))
    (D.slab_sub hs.le) (D.part_sub hs)
  intro z
  refine ⟨z,fun i ↦ z (i,j),split_rectangle j hs.le z,?_⟩
  rw [D.segment_trivial hs]
  exact (one_mul _).symm

theorem segment_commute (h : D.Stable (idx j+1) f) (c : Continuous f) (hs : s < idx j) :
    (D.slab n s (idx j)).apply (D.projectColumn j f) =
      D.projectColumn j ((D.slab n s (idx j+1)).apply f) := by
  have a := h.col c s
  have b := h.col c (idx j)
  have k := h.short c hs
  have p := D.segment_sub (j:=j) hs.le
  have q := Flow.commute_inside (D.part_sub hs) (D.slab_sub hs.le)
  unfold Data.projectColumn
  rw [← segment_rectangle h c hs,← Flow.absorb b a p]
  apply Flow.commute (Flow.preserve_allowed a k q)
    (Flow.preserve_allowed a b (Flow.comm p))
  intro z x g
  obtain ⟨v,hv⟩ := crossing j hs.le x z
  change (D.segment j s).apply f (rect s (idx j) z * (column j (idx j) x * g)) =
    (D.segment j s).apply f (column j (idx j) x * (rect s (idx j) z * g))
  rw [← mul_assoc,hv,mul_assoc,mul_assoc]
  have he := a.fixed v (column j (idx j) x * (rect s (idx j) z * g))
  rw [D.segment_trivial hs,mul_one] at he
  exact he

theorem Cusp.lower (hc : D.Cusp (idx j+1) f) (h : D.Stable (idx j+1) f)
    (c : Continuous f) : D.Cusp (idx j) (D.projectColumn j f) := by
  intro s h₀ hs
  rw [segment_commute h c hs,hc s h₀ (Nat.lt_succ_of_lt hs)]
  funext g
  simp only [Data.projectColumn,Flow.apply,Pi.zero_apply,zero_mul,D.avg_const]

end Data
end BUFM.Fourier
end

end


-- MirabolicSubstitution
section



/-! # Rational translations of the coefficient and the mirabolic stabilizer -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {A K : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Field K] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
namespace Data
variable (D : Data K A)

theorem map_vector (r : Mat K n) (x : Index.{u} n → K) :
    (D.rational r).val *ᵥ D.embedded x = D.embedded (r.val *ᵥ x) := by
  funext i
  change (∑ a, D.ι (r.val i a) * D.ι (x a)) = D.ι (∑ a, r.val i a * x a)
  simp only [map_sum,map_mul]

theorem vector_onto (r : Mat A n) : Function.Surjective (r.val.mulVec) := by
  intro v
  refine ⟨(r⁻¹).val *ᵥ v,?_⟩
  change r.val *ᵥ ((r⁻¹).val *ᵥ v) = _
  rw [mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec]

variable {D} {j : Index.{u} n} {f : Mat A n → ℂ} {r : Mat K n}

theorem Periodic.substitute {F : (Index.{u} n → A) → ℂ} (hp : D.Periodic F)
    (hc : Continuous F) (r : Mat K n) :
    D.avg (fun x ↦ F ((D.rational r).val *ᵥ x)) = D.avg F :=
  hp.change hc _ (continuous_const.matrix_mulVec continuous_id) (vector_onto _)
    (Matrix.mulVec_add _) (fun s ↦ ⟨_,D.map_vector r s⟩)

theorem Stable.translate (h : D.Stable (idx j+1) f) (c : Continuous f)
    (hr : Active (idx j) r) (y : Mat A n) :
    D.projectColumn j f (D.rational r * y) = D.avg (fun x ↦
      f (column j (idx j) x * y) * (D.segment j (idx j)).θ ((D.rational r).val *ᵥ x)) := by
  let P := D.segment j (idx j)
  let g := D.rational r
  have hp := (h.col c (idx j)).period (g * y)
  have hc : Continuous (fun x ↦ f (P.u x * (g * y)) * P.θ x) :=
    (c.comp (P.cont.mul continuous_const)).mul P.cθ
  unfold Data.projectColumn Flow.apply
  rw [← hp.substitute hc r]
  apply D.avg_congr
  intro x
  change f (column j (idx j) (g.val *ᵥ x) * (g * y)) * P.θ _ = _
  have hg : Active (idx j) g := hr.map D.ι
  rw [← mul_assoc,← Active.exchange j x g hg,mul_assoc]
  exact congrArg (· * P.θ (g.val *ᵥ x)) (h r (one_more hr) _)

theorem Stable.lower (h : D.Stable (idx j+1) f) (c : Continuous f)
    (hj : 0 < idx j) : D.Stable (idx j) (D.projectColumn j f) := by
  intro r hr g
  rw [h.translate c hr.corner]
  apply D.avg_congr
  intro x
  change f (column j (idx j) x * g) * (D.segment j (idx j)).θ ((D.rational r).val *ᵥ x) =
    f (column j (idx j) x * g) * (D.segment j (idx j)).θ x
  have he : ∀ k, (D.rational r).val (previous j) k =
      (1 : Matrix (Index.{u} n) (Index.{u} n) A) (previous j) k := by
    intro k
    have hr' := hr.line (previous j) k (prev_step hj).le
    change D.ι (r.val (previous j) k) = _
    rw [hr']
    simp only [Matrix.one_apply,apply_ite D.ι,map_zero,map_one]
  rw [D.segment_last hj,D.segment_last hj,still (g:=D.rational r) he]

end Data
end BUFM.Fourier
end

end


-- ColumnCoefficients
section


/-! # Location of every nonvanishing column frequency -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {A K : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Field K] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
namespace Data
variable (D : Data K A)

variable {D} {j : Index.{u} n} {f : Mat A n → ℂ}

def along (j : Index.{u} n) (f : Mat A n → ℂ) (g : Mat A n)
    (x : Index.{u} n → A) := f (column j (idx j) x * g)

theorem along_cont (j : Index.{u} n) (c : Continuous f) (g : Mat A n) :
    Continuous (along j f g) :=
  c.comp ((col_cont j (idx j)).mul continuous_const)

theorem Stable.along_period (h : D.Stable (idx j+1) f) (c : Continuous f) (g : Mat A n) :
    D.Periodic (along j f g) := by
  intro t x
  unfold along
  rw [col_sum,mul_assoc]
  exact (h.col c (idx j)).2 t _

theorem along_rect (j : Index.{u} n) (z : Cells.{u} n → A) :
    rect (idx j) (idx j+1) z = column j (idx j) (fun i ↦ z (i,j)) := by
  rw [split_rectangle j le_rfl]
  suffices h : rect (idx j) (idx j) z = 1 by rw [h,one_mul]
  apply Units.ext
  ext a b
  rw [rect_entry,if_neg,add_zero]
  · rfl
  omega

theorem Cusp.constant (u : D.Cusp (idx j+1) f) (h : D.Stable (idx j+1) f)
    (c : Continuous f) (hj : 0 < idx j) (g : Mat A n) :
    D.avg (along j f g) = 0 := by
  let P := fun z : Cells.{u} n → A ↦ fun i ↦ z (i,j)
  have e : Function.Surjective P := fun x ↦ ⟨fun p ↦ x p.1,rfl⟩
  have k := (h.along_period c g).change (along_cont j c g) P
    (continuous_pi fun i ↦ continuous_apply (i,j)) e (fun _ _ ↦ rfl)
    (fun t ↦ ⟨fun i ↦ t (i,j),rfl⟩)
  rw [← k]
  refine Eq.trans ?_ (congrFun (u _ hj (Nat.lt_succ_self _)) g)
  apply D.avg_congr
  intro z
  change f (column j (idx j) (fun i ↦ z (i,j)) * g) = f (rect (idx j) (idx j+1) z * g) * 1
  rw [along_rect,mul_one]

def coefficient (D : Data K A) (j : Index.{u} n) (f : Mat A n → ℂ)
    (g : Mat A n) (b : Index.{u} n → K) :=
  D.avg (fun x ↦ along j f g x * D.wave b x)

theorem Cusp.no_constant (u : D.Cusp (idx j+1) f) (h : D.Stable (idx j+1) f)
    (c : Continuous f) (hj : 0 < idx j) (g : Mat A n) :
    D.coefficient j f g 0 = 0 := by
  simpa only [coefficient,wave,Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,
    D.zero,mul_one] using u.constant h c hj g

theorem Stable.frequency (h : D.Stable (idx j+1) f) (c : Continuous f)
    (ht : ∃ a, D.χ a ≠ 1) {g : Mat A n} {b : Index.{u} n → K}
    (hb : D.coefficient j f g b ≠ 0) (i : Index.{u} n) (hi : idx j ≤ idx i) : b i = 0 := by
  by_contra hne
  obtain ⟨t,ht⟩ := ht
  let v : Index.{u} n → A := Pi.single i (D.ι ((b i)⁻¹) * t)
  have hz : column j (idx j) v = 1 := by
    apply Units.ext
    ext a k
    rw [col_entry]
    by_cases ha : a = i
    · subst a
      simp [not_lt.mpr hi]
    simp [v,ha]
  have hv : D.wave b v = D.χ t := by
    unfold wave v
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,← mul_assoc,← map_mul,mul_inv_cancel₀ hne,map_one,one_mul]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk,mul_zero]
    · simp
  have hp : D.Periodic (fun x ↦ along j f g x * D.wave b x) :=
    fun t x ↦ congrArg₂ (· * ·) (h.along_period c g t x) (D.wave_periodic b t x)
  apply ht
  apply mul_right_cancel₀ hb
  rw [one_mul,coefficient,← D.avg_factor]
  refine Eq.trans ?_ (hp.translate v)
  apply D.avg_congr
  intro x
  unfold along
  rw [D.wave_at_add,hv,col_sum,hz,one_mul]
  ring

end Data
end BUFM.Fourier
end

end


-- NonzeroColumn
section



/-! # Nonvanishing at a rational translate after one Whittaker projection -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {A K : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Field K] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
namespace Data
variable (D : Data K A)

variable {D} {j : Index.{u} n} {f : Mat A n → ℂ}

theorem frequency_row (D : Data K A) (hj : 0 < idx j)
    {b : Index.{u} n → K} (hs : ∀ i, idx j ≤ idx i → b i = 0) (hb : b ≠ 0) :
    ∃ r : Mat K n, Active (idx j) r ∧
      ∀ x, (D.segment j (idx j)).θ ((D.rational r).val *ᵥ x) = D.wave b x := by
  obtain ⟨r,hr,he⟩ := prescribed_row (b:=-b) (prev_lt hj)
    (fun k hk ↦ by rw [Pi.neg_apply,hs k hk,neg_zero]) (neg_ne_zero.mpr hb)
  refine ⟨r,hr,fun x ↦ ?_⟩
  rw [D.segment_last hj,← D.neg]
  change D.χ (-∑ a, D.ι (r.val (previous j) a) * x a) = _
  simp only [he,Pi.neg_apply,map_neg,neg_mul,Finset.sum_neg_distrib,neg_neg,wave]

theorem Stable.propagate (h : D.Stable (idx j+1) f) (c : Continuous f)
    (u : D.Cusp (idx j+1) f) (hj : 0 < idx j) (ht : ∃ a, D.χ a ≠ 1)
    {g : Mat A n} (hg : f g ≠ 0) :
    ∃ r : Mat K n, Active (idx j) r ∧ D.projectColumn j f (D.rational r * g) ≠ 0 := by
  have hn : ∃ b, D.coefficient j f g b ≠ 0 := by
    by_contra! hz
    apply hg
    simpa only [along,col_zero,one_mul] using
      (h.along_period c g).unique (along_cont j c g) hz 0
  obtain ⟨b,hb⟩ := hn
  have hnz : b ≠ 0 := by
    rintro rfl
    exact hb (u.no_constant h c hj g)
  obtain ⟨r,hr,he⟩ := frequency_row D hj (h.frequency c ht hb) hnz
  refine ⟨r,hr,?_⟩
  rw [h.translate c hr]
  simp only [he]
  exact hb

end Data
end BUFM.Fourier
end

end


-- PartialWhittaker
section



/-! # Partial Whittaker projection replaces a left translation by a right translation -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {A K : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Field K] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
namespace Data
variable (D : Data K A)

def weight (f : Mat A n → ℂ) (y g : Mat A n) : ℂ :=
  (D.phase g)⁻¹ * f (g * y)

def Coarse (m : ℕ) (f : Mat A n → ℂ) : Prop :=
  ∀ (y : Mat A n) {g h : Mat A n}, UnitUpper g → UnitUpper h → Agree m g h →
    D.weight f y g = D.weight f y h

theorem all_columns (f : Mat A n → ℂ) : D.Coarse n f := by
  intro y g h _ _ e
  have he : g = h := Units.ext (Matrix.ext fun a b ↦ e a b b.down.isLt)
  rw [he]

theorem weight_col (f : Mat A n → ℂ) (y : Mat A n) {g : Mat A n}
    (hg : UnitUpper g) (j : Index.{u} n) (s : ℕ) :
    D.weight ((D.segment j s).apply f) y g =
      D.avg (fun x ↦ D.weight f y (column j s x * g)) := by
  rw [weight, Flow.apply,← D.avg_factor]
  apply D.avg_congr
  intro x
  change (D.phase g)⁻¹ * (f (column j s x * (g * y)) * (D.phase (column j s x))⁻¹) =
    D.weight f y (column j s x * g)
  rw [weight,D.phase_mul (upper_col _ _ _) hg,mul_inv,mul_assoc (column j s x)]
  ring

variable {D} {j : Index.{u} n} {s : ℕ} {f : Mat A n → ℂ} {g h : Mat A n}

theorem weight_fixed (hf : (D.segment j s).Fixed f)
    (hg : UnitUpper g) (y : Mat A n) (x : Index.{u} n → A) :
    D.weight f y (column j s x * g) = D.weight f y g := by
  rw [weight,weight,D.phase_mul (upper_col _ _ _) hg,mul_inv,mul_assoc (column j s x)]
  have he := hf x (g*y)
  change f (column j s x * (g*y)) * (D.phase (column j s x))⁻¹ = f (g*y) at he
  rw [← he]
  ring

theorem Coarse.visible (H : D.Coarse (idx j+1) f)
    (hf : (D.segment j s).Allowed f)
    (y : Mat A n) (hg : UnitUpper g) (hh : UnitUpper h) (e : Seen j s g h) :
    D.weight ((D.segment j s).apply f) y g = D.weight ((D.segment j s).apply f) y h := by
  obtain ⟨v,hv⟩ := e.adjust hg hh
  have hv' := (upper_col j s v).mul hg
  rw [← weight_fixed hf.fixed hg y v,D.weight_col _ _ hv',D.weight_col _ _ hh]
  apply D.avg_congr
  intro x
  exact H y ((upper_col _ _ _).mul hv') ((upper_col _ _ _).mul hh) (hv.mul _)

theorem Coarse.lower (H : D.Coarse (idx j+1) f)
    (hf : (D.segment j (idx j)).Allowed f) :
    D.Coarse (idx j) (D.projectColumn j f) :=
  fun y _ _ hg hh e ↦ H.visible hf y hg hh (last_seen hg hh e)

theorem Coarse.first (H : D.Coarse 1 f) (y : Mat A n) (hg : UnitUpper g) :
    D.weight f y g = f y := by
  rw [H y hg UnitUpper.one (agree_one hg),weight,D.phase_one,one_mul,inv_one,one_mul]

theorem Coarse.shift (H : D.Coarse (idx j+1) f)
    (hf : (D.segment j s).Allowed f) (hs : s < idx j)
    (y : Mat A n) (hg : UnitUpper g) (x : Index.{u} n → A) :
    D.weight ((D.segment j s).apply f) y (column j (s+1) x * g) =
      D.weight ((D.segment j s).apply f) y (g * column j (s+1) x) :=
  H.visible hf y ((upper_col _ _ _).mul hg) (hg.mul (upper_col _ _ _))
    (seen_commutator hg hs x)

end Data
end BUFM.Fourier
end

end


-- UnipotentOrbit
section



/-! # Preservation of a vanishing period on an upper unipotent quotient -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {A K : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Field K] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
namespace Data
variable (D : Data K A)

open Topology MeasureTheory
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

abbrev Upper (A : Type u) [CommRing A] (n : ℕ) := {g : Mat A n // UnitUpper g}

structure Orbit (A : Type u) [CommRing A] [TopologicalSpace A] (n : ℕ) (μ : Measure X) where
  π : Upper A n → X
  quotient : IsQuotientMap π
  shift : Upper A n → X → X
  move : ∀ g u, shift u (π g) = π ⟨g.val * u.val,g.prop.mul u.prop⟩
  invariant : ∀ u (H : X → ℂ), Continuous H →
    (∫ z, H (shift u z) ∂μ) = ∫ z, H z ∂μ

def Vanishes (M : Orbit A n μ) (f : Mat A n → ℂ) (y : Mat A n) : Prop :=
  ∃ H : X → ℂ, Continuous H ∧ (∫ z, H z ∂μ) = 0 ∧
    ∀ g : Upper A n, H (M.π g) = D.weight f y g.val

variable {D} {M : Orbit A n μ} {j : Index.{u} n} {s : ℕ}
    {f : Mat A n → ℂ} {y : Mat A n}

theorem Vanishes.at_first (hz : D.Vanishes M f y) (h : D.Coarse 1 f) : f y = 0 := by
  obtain ⟨H,_,he,hh⟩ := hz
  have h₀ : H = fun _ ↦ f y := by
    funext z
    obtain ⟨g,rfl⟩ := M.quotient.surjective z
    rw [hh,h.first _ g.prop]
  simpa [h₀] using he

theorem weight_periodic (hf : (D.segment j s).Allowed f)
    (y : Mat A n) (g : Upper A n) :
    D.Periodic fun x ↦ D.weight f y (column j s x * g.val) := by
  intro t x
  dsimp only [weight]
  rw [col_sum,mul_assoc (column _ _ _),D.phase_mul (upper_col _ _ _)
    ((upper_col _ _ _).mul g.prop)]
  have hr : D.phase (column j s (D.embedded t)) = 1 := by
    change D.phase (column j s (fun a ↦ D.ι (t a))) = 1
    rw [← col_map,← rational,D.phase_rat]
  rw [hr,one_mul,mul_assoc (column _ _ _)]
  exact congrArg (_ * ·) (hf.2 t _)

theorem weight_cont (hf : Continuous f) (j : Index.{u} n) (s : ℕ) (y : Mat A n) :
    Continuous (fun p : Upper A n × (Index.{u} n → A) ↦
      D.weight f y (column j s p.2 * p.1.val)) := by
  have h : Continuous (fun p : Upper A n × (Index.{u} n → A) ↦
    column j s p.2 * p.1.val) :=
    ((col_cont j s).comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)
  exact ((D.cont.comp (simpleSum_continuous.comp h)).inv₀
    (fun _ ↦ D.nz _)).mul (hf.comp (h.mul continuous_const))

theorem Vanishes.shifted (hz : D.Vanishes M f y) (hf : (D.segment j s).Allowed f)
    (he : ∀ g : Upper A n, ∀ x, D.weight f y (column j s x * g.val) =
      D.weight f y (g.val * column j s x)) :
    D.Vanishes M ((D.segment j s).apply f) y := by
  obtain ⟨H,hc,hz,hq⟩ := hz
  let u := fun x : Index.{u} n → A ↦ (⟨column j s x,upper_col _ _ _⟩ : Upper A n)
  let F := fun z x ↦ H (M.shift (u x) z)
  have e (g : Upper A n) (x) : F (M.π g) x = D.weight f y (column j s x * g.val) := by
    unfold F
    rw [M.move,hq,he]
  have hp (g) : D.Periodic (F (M.π g)) := by
    rw [funext (e g)]
    exact weight_periodic hf y g
  have ht : Continuous (fun p : Upper A n × (Index.{u} n → A) ↦ F (M.π p.1) p.2) := by
    simp only [e]
    exact weight_cont hf.1 _ _ _
  have h₀ (x) : (∫ z, F z x ∂μ) = 0 := (M.invariant _ _ hc).trans hz
  obtain ⟨hk,hv⟩ := orbit_mean M.quotient hp ht h₀
  refine ⟨_,hk,hv,fun g ↦ ?_⟩
  rw [D.weight_col _ _ g.prop]
  exact D.avg_congr (e g)

end Data
end BUFM.Fourier
end

end


-- WhittakerDetection
section


/-! # Detection of a continuous cusp function by one Whittaker period and rational translations -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {A K : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [Field K] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)
namespace Data
variable (D : Data K A)

open Topology MeasureTheory
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {D} {M : Orbit A n μ} {j : Index.{u} n} {s : ℕ}
    {f : Mat A n → ℂ} {y : Mat A n}

theorem segment_empty (D : Data K A) (j : Index.{u} n) (f : Mat A n → ℂ) :
    (D.segment j 0).apply f = f := by
  apply Flow.Fixed.apply
  intro x z
  have he : column j 0 x = 1 := by
    apply Units.ext
    ext a b
    rw [col_entry,if_neg (fun h ↦ Nat.not_lt_zero _ h.1),add_zero]
    rfl
  change f (column j 0 x * z) * (D.phase (column j 0 x))⁻¹ = _
  rw [he,D.phase_one,one_mul,inv_one,mul_one]

theorem Vanishes.partialColumn (hz : D.Vanishes M f y) (c : Continuous f)
    (h : D.Stable (idx j+1) f) (H : D.Coarse (idx j+1) f) (hs : s ≤ idx j) :
    D.Vanishes M ((D.segment j s).apply f) y := by
  induction s with
  | zero => rwa [segment_empty]
  | succ s ih =>
    have a := h.col c s
    have b := h.col c (s+1)
    have e := D.segment_sub (j:=j) (Nat.le_succ s)
    rw [← Flow.absorb b a e]
    exact (ih (Nat.le_of_succ_le hs)).shifted (Flow.preserve_allowed a b (Flow.comm e))
      (fun g x ↦ H.shift a hs y g.prop x)

theorem Vanishes.projected (hz : D.Vanishes M f y) (c : Continuous f)
    (h : D.Stable (idx j+1) f) (H : D.Coarse (idx j+1) f) :
    D.Vanishes M (D.projectColumn j f) y :=
  hz.partialColumn c h H le_rfl

theorem rational_zero {m : ℕ} (hm : 0 < m) (hn : m ≤ n) (ht : ∃ a, D.χ a ≠ 1)
    (c : Continuous f) (h : D.Stable m f) (u : D.Cusp m f) (H : D.Coarse m f)
    (hz : ∀ r : Mat K n, D.Vanishes M f (D.rational r)) :
    ∀ r : Mat K n, f (D.rational r) = 0 := by
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    by_cases he : m = 1
    · subst m
      exact fun r ↦ (hz r).at_first H
    let j : Index.{u} n := ⟨⟨m-1,by omega⟩⟩
    have hj : idx j = m-1 := rfl
    have h₀ : 0 < idx j := by omega
    have hm' : m = idx j+1 := by omega
    rw [hm'] at h u H
    have step := ih (idx j) (by omega) h₀ (by omega) (h.col c (idx j)).continuous
      (h.lower c h₀) (u.lower h c) (H.lower (h.col c (idx j))) (fun r ↦ (hz r).projected c h H)
    intro r
    by_contra hr
    obtain ⟨a,_,ha⟩ := h.propagate c u h₀ ht hr
    rw [← D.rational_mul] at ha
    exact ha (step _)

/-- The vanishing implication of the global cuspidal Whittaker expansion,
with no smoothness, finite-type, or absolute convergence hypothesis. -/
theorem detection (hn : 0 < n) (ht : ∃ a, D.χ a ≠ 1)
    (c : Continuous f) (h : D.Stable n f) (u : D.Cusp n f)
    (hz : ∀ r : Mat K n, D.Vanishes M f (D.rational r)) : f 1 = 0 := by
  simpa only [D.rational_one] using rational_zero hn le_rfl ht c h u (D.all_columns f) hz 1

end Data
end BUFM.Fourier
end

end


-- IsotypicEvaluations
section



/-! # A single isotypic subspace and evaluation on irreducible types -/
noncomputable section
namespace BUFM.PositiveBG.CompactMultiplicity
open Module LinearMap
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1300000

variable {k J V I : Type u} [Field k] [Group J] [AddCommGroup V] [Module k V]
    {E : Type u} [AddCommGroup E] [Module k E]
    (ev : I → V →ₗ[k] k) (right : J → I → I)
    (P : (J → k) → Prop)

def vectors (b : J →* Module.End k E) : Submodule k V :=
  ⨆ T : intertwiners ev right b, LinearMap.range T.val

def onVectors : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module k E] [FiniteDimensional k E] [Nontrivial E]
    (b : J →* Module.End k E), coefficients P b → simple b →
      FiniteDimensional k (vectors ev right b)

variable (b : J →* Module.End k E)

theorem contains (T : intertwiners ev right b) (z : E) :
    T.val z ∈ vectors ev right b :=
  (le_iSup (fun f : intertwiners ev right b ↦ LinearMap.range f.val) T)
    (show T.val z ∈ LinearMap.range T.val from ⟨z,rfl⟩)

theorem onVectors.multiplicity (h : onVectors ev right P)
    (hsep : ∀ x : V, (∀ i, ev i x = 0) → x = 0) : onSimple ev right P := by
  intro E _ _ _ _ b hb hs
  letI := h E b hb hs
  obtain ⟨z,hz⟩ := exists_ne (0 : E)
  let f : intertwiners ev right b →ₗ[k] vectors ev right b :=
    (evaluation ev right b z).codRestrict _ (fun T ↦ contains ev right b T z)
  apply FiniteDimensional.of_injective f
  intro T U he
  exact hs.inj ev right hz hsep (congrArg Subtype.val he)

def totalEvaluation : ((intertwiners ev right b) ⊗[k] E) →ₗ[k] V :=
  TensorProduct.lift (intertwiners ev right b).subtype

theorem evaluation_range :
    LinearMap.range (totalEvaluation ev right b) = vectors ev right b := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul T z => exact contains ev right b T z
  · apply iSup_le
    intro T
    rintro _ ⟨z,rfl⟩
    exact ⟨T ⊗ₜ[k] z,rfl⟩

theorem onSimple.vectors (h : onSimple ev right P) : onVectors ev right P := by
  intro E _ _ _ _ b hb hs
  letI := h E b hb hs
  rw [← evaluation_range ev right b]
  exact Module.Finite.range _

end BUFM.PositiveBG.CompactMultiplicity
end

end
