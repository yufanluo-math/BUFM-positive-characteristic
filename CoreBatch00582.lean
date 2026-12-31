import CoreBatch00575
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.Field.ULift
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Finsupp


-- RectangularCrossing
section


/-! # The commutator of the moving column with a rectangular radical -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)

variable (j : Index.{u} n) {s : ℕ} (h : s ≤ idx j)
include h

theorem split_rectangle (z : Cells.{u} n → R) :
    rect s (idx j+1) z = rect s (idx j) z * column j s (fun i ↦ z (i,j)) := by
  apply Units.ext
  refine (sub_left_inj (a:= (1 : Matrix (Index.{u} n) (Index.{u} n) R))).mp ?_
  rw [(show Off s (rect s (idx j) z) from off_sheet _ _ _).prod (col_off j h _)]
  ext a b
  simp only [Matrix.add_apply,Matrix.sub_apply,rect_entry,col_entry,add_sub_cancel_left]
  by_cases hb : b = j
  · subst b
    simp only [h,lt_self_iff_false, and_false,if_false,zero_add, Nat.lt_succ_self,
      and_true]
    by_cases ha : idx a < s
    · simp only [ha,ha.trans_le h,and_self]
    simp [ha]
  have he : idx b ≠ idx j := fun e ↦ hb (index_eq e)
  have hi : (idx b < idx j+1) ↔ idx b < idx j := by omega
  simp [hb,hi]

theorem rect_included (z : Cells.{u} n → R) :
    ∃ y, rect s (idx j+1) y = rect s (idx j) z := by
  apply rect_read
  intro a b he
  rw [Matrix.sub_apply,rect_entry,add_sub_cancel_left] at he
  split at he <;> first | omega | contradiction

theorem col_included (x : Index.{u} n → R) :
    ∃ y, rect s (idx j+1) y = column j s x := by
  apply rect_read
  intro a b he
  rw [Matrix.sub_apply,col_entry,add_sub_cancel_left] at he
  split at he
  · rename_i h'
    exact ⟨h'.1,h'.2.2.symm ▸ h,h'.2.2.symm ▸ Nat.lt_succ_self _⟩
  contradiction

/-- The error in swapping a column through the smaller rectangle is
supported in the initial segment of this same column. -/
theorem crossing (x : Index.{u} n → R) (z : Cells.{u} n → R) :
    ∃ v, rect s (idx j) z * column j (idx j) x =
      column j s v * (column j (idx j) x * rect s (idx j) z) := by
  let g := rect s (idx j) z
  let y := g.val *ᵥ x
  have he (a : Index.{u} n) (ha : s ≤ idx a) : y a = x a := by
    apply still
    intro k
    rw [show g = rect _ _ _ from rfl,rect_entry,if_neg (fun e ↦ not_lt.mpr ha e.1),add_zero]
  have eq : (fun a ↦ if idx a < s then (y - x) a else 0) + x = y := by
    funext a
    by_cases ha : idx a < s
    · simp [ha]
    simp [ha,he a (le_of_not_gt ha)]
  refine ⟨y-x,?_⟩
  rw [Active.exchange _ _ _ (active_rect h z),← mul_assoc,
    ← col_extend j h (y-x),← col_sum,eq]

end BUFM.Fourier
end

end


-- UnipotentBox
section


/-! # Compact representatives for an adelic unipotent quotient -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
universe u
variable {K R S : Type u} [CommRing K] [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
set_option maxHeartbeats 1700000
namespace SplitPhase

variable [TopologicalSpace R] [TopologicalSpace S]
  [IsTopologicalRing R] [IsTopologicalRing S] (p : SplitPhase K R S)

def vec (g : Mat R n × Mat S n) (c : Cells.{u} n) : R × S :=
  (g.1.val c.1 c.2,g.2.val c.1 c.2)

def unpack (x : Cells.{u} n → R × S) : (p.unipotent n).U :=
  ⟨(fill (fun i ↦ (x i).1),fill (fun i ↦ (x i).2)),upper_fill _,upper_fill _⟩

theorem continuous_unpack : Continuous (p.unpack (n:=n)) := by
  apply Continuous.subtype_mk
  exact (continuous_fill.comp (continuous_pi fun i ↦ continuous_fst.comp
    (continuous_apply i))).prodMk
      (continuous_fill.comp (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)))

def Covers (B : Set (R × S)) : Prop := ∀ z : R × S, ∃ k : K, z + (p.left k,p.right k) ∈ B

omit [IsTopologicalRing R] [IsTopologicalRing S] in
theorem diag_mul (a b : Mat K n) : p.diagonal (a*b) = p.diagonal a * p.diagonal b :=
  Prod.ext (map_mul _ _ _) (map_mul _ _ _)

/-- Among the requested entries, finish an entry with largest column last.
The other entries in the same column have different rows. -/
theorem reduce (g : (p.unipotent n).U) {B : Set (R × S)} (h : p.Covers B)
    (t : Finset (Cells.{u} n)) :
    ∃ a : Mat K n, UnitUpper a ∧
      ∀ c ∈ t, c.1 < c.2 → vec (p.diagonal a * g.val) c ∈ B := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|ht
    · exact ⟨1,UnitUpper.one,by simp⟩
    obtain ⟨⟨i,j⟩,hm,hmax⟩ := t.exists_max_image Prod.snd ht
    obtain ⟨a,ha,ha'⟩ := ih _ (Finset.erase_ssubset hm)
    by_cases hij : i < j
    · let v := p.diagonal a * g.val
      have hv : v ∈ (p.unipotent n).U :=
        (p.unipotent n).mul ⟨ha.map _,ha.map _⟩ g.property
      obtain ⟨k,hk⟩ := h (vec v (i,j))
      refine ⟨shear hij k * a,(shear_upper hij k).mul ha,?_⟩
      rw [diag_mul,mul_assoc]
      intro c hc hel
      change vec (p.diagonal (shear hij k) * v) c ∈ B
      simp only [vec,diagonal,Prod.fst_mul,Prod.snd_mul,shear_map]
      by_cases hc' : c = (i,j)
      · subst c
        dsimp only
        rw [shear_new _ _ hv.1,shear_new _ _ hv.2]
        exact hk
      have hle : c.2 ≤ j := hmax c hc
      rw [shear_old _ _ hv.1 hle hc',shear_old _ _ hv.2 hle hc']
      exact ha' c (Finset.mem_erase.mpr ⟨hc',hc⟩) ‹c.1 < c.2›
    refine ⟨a,ha,fun c hc hl ↦ ha' c (Finset.mem_erase.mpr ⟨?_,hc⟩) hl⟩
    rintro rfl
    exact hij hl

/-- The product of the additive boxes maps onto the quotient.
Unused coordinates are assigned any point of the box. -/
theorem compact_domain {B : Set (R × S)} (hB : IsCompact B) (h : p.Covers B)
    (n : ℕ) : CompactSpace (p.unipotent n).Domain := by
  let D := p.unipotent n
  let f : (Cells.{u} n → R × S) → D.Domain := D.proj ∘ p.unpack
  have hf : Continuous f := continuous_quot_mk.comp p.continuous_unpack
  let C := Set.univ.pi (fun _ : Cells.{u} n ↦ B)
  have hC : IsCompact C := isCompact_univ_pi (fun _ ↦ hB)
  have he : f '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    induction z using Quot.inductionOn with
    | _ g =>
      obtain ⟨a,ha,ha'⟩ := p.reduce g h Finset.univ
      let v := p.diagonal a * g.val
      have hv : v ∈ (p.unipotent n).U :=
        (p.unipotent n).mul ⟨ha.map _,ha.map _⟩ g.property
      obtain ⟨k,hk⟩ := h 0
      let x (c : Cells.{u} n) := if c.1 < c.2 then vec v c else 0 + (p.left k,p.right k)
      refine ⟨x,?_,?_⟩
      · intro c _
        unfold x
        split
        · exact ha' c (Finset.mem_univ c) ‹_›
        exact hk
      apply Eq.symm
      apply Quot.sound (r:=D.Rel)
      refine ⟨p.diagonal a,⟨a,ha,rfl⟩,?_⟩
      apply Eq.symm
      apply Prod.ext
      · exact fill_eq _ hv.1 fun i j hij ↦ congrArg Prod.fst (if_pos hij :
          x (i,j) = vec v (i,j))
      exact fill_eq _ hv.2 fun i j hij ↦ congrArg Prod.snd (if_pos hij :
        x (i,j) = vec v (i,j))
  exact isCompact_univ_iff.mp (he ▸ hC.image hf : IsCompact Set.univ)

end SplitPhase
end BUFM.PositiveBG.FormTests
end

end


-- NormalizedExpansion
section


/-! # Unitarity and normalization for the Fourier expansion -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
universe u
variable {K R S : Type u} [CommRing K] [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
set_option maxHeartbeats 1700000
namespace SplitPhase

variable [TopologicalSpace R] [TopologicalSpace S] (p : SplitPhase K R S)

def phase (z : R × S) : ℂ := p.ρ z.1 * p.ψ z.2

theorem phase_add (z w : R × S) : p.phase (z+w) = p.phase z * p.phase w := by
  simp only [phase,Prod.fst_add,Prod.snd_add,p.sumR,p.sumS]
  exact mul_mul_mul_comm _ _ _ _

theorem on_box {B : Set (R × S)} (hB : IsCompact B) (h : p.Covers B) :
    ∃ x, ∀ z, ‖p.phase z‖ ≤ ‖p.phase x‖ := by
  obtain ⟨_,he⟩ := h 0
  have hc : Continuous (fun z ↦ ‖p.phase z‖) :=
    ((p.contR.comp continuous_fst).mul (p.contS.comp continuous_snd)).norm
  obtain ⟨x,_,hx⟩ := hB.exists_isMaxOn ⟨_,he⟩ hc.continuousOn
  refine ⟨x,fun z ↦ ?_⟩
  obtain ⟨k,hk⟩ := h z
  have hu := hx hk
  change ‖p.phase (z + (p.left k,p.right k))‖ ≤ ‖p.phase x‖ at hu
  rwa [phase_add,show p.phase (p.left k,p.right k) = 1 from p.diagonal_one k,mul_one] at hu

theorem unit_phase {B : Set (R × S)} (hB : IsCompact B) (h : p.Covers B)
    (z : R × S) : ‖p.phase z‖ = 1 := by
  obtain ⟨x,hx⟩ := p.on_box hB h
  have hp : 0 < ‖p.phase x‖ := norm_pos_iff.mpr (mul_ne_zero (p.nzR _) (p.nzS _))
  have le (w : R × S) : ‖p.phase w‖ ≤ 1 := by
    have e := hx (w+x)
    rw [phase_add,norm_mul] at e
    exact (mul_le_iff_le_one_left hp).mp e
  have he : p.phase (0 : R × S) = 1 := by
    have ht := p.diagonal_one 0
    rw [map_zero,map_zero] at ht
    exact ht
  apply le_antisymm (le z)
  calc
    1 = ‖p.phase (z + -z)‖ := by rw [add_neg_cancel,he,norm_one]
    _ = ‖p.phase z‖ * ‖p.phase (-z)‖ := by rw [phase_add,norm_mul]
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (le _)

end SplitPhase

namespace PeriodData
open MeasureTheory
variable {A G : Type u} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]
  {D : PeriodData A G} {V : Submodule C.{u} (Fn A G)} {h : D.Forms V}

/-- A nonzero period against a locally finite invariant measure can
be computed against an invariant probability. -/
theorem Forms.normalize (hc : CompactSpace D.Domain) (μ : Measure D.Domain)
    [IsLocallyFiniteMeasure μ] (hi : D.Invariant μ) (x : V) (g : A × G)
    (hn : (∫ z, h.descend x g z ∂μ) ≠ 0) : h.Nonvanishing := by
  letI := hc
  have hm : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (by
    rintro rfl
    exact hn (by simp))
  have hf := measure_ne_top μ Set.univ
  refine ⟨hc,(μ Set.univ)⁻¹ • μ,⟨?_⟩,⟨fun b hb ↦ ?_⟩,x,g,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hm hf]
  · rw [Measure.map_smul,hi.right b hb]
  rw [integral_smul_measure,ENNReal.toReal_inv]
  exact smul_ne_zero (inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hm,hf⟩)) hn

end PeriodData
end BUFM.PositiveBG.FormTests
end

end


-- ArchimedeanBox
section


/-! # A closed box for the archimedean part of an adele
The realness of the coordinates is deduced from uniqueness of
coefficients in the complex basis of all embeddings. -/
noncomputable section
namespace BUFM.PositiveBG.FormTests.NumberBox
universe u
open NumberField
open scoped NumberField ComplexConjugate Classical
variable {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2400000

abbrev Row (K : Type u) [Field K] [NumberField K] := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

def expand (r : Row K → ℝ) (s : K →+* ℂ) : ℂ :=
  ∑ i, (r i : ℂ) * s (integralBasis K i)

theorem compatible (r : Row K → ℝ) (s : K →+* ℂ) :
    expand r ((starRingEnd ℂ).comp s) = conj (expand r s) := by
  simp [expand,map_sum]

theorem continuous_expand (s : K →+* ℂ) : Continuous (fun r : Row K → ℝ ↦ expand r s) :=
  continuous_finset_sum _ (fun i _ ↦
    (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)

theorem real_coords (x : (K →+* ℂ) → ℂ)
    (hx : ∀ s, x ((starRingEnd ℂ).comp s) = conj (x s)) : ∃ r : Row K → ℝ, expand r = x := by
  let b := canonicalEmbedding.latticeBasis K
  let c := b.equivFun x
  have unfoldB (y : Row K → ℂ) (s : K →+* ℂ) :
      b.equivFun.symm y s = ∑ i, y i * s (integralBasis K i) := by
    rw [Basis.equivFun_symm_apply,Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,b,canonicalEmbedding.latticeBasis_apply,
      canonicalEmbedding.apply_at]
  have hc (s : K →+* ℂ) : (∑ i, c i * s (integralBasis K i)) = x s := by
    rw [← unfoldB]
    exact congrFun (b.equivFun.symm_apply_apply x) s
  have e : (fun i ↦ conj (c i)) = c := by
    apply b.equivFun.symm.injective
    funext s
    rw [unfoldB,unfoldB,hc]
    have e' := congrArg (starRingEnd ℂ) (hc ((starRingEnd ℂ).comp s))
    rw [hx] at e'
    simpa only [map_sum,map_mul,RingHom.comp_apply,starRingEnd_self_apply] using e'
  refine ⟨fun i ↦ (c i).re,?_⟩
  funext s
  have he (i : Row K) : ((c i).re : ℂ) = c i :=
    Complex.conj_eq_iff_re.mp (congrFun e i)
  unfold expand
  simp only [he]
  exact hc s

theorem subtract (x : (K →+* ℂ) → ℂ)
    (hx : ∀ s, x ((starRingEnd ℂ).comp s) = conj (x s)) :
    ∃ (a : 𝓞 K) (r : Row K → ℝ), (∀ i, r i ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ s, x s - s (algebraMap (𝓞 K) K a) = expand r s := by
  obtain ⟨r,rfl⟩ := real_coords x hx
  refine ⟨∑ i, (⌊r i⌋ : 𝓞 K) * RingOfIntegers.basis K i,fun i ↦ Int.fract (r i),
    fun i ↦ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩
  intro s
  simp only [expand,map_sum,map_mul,map_intCast,integralBasis_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul,← Int.self_sub_floor,Complex.ofReal_sub,Complex.ofReal_intCast]

end BUFM.PositiveBG.FormTests.NumberBox
end

end


-- TraceDualCoordinates
section




/-! # Rationality detected by the archimedean trace dual of an integral basis -/

noncomputable section
namespace BUFM.PositiveBG.FormTests.NumberBox
universe u
open NumberField Module
open scoped NumberField Classical
variable {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 480000

abbrev Places (K : Type u) [Field K] [NumberField K] := K →ₐ[ℚ] ℂ

def pairing (x : Places K → ℂ) : ((K →+* ℂ) → ℂ) →ₗ[ℂ] ℂ where
  toFun y := ∑ s : Places K, x s * y s.toRingHom
  map_add' y z := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem pairing_at (x : Places K → ℂ) (s : Places K) :
    pairing x (Pi.single s.toRingHom 1) = x s := by
  change ∑ t : Places K, x t * (Pi.single s.toRingHom (1:ℂ) : (K →+* ℂ) → ℂ) t.toRingHom = _
  rw [Fintype.sum_eq_single s]
  · simp
  intro t ht
  rw [Pi.single_eq_of_ne (show t.toRingHom ≠ s.toRingHom from
    fun h ↦ ht (AlgHom.ext fun a ↦ DFunLike.congr_fun h a)),mul_zero]

theorem determined {x y : Places K → ℂ}
    (h : ∀ i, (∑ t : Places K, x t * t (integralBasis K i)) =
              (∑ t : Places K, y t * t (integralBasis K i))) : x = y := by
  have e : pairing x = pairing y := by
    apply (canonicalEmbedding.latticeBasis K).ext
    intro i
    rw [canonicalEmbedding.latticeBasis_apply]
    exact h i
  funext s
  rw [← pairing_at x s,e,pairing_at]

theorem rational {x : Places K → ℂ}
    (h : ∀ i, ∃ n : ℤ, (∑ s : Places K, x s * s (integralBasis K i)) = n) :
    ∃ a : K, x = fun s ↦ s a := by
  choose n hn using h
  let L := (integralBasis K).constr ℚ (fun i ↦ (n i : ℚ))
  let e := (Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)
  obtain ⟨a,ha⟩ := e.surjective L
  have ht (i : Row K) : Algebra.trace ℚ K (a * integralBasis K i) = (n i : ℚ) := by
    change e a (integralBasis K i) = _
    rw [ha]
    exact (integralBasis K).constr_basis ℚ (fun j ↦ (n j : ℚ)) i
  refine ⟨a,determined fun i ↦ ?_⟩
  rw [hn]
  have e₁ := trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=a * integralBasis K i)
  rw [ht] at e₁
  simpa only [Places, map_mul, eq_ratCast, Rat.cast_intCast] using e₁

theorem integer_of_exp {x : ℂ} (h : Complex.exp (-(x * (2 * Real.pi * Complex.I))) = 1) :
    ∃ n : ℤ, x = n := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨-n, mul_right_cancel₀ (show (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 from
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) ?_⟩
  rw [Int.cast_neg,neg_mul,← hn,neg_neg]

end BUFM.PositiveBG.FormTests.NumberBox
end

end


-- OnePointPeriod
section


/-! # The single point period in rank one -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open MeasureTheory Matrix
universe u
set_option maxHeartbeats 1400000

namespace PeriodData
variable {A G : Type u} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]
    {D : PeriodData A G} {V : Submodule C.{u} (Fn A G)}

theorem Forms.at_one (h : D.Forms V)
    (he : 1 ∈ D.U) (hu : ∀ u ∈ D.U, u = 1)
    (x : V) (g : A × G) (hx : eval x.val g ≠ 0) : h.Nonvanishing := by
  let e : D.Domain := D.proj ⟨1,he⟩
  have hq (y : D.Domain) : y = e := by
    induction y using Quot.inductionOn with
    | _ y => exact congrArg D.proj (Subtype.ext (hu y.val y.prop))
  haveI : Subsingleton D.Domain := ⟨fun a b ↦ (hq a).trans (hq b).symm⟩
  haveI : Finite D.Domain := inferInstance
  haveI : CompactSpace D.Domain := inferInstance
  let μ := Measure.dirac e
  refine ⟨inferInstance,μ,inferInstance,⟨?_⟩,x,g,?_⟩
  · intro a ha
    rw [show D.shift a ha = id from funext (fun t ↦ Subsingleton.elim _ _),Measure.map_id]
  · have hh : h.descend x g = fun _ ↦ D.weight x g ⟨1,he⟩ := by
      funext t
      rw [hq t]
      rfl
    rw [hh,integral_const]
    simpa [μ,weight] using mul_ne_zero (inv_ne_zero (D.nonzero 1)) hx

end PeriodData

variable {R S K : Type u} [CommRing R] [CommRing S] [CommRing K]
    [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]

local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem scalar_one (x : GL (Index.{u} 1) R) :
    ∃ u : Rˣ, x = Units.map (Matrix.scalar (Index.{u} 1)).toMonoidHom u := by
  let i : Index.{u} 1 := ⟨⟨0,by decide⟩⟩
  have he (x y : GL (Index.{u} 1) R) : x.val i i * y.val i i = (x*y).val i i := by
    rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i]
    · intro b _ hb
      exact (hb (Subsingleton.elim _ _)).elim
    exact fun hb ↦ (hb (Finset.mem_univ _)).elim
  let u : Rˣ := ⟨x.val i i,(x⁻¹).val i i,
    by rw [he,mul_inv_cancel,Units.val_one,one_apply_eq],
    by rw [he,inv_mul_cancel,Units.val_one,one_apply_eq]⟩
  refine ⟨u,Units.ext (Matrix.ext ?_)⟩
  intro j k
  rw [Subsingleton.elim j i,Subsingleton.elim k i]
  change x.val i i = Matrix.scalar _ u.val i i
  rw [Matrix.scalar_apply,diagonal_apply_eq]

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem UnitUpper.at_one {x : GL (Index.{u} 1) R} (hx : UnitUpper x) : x = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [Subsingleton.elim j i,hx.diagonal,Units.val_one,one_apply_eq]

namespace SplitPhase
variable (p : SplitPhase K R S)
theorem rank_one {V : Submodule C.{u} (Fn (Mat R 1) (Mat S 1))}
    (h : (p.unipotent 1).Forms V)
    (x : V) (g : Mat R 1 × Mat S 1) (hx : eval x.val g ≠ 0) : h.Nonvanishing :=
  h.at_one ⟨UnitUpper.one,UnitUpper.one⟩
    (fun _ hy ↦ Prod.ext hy.1.at_one hy.2.at_one) x g hx
end SplitPhase

end BUFM.PositiveBG.FormTests
end

end


-- CompactColumns
section




/-! # A finite-dimensional space of continuous functions on both compact factors -/
noncomputable section
namespace BUFM.CompactProduct
universe u
open scoped Classical
abbrev FieldC := ULift.{u} ℂ
variable {C D I : Type u} [Group C] [Group D] [TopologicalSpace C] [TopologicalSpace D]
  [ContinuousMul C] [ContinuousMul D]
    (B : Submodule FieldC.{u} (C → FieldC.{u})) (c : D → I)

/-- It suffices to control all left translates on the first factor and right
cosets on the second. The finite labels need not form a group. -/
def columns : Submodule FieldC.{u} (C × D → FieldC.{u}) where
  carrier := { f | Continuous (fun g ↦ (f g).down) ∧
    (∀ g : C × D, (fun a ↦ f (g*(a,1))) ∈ B) ∧
    ∀ (b : D) (a : C) (x y : D), c x = c y → f (a,b*x) = f (a,b*y) }
  zero_mem' := ⟨continuous_const,fun _ ↦ B.zero_mem,fun _ _ _ _ _ ↦ rfl⟩
  add_mem' {_ _} hf hg := ⟨hf.1.add hg.1,fun z ↦ B.add_mem (hf.2.1 z) (hg.2.1 z),
    fun b a x y e ↦ congrArg₂ (·+·) (hf.2.2 b a x y e) (hg.2.2 b a x y e)⟩
  smul_mem' k _ hf := ⟨continuous_const.mul hf.1,fun z ↦ B.smul_mem k (hf.2.1 z),
    fun b a x y e ↦ congrArg (k • ·) (hf.2.2 b a x y e)⟩

theorem stable (f : columns B c) (k : C × D) :
    (fun g ↦ f.val (k*g)) ∈ columns B c := by
  refine ⟨f.property.1.comp (continuous_const.mul continuous_id),?_,?_⟩
  · intro g
    simp only [← mul_assoc]
    exact f.property.2.1 _
  intro b a x y e
  change f.val (k.1*a,k.2*(b*x)) = f.val (k.1*a,k.2*(b*y))
  rw [← mul_assoc,← mul_assoc]
  exact f.property.2.2 (k.2*b) _ _ _ e

def sample (d : I → D) : columns B c →ₗ[FieldC.{u}] (I → B) where
  toFun f i := ⟨fun a ↦ f.val (a,d i),by
    have h := f.property.2.1 (1,d i)
    simpa only [Prod.mk_mul_mk,one_mul,mul_one] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The injective sampling map uses one coordinate per realized label. -/
theorem finite [Finite I] [FiniteDimensional FieldC.{u} B] :
    FiniteDimensional FieldC.{u} (columns B c) := by
  let d (i : Set.range c) := i.property.choose
  let e (i : I) := if hi : i ∈ Set.range c then d ⟨i,hi⟩ else 1
  have he (x : D) : c (e (c x)) = c x := by
    rw [show e (c x) = d ⟨c x,Set.mem_range_self x⟩ from dif_pos (Set.mem_range_self x)]
    exact (Set.mem_range_self x).choose_spec
  apply FiniteDimensional.of_injective (sample B c e)
  intro f g hfg
  apply Subtype.ext
  funext z
  rcases z with ⟨a,x⟩
  have h (v : columns B c) : v.val (a,e (c x)) = v.val (a,x) := by
    simpa only [one_mul] using v.property.2.2 1 a _ _ (he x)
  rw [← h f,← h g]
  exact congrFun (congrArg Subtype.val (congrFun hfg (c x))) a

end BUFM.CompactProduct
end

end


-- CompactDualAction
section



/-! # The continuous finite-dimensional representation cut out by the columns -/
noncomputable section
namespace BUFM.CompactProduct
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000
open Module
variable {J : Type u} [Group J]
  (E : Submodule FieldC.{u} (J → FieldC.{u}))

def atPoint (a : J) : Dual FieldC.{u} E :=
  (LinearMap.proj a).comp E.subtype

theorem span [FiniteDimensional FieldC.{u} E] :
    Submodule.span FieldC.{u} (Set.range (atPoint E)) = ⊤ := by
  let W := Submodule.span FieldC.{u} (Set.range (atPoint E))
  haveI : FiniteDimensional FieldC.{u} (Dual FieldC.{u} E) := by infer_instance
  haveI : FiniteDimensional FieldC.{u} W := Module.Finite.of_injective W.subtype W.injective_subtype
  have he : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    apply Subtype.ext
    funext a
    exact (Submodule.mem_dualCoannihilator f).mp hf (atPoint E a)
      (Submodule.subset_span (Set.mem_range_self a))
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W),he,Submodule.dualAnnihilator_bot]

def LeftStable : Prop := ∀ (f : E) (g : J), (fun a ↦ f.val (g*a)) ∈ E

variable {E} (hs : LeftStable E)

def left (g : J) : Module.End FieldC.{u} E where
  toFun f := ⟨fun a ↦ f.val (g*a),hs f g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dual action, in the order for right translation of forms. -/
def representation : J →* Module.End FieldC.{u} (Dual FieldC.{u} E) where
  toFun g := (left hs g).dualMap
  map_one' := by
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro f
    change l (left hs 1 f) = l f
    congr 1
    apply Subtype.ext
    funext a
    exact congrArg f.val (one_mul a)
  map_mul' g h := by
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro f
    change l (left hs (g*h) f) = l (left hs h (left hs g f))
    congr 1
    apply Subtype.ext
    funext a
    exact congrArg f.val (mul_assoc g h a)

theorem moves_point (g x : J) : representation hs g (atPoint E x) = atPoint E (g*x) := rfl

theorem matrix_coefficients [FiniteDimensional FieldC.{u} E]
    [TopologicalSpace J] [ContinuousMul J]
    (hf : ∀ f : E, Continuous (fun g ↦ (f.val g).down)) (x : Dual FieldC.{u} E)
    (l : Dual FieldC.{u} (Dual FieldC.{u} E)) :
    Continuous (fun g ↦ (l (representation hs g x)).down) := by
  obtain ⟨f,rfl⟩ := (Module.evalEquiv FieldC.{u} E).surjective l
  let T : Submodule FieldC.{u} (Dual FieldC.{u} E) :=
    { carrier := {y | Continuous (fun g ↦ (y (left hs g f)).down)}
      zero_mem' := continuous_const
      add_mem' := fun hx hy ↦ hx.add hy
      smul_mem' := fun c _ hy ↦ (continuous_const (y:=c.down)).mul hy }
  have ht : ⊤ ≤ T := by
    rw [← span E]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact (hf f).comp (continuous_id.mul continuous_const)
  exact ht (show x ∈ (⊤ : Submodule FieldC.{u} _) from trivial)

end BUFM.CompactProduct
end

end


-- RationalFrequencyRow
section



/-! # A rational change of basis with one prescribed nonzero row -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)

variable {K : Type u} [Field K] {m : ℕ} {p : Index.{u} n} {b : Index.{u} n → K}

theorem pivot_vector (hp : idx p < m) (hb : ∀ i, m ≤ idx i → b i = 0) (h : b ≠ 0) :
    ∃ u : Index.{u} n → K, u p = 1 ∧ (∀ i, m ≤ idx i → u i = 0) ∧ b ⬝ᵥ u ≠ 0 := by
  by_cases he : b p = 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change b i ≠ 0 at hi
    have he' : p ≠ i := fun e ↦ hi (e ▸ he)
    refine ⟨Pi.single p 1 + Pi.single i 1,by simp [he'],?_,?_⟩
    · intro k hk
      have hn : k ≠ p := fun e ↦ not_le.mpr hp (e ▸ hk)
      have hn' : k ≠ i := fun e ↦ hi (hb i (e ▸ hk))
      simp [hn,hn']
    · rwa [dotProduct_add,dotProduct_single_one,dotProduct_single_one,he,zero_add]
  refine ⟨Pi.single p 1,Pi.single_eq_same _ _,?_,by rwa [dotProduct_single_one]⟩
  intro i hi
  exact Pi.single_eq_of_ne (show i ≠ p from fun e ↦ not_le.mpr hp (e ▸ hi)) _

theorem prescribed_row (hp : idx p < m) (hb : ∀ i, m ≤ idx i → b i = 0) (h : b ≠ 0) :
    ∃ g : Mat K n, Active m g ∧ ∀ i, g.val p i = b i := by
  obtain ⟨u,hu,hs,hn⟩ := pivot_vector hp hb h
  let v := b - Pi.single p (1:K)
  let M := 1 + replicateCol Unit u * replicateRow Unit v
  have hd : M.det ≠ 0 := by
    unfold M v
    rw [det_one_add_replicateCol_mul_replicateRow,sub_dotProduct,single_dotProduct,
      one_mul,hu,add_sub_cancel]
    exact hn
  let g := GeneralLinearGroup.mkOfDetNeZero M hd
  have he (i k) : g.val i k =
      (1 : Matrix (Index.{u} n) (Index.{u} n) K) i k + u i * v k := by
    change M i k = _
    simp [M,Matrix.mul_apply]
  refine ⟨g,?_,?_⟩
  · intro i k hik
    rw [he]
    rcases hik with h'|h'
    · rw [hs i h',zero_mul,add_zero]
    have hv : v k = 0 := by
      have hc : k ≠ p := fun e ↦ not_le.mpr hp (e ▸ h')
      unfold v
      rw [Pi.sub_apply,hb k h',Pi.single_eq_of_ne hc,sub_zero]
    rw [hv,mul_zero,add_zero]
  intro i
  by_cases e : p = i
  · subst i
    simp [he,hu,v]
  simp [he,hu,v,e,Ne.symm e]

end BUFM.Fourier
end

end


-- RectCoordinates
section


/-! # Additive coordinates on a rectangular unipotent radical -/
noncomputable section
namespace BUFM.PositiveBG.FormTests.Rectangle
open Matrix
open scoped Classical
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
set_option maxHeartbeats 1400000

variable (s : Set (Index.{u} n))
abbrev Grid := ↥s × ↥sᶜ
abbrev Table (R : Type u) := Grid s → R

def block (x : Table s R) : Matrix (Index.{u} n) (Index.{u} n) R :=
  Matrix.of fun i j ↦ if hi : i ∈ s then if hj : j ∈ sᶜ then x (⟨i,hi⟩,⟨j,hj⟩) else 0 else 0

theorem off (x : Table s R) (i j : Index.{u} n) (h : i ∉ s ∨ j ∈ s) :
    block s x i j = 0 := by
  rcases h with h|h <;> simp [block,h]

theorem square (x y : Table s R) : block s x * block s y = 0 := by
  ext i j
  rw [mul_apply,zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k ∈ s
  · rw [off _ _ _ _ (.inr hk),zero_mul]
  rw [off _ _ k _ (.inl hk),mul_zero]

theorem plus (x y : Table s R) : block s (x+y) = block s x + block s y := by
  ext i j
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [block,hi,hj]

def fill (x : Table s R) : GL (Index.{u} n) R :=
  ⟨1 + block s x,1 - block s x,by
    rw [Matrix.mul_sub,mul_one,Matrix.add_mul,one_mul,square,add_zero,add_sub_cancel_right],
    by rw [Matrix.sub_mul,one_mul,Matrix.mul_add,mul_one,square,add_zero,add_sub_cancel_right]⟩

theorem add (x y : Table s R) : fill s (x+y) = fill s x * fill s y := by
  apply Units.ext
  change 1 + block s (x+y) = (1 + block s x) * (1 + block s y)
  rw [plus,Matrix.add_mul,one_mul,Matrix.mul_add,mul_one,square,add_zero,add_assoc,add_comm (block s y)]

def read (g : GL (Index.{u} n) R) : Table s R := fun p ↦ (g.val-1) p.1.val p.2.val

theorem read_fill (x : Table s R) : read s (fill s x) = x := by
  funext p
  change (1+block s x-1) p.1.val p.2.val = _
  rw [add_sub_cancel_left]
  simp only [block,of_apply,dif_pos p.1.property,dif_pos p.2.property]

theorem fill_read {g : GL (Index.{u} n) R}
    (h : ∀ i j, (i ∉ s ∨ j ∈ s) → (g.val-1) i j = 0) : fill s (read s g) = g := by
  apply Units.ext
  have he : block s (read s g) = g.val-1 := by
    ext i j
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ sᶜ
      · simp only [block,of_apply,dif_pos hi,dif_pos hj,read]
      have h' : j ∈ s := by simpa using hj
      rw [off s _ _ _ (.inr h'), h _ _ (.inr h')]
    rw [off s _ _ _ (.inl hi),h _ _ (.inl hi)]
  change 1 + block s (read s g) = _
  rw [he,add_sub_cancel]

theorem support (x : Table s R) (i j : Index.{u} n) (h : i ∉ s ∨ j ∈ s) :
    ((fill s x).val-1) i j = 0 := by
  change (1+block s x-1) i j = _
  rw [add_sub_cancel_left]
  exact off s x i j h

theorem natural (f : R →+* S) (x : Table s R) :
    GeneralLinearGroup.map f (fill s x) = fill s (fun j ↦ f (x j)) := by
  apply Units.ext
  ext i j
  change f ((1+block s x) i j) = (1+block s (fun j ↦ f (x j))) i j
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [block,hi,hj,one_apply,apply_ite f]

theorem cont [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (fill s : Table s R → _) := by
  have h : Continuous (block s : Table s R → _) := by
    apply continuous_matrix
    intro i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp only [block,of_apply,Set.mem_compl_iff,
      hi,hj,not_true_eq_false,not_false_eq_true,dite_false,dite_true] <;>
      first | exact continuous_apply _ | exact continuous_const
  exact Units.continuous_iff.mpr ⟨continuous_const.add h,continuous_const.sub h⟩

end BUFM.PositiveBG.FormTests.Rectangle
end

end


-- SuperdiagonalFiltration
section


/-! # The superdiagonal filtration of a unitriangular group

The proof works over arbitrary commutative rings. In particular the
filtration can be used on both factors of the adelic group.
-/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
universe u
variable {R : Type u} [CommRing R] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
set_option maxHeartbeats 1200000
open SplitPhase
namespace UnitUpper
variable {g h : Mat R n}

theorem inv (hg : UnitUpper g) : UnitUpper g⁻¹ := by
  have eq (k : ℕ) : ∀ i j : Index.{u} n, j.down.val < k → j.down.val ≤ i.down.val →
      (g⁻¹).val i j = (1 : Matrix _ _ R) i j := by
    induction k with
    | zero => intro i j hj; omega
    | succ k ih =>
      intro i j hj hji
      have ev : (g⁻¹).val * g.val = 1 := g.inv_val
      rw [← ev]
      rw [Matrix.mul_apply,Finset.sum_eq_single j,hg.diagonal,mul_one]
      · intro t _ ht
        rcases lt_or_gt_of_ne ht with hl|hl
        · have htl : t.down.val < j.down.val := hl
          have hti : t < i := show t.down.val < i.down.val by omega
          rw [ih i t (by omega) (by omega),Matrix.one_apply_ne (ne_of_gt hti),zero_mul]
        rw [hg.below _ _ hl,mul_zero]
      simp
  constructor
  · intro i j hj
    rw [eq n i j j.down.isLt (show j ≤ i from hj.le),Matrix.one_apply_ne (ne_of_gt hj)]
  intro i
  rw [eq n i i i.down.isLt le_rfl,Matrix.one_apply_eq]

abbrev Square (R : Type u) (n : ℕ) := Matrix (Index.{u} n) (Index.{u} n) R

def Band (a : Square R n) (d : ℕ) : Prop :=
  ∀ i j, j.down.val < i.down.val + d → a i j = 0

variable {a b : Square R n} {d e : ℕ}

theorem Band.lower (ha : Band a d) (he : e ≤ d) : Band a e :=
  fun i j h ↦ ha i j (by omega)

theorem Band.mul (ha : Band a d) (hb : Band b e) : Band (a*b) (d+e) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases ht : t.down.val < i.down.val + d
  · rw [ha i t ht,zero_mul]
  rw [hb t j (by omega),mul_zero]

theorem Band.sub (ha : Band a d) (hb : Band b d) : Band (a-b) d := by
  intro i j h
  rw [Matrix.sub_apply,ha i j h,hb i j h,sub_self]

theorem plain (hg : UnitUpper g) : Band g.val 0 :=
  fun i j h ↦ hg.below i j h

def step (g : Mat R n) (d : ℕ) : Prop := Band (g.val - 1) (d+1)

theorem initial (hg : UnitUpper g) : step g 0 := by
  intro i j h
  have hle : j ≤ i := show j.down.val ≤ i.down.val by omega
  rw [Matrix.sub_apply]
  rcases lt_or_eq_of_le hle with hl|rfl
  · rw [hg.below _ _ hl,Matrix.one_apply_ne (ne_of_gt hl),sub_self]
  rw [hg.diagonal,Matrix.one_apply_eq,sub_self]

theorem step.down (hg : step g (d+1)) : step g d := Band.lower hg (by omega)

theorem step.last (hg : step g n) : g = 1 := by
  apply Units.ext
  ext i j
  exact sub_eq_zero.mp (hg i j (by have := j.down.isLt; omega))

theorem step.commutator (a : UnitUpper g) (b : UnitUpper h)
    (hg : step g d) (hh : step h d) : step (g*h*(h*g)⁻¹) (d+1) := by
  have val : (g*h*(h*g)⁻¹).val - 1 =
      ((g.val-1)*(h.val-1) - (h.val-1)*(g.val-1)) * ((h*g)⁻¹).val := by
    have e : (g.val-1)*(h.val-1) - (h.val-1)*(g.val-1) =
        g.val*h.val - h.val*g.val := by
      simp only [sub_mul,mul_sub,mul_one,one_mul]
      abel
    rw [e,sub_mul,← Units.val_mul,← Units.val_mul,← Units.val_mul,← Units.val_mul,mul_inv_cancel]
    rfl
  unfold step
  rw [val]
  have hb := Band.sub (Band.mul hg hh) (Band.mul hh hg)
  exact (hb.mul (b.mul a).inv.plain).lower (by omega)

end UnitUpper
end BUFM.PositiveBG.FormTests
end

end


-- UnipotentHausdorff
section



/-! # Separation of the rational left-orbit space -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix Set Topology
universe u

namespace PeriodData
variable {A G : Type u} [Group A] [Group G]
  [TopologicalSpace A] [TopologicalSpace G] [ContinuousMul A] [ContinuousMul G]
  (D : PeriodData A G) (he : Equivalence D.Rel)
include he

theorem proj_iff (x y : D.U) : D.proj x = D.proj y ↔ D.Rel x y :=
  Quot.eq.trans he.eqvGen_iff

theorem proj_open : IsOpenMap D.proj := by
  intro s hs
  let act (r : D.R) (x : D.U) : D.U :=
    ⟨r.val*x.val,D.mul (D.sub r.property) x.property⟩
  have hc (r : D.R) : Continuous (act r) :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have eq : D.proj ⁻¹' (D.proj '' s) = ⋃ r, act r ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨r,hr,heq⟩ := (D.proj_iff he _ _).mp hxy.symm
      exact mem_iUnion.mpr ⟨⟨r,hr⟩, show act ⟨r,hr⟩ x ∈ s from (Subtype.ext heq : act ⟨r,hr⟩ x = y).symm ▸ hy⟩
    intro hx
    obtain ⟨r,hr⟩ := mem_iUnion.mp hx
    exact ⟨act r x,hr,((D.proj_iff he _ _).mpr ⟨r.val,r.property,rfl⟩).symm⟩
  have hq : IsQuotientMap D.proj := isQuotientMap_quot_mk
  rw [← hq.isOpen_preimage,eq]
  exact isOpen_iUnion fun r ↦ hs.preimage (hc r)

theorem separated (hc : IsClosed {x : D.U × D.U | D.Rel x.1 x.2}) : T2Space D.Domain := by
  have hq : IsQuotientMap D.proj := isQuotientMap_quot_mk
  have hqq := ((D.proj_open he).prodMap (D.proj_open he)).isQuotientMap
    (hq.continuous.prodMap hq.continuous) (hq.surjective.prodMap hq.surjective)
  rw [t2_iff_isClosed_diagonal,← hqq.isClosed_preimage]
  have eq : Prod.map D.proj D.proj ⁻¹' Set.diagonal _ = {x : D.U × D.U | D.Rel x.1 x.2} :=
    Set.ext fun x ↦ D.proj_iff he x.1 x.2
  rwa [eq]

end PeriodData

variable {K R S : Type u} [CommRing K] [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
set_option maxHeartbeats 1800000
namespace SplitPhase
variable [TopologicalSpace R] [TopologicalSpace S]
  [IsTopologicalRing R] [IsTopologicalRing S] (p : SplitPhase K R S)

theorem equivalence (n : ℕ) : Equivalence (p.unipotent n).Rel := by
  constructor
  · intro x
    exact ⟨1,⟨1,UnitUpper.one,Prod.ext (map_one _) (map_one _)⟩,one_mul _⟩
  · rintro x y ⟨_,⟨a,ha,rfl⟩,hxy⟩
    refine ⟨(p.diagonal a)⁻¹,⟨a⁻¹,ha.inv,Prod.ext (map_inv _ _) (map_inv _ _)⟩,?_⟩
    rw [← hxy,inv_mul_cancel_left]
  rintro x y z ⟨_,⟨a,ha,rfl⟩,hxy⟩ ⟨_,⟨b,hb,rfl⟩,hyz⟩
  refine ⟨p.diagonal b*p.diagonal a,⟨b*a,hb.mul ha,Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩,?_⟩
  rw [mul_assoc,hxy,hyz]

def principal (p : SplitPhase K R S) : Set (R × S) := Set.range fun a ↦ (p.left a,p.right a)

theorem test_rel (x y : (p.unipotent n).U) :
    (p.unipotent n).Rel x y ↔ ∀ c : Cells.{u} n, vec (y.val*x.val⁻¹) c ∈ p.principal := by
  constructor
  · rintro ⟨_,⟨a,_,rfl⟩,ha⟩ c
    rw [← ha,mul_inv_cancel_right]
    exact ⟨a.val c.1 c.2,rfl⟩
  intro h
  unfold principal at h
  choose t ht using h
  let v := y.val*x.val⁻¹
  have hv : v ∈ (p.unipotent n).U := ⟨y.property.1.mul x.property.1.inv,
    y.property.2.mul x.property.2.inv⟩
  refine ⟨v,⟨fill t,upper_fill _,?_⟩,inv_mul_cancel_right _ _⟩
  have comp {T : Type u} [CommRing T] (f : K →+* T) {a : Mat T n} (ha : UnitUpper a)
      (he : ∀ i j, f (t (i,j)) = a.val i j) : GeneralLinearGroup.map f (fill t) = a := by
    let u := fun c ↦ f (t c)
    refine (fill_eq u ((upper_fill t).map f) ?_).symm.trans (fill_eq u ha (fun i j _ ↦ he i j))
    intro i j hij
    change f (t (i,j)) = f (upper t i j)
    rw [upper,of_apply,if_pos hij]
  exact Prod.ext (comp p.left hv.1 (fun i j ↦ congrArg Prod.fst (ht (i,j))))
    (comp p.right hv.2 (fun i j ↦ congrArg Prod.snd (ht (i,j))))

theorem hausdorff (h : IsClosed p.principal) (n : ℕ) : T2Space (p.unipotent n).Domain := by
  apply PeriodData.separated _ (p.equivalence n)
  simp only [p.test_rel, setOf_forall]
  apply isClosed_iInter
  intro c
  apply h.preimage
  have hc : Continuous (fun x : (p.unipotent n).U × (p.unipotent n).U ↦ x.2.val * x.1.val⁻¹) :=
    (continuous_subtype_val.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst).inv
  exact ((Units.continuous_val.comp hc.fst).matrix_elem c.1 c.2).prodMk
    ((Units.continuous_val.comp hc.snd).matrix_elem c.1 c.2)

end SplitPhase
end BUFM.PositiveBG.FormTests
end

end


-- VisibleEntries
section


/-! # Visible columns in a unipotent product -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)

def Agree (m : ℕ) (g h : Mat R n) : Prop :=
  ∀ a b, idx b < m → g.val a b = h.val a b

def Seen (j : Index.{u} n) (s : ℕ) (g h : Mat R n) : Prop :=
  Agree (idx j) g h ∧ ∀ a, s ≤ idx a → g.val a j = h.val a j

variable {j : Index.{u} n} {s : ℕ} {g h : Mat R n}

theorem Agree.mul (e : Agree s g h) (k : Mat R n) : Agree s (k * g) (k * h) := by
  intro a b hb
  rw [Units.val_mul,Units.val_mul,Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (k.val a i * ·) (e _ b hb)

theorem agree_one (hg : UnitUpper g) : Agree 1 g 1 := by
  intro a b hb
  by_cases he : a = b
  · subst b
    exact (hg.diagonal a).trans (Matrix.one_apply_eq _).symm
  have hl : idx b < idx a := by
    have hn : idx a ≠ idx b := fun h' ↦ he (index_eq h')
    omega
  exact (hg.below a b hl).trans (Matrix.one_apply_ne he).symm

theorem last_seen (hg : UnitUpper g) (hh : UnitUpper h) (e : Agree (idx j) g h) :
    Seen j (idx j) g h := by
  refine ⟨e, fun a ha ↦ ?_⟩
  rcases ha.eq_or_lt with he|he
  · rw [index_eq he,hg.diagonal,hh.diagonal]
  rw [hg.below _ _ he,hh.below _ _ he]

theorem Seen.adjust (e : Seen j s g h) (hg : UnitUpper g) (hh : UnitUpper h) :
    ∃ v, Agree (idx j+1) (column j s v * g) h := by
  let v := fun a ↦ h.val a j - g.val a j
  refine ⟨v,fun a b hb ↦ ?_⟩
  rw [col_left]
  rcases Nat.lt_succ_iff.mp hb |>.eq_or_lt with he|he
  · rw [index_eq he,hg.diagonal,mul_one]
    by_cases ha : idx a < s ∧ idx a < idx j
    · simp only [if_pos ha,v,add_sub_cancel]
    rw [if_neg ha,add_zero]
    rcases le_or_gt s (idx a) with hs|hs
    · exact e.2 _ hs
    exact (last_seen hg hh e.1).2 _ (le_of_not_gt (fun h₀ ↦ ha ⟨hs,h₀⟩))
  rw [hg.below j b he,mul_zero,ite_self,add_zero,e.1 a b he]

/-- An adjacent step meets the same visible coordinates on the two sides.
Only rows strictly above the next coordinate can change. -/
theorem seen_commutator (hg : UnitUpper g) (hs : s < idx j) (x : Index.{u} n → R) :
    Seen j s (column j (s+1) x * g) (g * column j (s+1) x) := by
  constructor
  · intro a b hb
    have he : b ≠ j := fun h ↦ (ne_of_lt hb) (congrArg idx h)
    rw [col_left,col_right,if_neg he,hg.below j b hb,mul_zero,ite_self]
  intro a ha
  rw [col_left,col_right,if_pos rfl,hg.diagonal,mul_one,Finset.sum_eq_single a,hg.diagonal,one_mul]
  · intro k _ hk
    split
    · rename_i he
      have hne : idx k ≠ idx a := fun e ↦ hk (index_eq e)
      have hl : idx k < idx a := by omega
      rw [hg.below a k hl,zero_mul]
    rfl
  · simp

end BUFM.Fourier
end

end


-- PrimeCharacters
section



/-! # Characters of a quotient detected by a character of prime exponent -/
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms
universe u

theorem root_powers {p : ℕ} (hp : p.Prime) {a b : ℂˣ} (ha : a ^ p = 1)
    (hn : a ≠ 1) (hb : b ^ p = 1) : ∃ i : ℕ, a ^ i = b := by
  letI : Fact p.Prime := ⟨hp⟩
  have r : IsPrimitiveRoot a p :=
    (orderOf_eq_prime ha hn : orderOf a = p) ▸ IsPrimitiveRoot.orderOf a
  obtain ⟨i,_,hi⟩ := r.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity p b).mpr hb)
  exact ⟨i,hi⟩

theorem generated_by_every_nontrivial {G : Type u} [Group G] {p : ℕ} (hp : p.Prime)
    {C D : G →* ℂˣ} (h : ∀ x, C x ^ p = 1) (hker : ∀ x, C x = 1 → D x = 1)
    (hne : D ≠ 1) : ∃ m : ℕ, ∀ x, D x ^ (m+1) = C x := by
  obtain ⟨a,ha⟩ : ∃ a, D a ≠ 1 := by
    by_contra! he
    exact hne (MonoidHom.ext he)
  have ha' : C a ≠ 1 := fun e ↦ ha (hker a e)
  have hda : D a ^ p = 1 := by
    rw [← map_pow]
    apply hker
    rw [map_pow,h]
  obtain ⟨m,hm⟩ := root_powers hp hda ha (h a)
  cases m with
  | zero => exact (ha' ((pow_zero _).symm.trans hm).symm).elim
  | succ m =>
    refine ⟨m,?_⟩
    intro x
    obtain ⟨k,hk⟩ := root_powers hp (h a) ha' (h x)
    have he : D a ^ k = D x := by
      apply div_eq_one.mp
      rw [← map_pow,← map_div]
      apply hker
      rw [map_div,map_pow,hk,div_self']
    rw [← he,← pow_mul,Nat.mul_comm,pow_mul,hm,hk]

end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms
end

end


-- CuspMultiplicityRange
section



/-! # Two nonzero maps in a line have the same range -/

noncomputable section
namespace BUFM.CuspMultiplicity
open Module
variable {E A B : Type*} [Field E] [AddCommGroup A] [AddCommGroup B]
  [Module E A] [Module E B] {M : Submodule E (A →ₗ[E] B)}

theorem range_smul {T : A →ₗ[E] B} {a : E} (ha : a ≠ 0) :
    LinearMap.range (a • T) = LinearMap.range T := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨a • y,map_smul T a y⟩
  rintro ⟨y,rfl⟩
  refine ⟨a⁻¹ • y,?_⟩
  rw [LinearMap.smul_apply, map_smul,smul_inv_smul₀ ha]

theorem same_range (h : Module.rank E M ≤ 1)
    {T U : A →ₗ[E] B} (ht : T ∈ M) (hu : U ∈ M) (nt : T ≠ 0) (nu : U ≠ 0) :
    LinearMap.range T = LinearMap.range U := by
  obtain ⟨W,_,he⟩ := (rank_submodule_le_one_iff M).mp h
  obtain ⟨t,et⟩ := Submodule.mem_span_singleton.mp (he ht)
  obtain ⟨u,eu⟩ := Submodule.mem_span_singleton.mp (he hu)
  have tn : t ≠ 0 := by
    rintro rfl
    exact nt (et.symm.trans (zero_smul _ _))
  have un : u ≠ 0 := by
    rintro rfl
    exact nu (eu.symm.trans (zero_smul _ _))
  rw [← et,← eu, range_smul tn,range_smul un]

end BUFM.CuspMultiplicity
end

end


-- SimpleTypeMultiplicities
section





/-! # Finite multiplicity from irreducible finite-dimensional representations -/
noncomputable section
namespace BUFM.PositiveBG.CompactMultiplicity
open Module LinearMap
open scoped Classical
universe u
set_option maxHeartbeats 1500000

variable {k J V I : Type u} [Field k] [Group J] [AddCommGroup V] [Module k V]
    {E : Type u} [AddCommGroup E] [Module k E]
    (ev : I → V →ₗ[k] k) (right : J → I → I)
    (P : (J → k) → Prop)

def coefficients (b : J →* Module.End k E) : Prop :=
  ∀ (z : E) (l : E →ₗ[k] k), P (fun j ↦ l (b j z))

def stable (b : J →* Module.End k E) (S : Submodule k E) : Prop :=
  ∀ j, ∀ z ∈ S, b j z ∈ S

def simple (b : J →* Module.End k E) : Prop :=
  ∀ S : Submodule k E, stable b S → S = ⊥ ∨ S = ⊤

def intertwiners (b : J →* Module.End k E) : Submodule k (E →ₗ[k] V) where
  carrier := {T | ∀ j z i, ev i (T (b j z)) = ev (right j i) (T z)}
  zero_mem' := by intro j z i; simp
  add_mem' := by
    intro T U hT hU j z i
    simp only [LinearMap.add_apply,map_add,hT j z i,hU j z i]
  smul_mem' := by
    intro c T hT j z i
    simp only [LinearMap.smul_apply,map_smul,hT j z i]

/-- The hypothesis is just finite multiplicity for each simple type. -/
def onSimple : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module k E] [FiniteDimensional k E] [Nontrivial E]
    (b : J →* Module.End k E), coefficients P b → simple b →
      FiniteDimensional k (intertwiners ev right b)

variable {b : J →* Module.End k E} {S : Submodule k E}

namespace stable
variable (h : stable b S)

def part : J →* Module.End k S where
  toFun j := (b j).restrict (h j)
  map_one' := by
    ext z
    simp
  map_mul' i j := by
    ext z
    simp

def factor : J →* Module.End k (E ⧸ S) where
  toFun j := S.mapQ S (b j) (h j)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := S.mkQ_surjective x
    change S.mkQ (b 1 z) = S.mkQ z
    rw [map_one]; rfl
  map_mul' i j := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := S.mkQ_surjective x
    change S.mkQ (b (i*j) z) = S.mkQ (b i (b j z))
    rw [map_mul]; rfl

theorem part_coefficients (hb : coefficients P b) : coefficients P h.part := by
  intro z l
  obtain ⟨L,hl⟩ := l.exists_extend
  rw [← hl]
  exact hb z.val L

theorem factor_coefficients (hb : coefficients P b) : coefficients P h.factor := by
  intro z l
  obtain ⟨y,rfl⟩ := S.mkQ_surjective z
  exact hb y (l.comp S.mkQ)

def restrict : intertwiners ev right b →ₗ[k] intertwiners ev right h.part where
  toFun T := ⟨T.val.comp S.subtype,fun j z i ↦ T.property j z.val i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inflate : intertwiners ev right h.factor →ₗ[k] intertwiners ev right b where
  toFun T := ⟨T.val.comp S.mkQ,fun j z i ↦ T.property j (S.mkQ z) i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction is only used on its image. No splitting hypothesis. -/
theorem kernel :
    LinearMap.ker (h.restrict ev right) = LinearMap.range (h.inflate ev right) := by
  apply le_antisymm
  · intro T hT
    have e : (h.restrict ev right) T = 0 := hT
    have hk : S ≤ LinearMap.ker T.val := by
      intro z hz
      exact congrArg (fun f : intertwiners ev right h.part ↦ f.val ⟨z,hz⟩) e
    let U := S.liftQ T.val hk
    have hu : U ∈ intertwiners ev right h.factor := by
      intro j z i
      obtain ⟨y,rfl⟩ := S.mkQ_surjective z
      exact T.property j y i
    exact ⟨⟨U,hu⟩,rfl⟩
  · rintro _ ⟨T,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change T.val (S.mkQ z.val) = 0
    rw [show S.mkQ z.val = 0 from LinearMap.mem_ker.mp (by
      rw [Submodule.ker_mkQ]
      exact z.property),map_zero]

theorem finite (hp : FiniteDimensional k (intertwiners ev right h.part))
    (hq : FiniteDimensional k (intertwiners ev right h.factor)) :
    FiniteDimensional k (intertwiners ev right b) := by
  letI := hp
  letI := hq
  let r := h.restrict ev right
  haveI : FiniteDimensional k (LinearMap.ker r) := by
    rw [show LinearMap.ker r = _ from h.kernel ev right]
    exact Module.Finite.range _
  haveI : FiniteDimensional k ((intertwiners ev right b) ⧸ (LinearMap.ker r)) :=
    FiniteDimensional.of_injective (V₂:=LinearMap.range r) r.quotKerEquivRange.toLinearMap r.quotKerEquivRange.injective
  exact Module.Finite.of_submodule_quotient (LinearMap.ker r)

end stable

theorem reduce_dimension (hs : onSimple ev right P) (d : ℕ)
    (E : Type u) [AddCommGroup E] [Module k E] [FiniteDimensional k E] (hd : finrank k E ≤ d)
    (b : J →* Module.End k E) (hb : coefficients P b) :
    FiniteDimensional k (intertwiners ev right b) := by
  induction d generalizing E with
  | zero =>
    haveI : Subsingleton E := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    haveI : Subsingleton (E →ₗ[k] V) := ⟨fun f g ↦ LinearMap.ext fun z ↦ by
      rw [Subsingleton.elim z 0,map_zero,map_zero]⟩
    infer_instance
  | succ d ih =>
    cases subsingleton_or_nontrivial E with
    | inl h =>
      haveI : Subsingleton (E →ₗ[k] V) := ⟨fun f g ↦ LinearMap.ext fun z ↦ by
        rw [Subsingleton.elim z 0,map_zero,map_zero]⟩
      infer_instance
    | inr h =>
      by_cases he : simple b
      · exact hs E b hb he
      · unfold simple at he
        push_neg at he
        obtain ⟨S,hstab,hbot,htop⟩ := he
        have ha := Submodule.finrank_lt htop
        have hb' := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
        rw [finrank_bot] at hb'
        have hc := S.finrank_quotient_add_finrank
        exact hstab.finite ev right
          (ih S (by omega) _ (hstab.part_coefficients P hb))
          (ih (E ⧸ S) (by omega) _ (hstab.factor_coefficients P hb))

theorem onSimple.all (h : onSimple ev right P) [FiniteDimensional k E]
    (hb : coefficients P b) : FiniteDimensional k (intertwiners ev right b) :=
  reduce_dimension ev right P h (finrank k E) E le_rfl b hb

def evaluation (b : J →* Module.End k E) (z : E) :
    intertwiners ev right b →ₗ[k] V where
  toFun T := T.val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onSimple.evaluations (h : onSimple ev right P) [FiniteDimensional k E]
    (hb : coefficients P b) (z : E) (W : Submodule k V)
    (hw : ∀ x ∈ W, ∃ T ∈ intertwiners ev right b, T z = x) :
    FiniteDimensional k W := by
  haveI := h.all ev right P hb
  have he : W ≤ LinearMap.range (evaluation ev right b z) := by
    intro x hx
    obtain ⟨T,hT,e⟩ := hw x hx
    exact ⟨⟨T,hT⟩,e⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)

theorem simple.inj (hs : simple b) {z : E} (hz : z ≠ 0)
    (hsep : ∀ x : V, (∀ i, ev i x = 0) → x = 0) :
    Function.Injective (evaluation ev right b z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro T ht
  have hv : stable b (LinearMap.ker T.val) := by
    intro j x hx
    apply hsep
    intro i
    rw [T.property j x i,LinearMap.mem_ker.mp hx,map_zero]
  rcases hs _ hv with h|h
  · have he : z ∈ LinearMap.ker T.val := ht
    rw [h, Submodule.mem_bot] at he
    exact (hz he).elim
  · exact Subtype.ext (LinearMap.ker_eq_top.mp h)

end BUFM.PositiveBG.CompactMultiplicity
end

end
