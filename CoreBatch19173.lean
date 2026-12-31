import CoreBatch19162


-- KMDifference
section

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
namespace Lattice
open scoped ContDiff
variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : A → E}

lemma increments_commute (ts : List A) (t : A) (f : A → E) :
    increment ts (delta t f) = delta t (increment ts f) := by
  induction ts generalizing f with
  | nil => rfl
  | cons y ts ih =>
    have h : delta y (delta t f) = delta t (delta y f) := by
      funext x
      simp only [delta,add_assoc,add_comm y t]
      abel
    simp only [increment,h,ih]

lemma increment_deriv (hf : Differentiable ℝ f) (ts : List A) (x : A) :
    HasFDerivAt (increment ts f) (increment ts (fderiv ℝ f) x) x := by
  induction ts generalizing x with
  | nil => exact (hf x).hasFDerivAt
  | cons t ts ih =>
    simp only [increment,increments_commute]
    have h : HasFDerivAt (fun y ↦ increment ts f (y+t))
        (increment ts (fderiv ℝ f) (x+t)) x :=
      (ih (x+t)).comp (f:=fun z ↦ z+t) x ((hasFDerivAt_id (𝕜:=ℝ) x).add_const t)
    exact (ih x).sub h

def DifferenceBound (k : ℕ) (f : A → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 ≤ R → ∀ ts : List A, ts.length = k →
    (∀ t ∈ ts, ‖t‖ ≤ R) → ∀ x, ‖increment ts f x‖ ≤ C * R^k

lemma bound_zero (hc : HasCompactSupport f) (hf : Continuous f) : DifferenceBound 0 f := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun R hR ts hts _ x ↦ ?_⟩
  rw [List.length_eq_zero_iff.mp hts,pow_zero,mul_one]
  exact hC x

lemma bound_succ (hf : Differentiable ℝ f) {k : ℕ} (h : DifferenceBound k (fderiv ℝ f)) :
    DifferenceBound (k+1) f := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun R hR ts hts ht x ↦ ?_⟩
  cases ts with
  | nil => simp at hts
  | cons t ts =>
    rw [List.length_cons,Nat.succ.injEq] at hts
    have hh := h R hR ts hts (fun y hy ↦ ht _ (List.mem_cons_of_mem _ hy))
    have hm := (convex_univ).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (increment_deriv hf ts y).differentiableAt)
      (fun y _ ↦ (increment_deriv hf ts y).fderiv.symm ▸ hh y)
      (Set.mem_univ x) (Set.mem_univ (x+t))
    rw [add_sub_cancel_left,norm_sub_rev] at hm
    simp only [increment,increments_commute,delta,pow_succ,←mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left (ht _ List.mem_cons_self) (by positivity))

lemma bound_same {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (k : ℕ)
    {g : A → E'} (hc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) : DifferenceBound k g := by
  induction k generalizing E' with
  | zero => exact bound_zero hc hg.continuous
  | succ k ih =>
    exact bound_succ (hg.differentiable (by simp)) (ih (hc.fderiv _) (hg.fderiv_right (by simp)))

theorem smooth {f : A → ℂ} (k : ℕ) (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    DifferenceBound k f := by
  cases k with
  | zero => exact bound_zero hc hf.continuous
  | succ k =>
    exact bound_succ (hf.differentiable (by simp))
      (bound_same k (hc.fderiv _) (hf.fderiv_right (by simp)))

end Lattice
end BUFM.PositiveBG.Rankin.Scale
end
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
namespace Lattice
open scoped ContDiff
variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : A → E}

lemma nonzero {R L : ℝ} (hR : 0 ≤ R) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ L)
    (ts : List A) (ht : ∀ t ∈ ts, ‖t‖ ≤ R) (x : A) (hx : increment ts f x ≠ 0) :
    ‖x‖ ≤ L + ts.length * R := by
  induction ts generalizing x with
  | nil => simpa using hf x hx
  | cons t ts ih =>
    rw [increment] at hx
    change increment ts (delta t f) x ≠ 0 at hx
    rw [increments_commute] at hx
    have h := ih (fun y hy ↦ ht _ (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc]
    by_cases hn : increment ts f x = 0
    · have h' : increment ts f (x+t) ≠ 0 := by
        intro he;exact hx (show _ - _ = (0:E) by rw [hn,he,sub_zero])
      calc
        ‖x‖ = ‖x+t-t‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖x+t‖ + ‖t‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (h _ h') (ht _ List.mem_cons_self)
    exact le_add_of_le_of_nonneg (h _ hn) hR

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

lemma increment_split (a : G →+ A) (b : G →+ H) {ψ : H → ℂ} {ts : List G}
    (ht : ∀ t ∈ ts, ∀ u, ψ (u + b t) = ψ u) (φ : A → ℂ) (x : G) :
    increment ts (fun z ↦ φ (a z) * ψ (b z)) x =
      increment (ts.map a) φ (a x) * ψ (b x) := by
  induction ts generalizing φ with
  | nil => rfl
  | cons t ts ih =>
    have h : delta t (fun z ↦ φ (a z) * ψ (b z)) =
        fun z ↦ delta (a t) φ (a z) * ψ (b z) := by
      funext z;rw [delta,delta,map_add,map_add,ht _ List.mem_cons_self,sub_mul]
    simp only [List.map_cons,increment,h]
    exact ih (fun u hu ↦ ht _ (List.mem_cons_of_mem _ hu)) _

end Lattice
end BUFM.PositiveBG.Rankin.Scale
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

abbrev Arch (K : Type u) [Field K] [NumberField K] (n : ℕ) := Ix.{u} n → realRing K
abbrev Ultr (K : Type u) [Field K] [NumberField K] (n : ℕ) := Ix.{u} n → FiniteRing K

def arch : Row K n →+ Arch K n where
  toFun x i := (x i).1
  map_add' _ _ := rfl
  map_zero' := rfl

def ultr : Row K n →+ Ultr K n where
  toFun x i := (x i).2
  map_add' _ _ := rfl
  map_zero' := rfl

lemma arch_cont : Continuous (arch (K:=K) (n:=n)) :=
  continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)
lemma ultr_cont : Continuous (ultr (K:=K) (n:=n)) :=
  continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)

lemma compact_rectangle {B : Set (Arch K n)} {D : Set (Ultr K n)} (hb : IsCompact B)
    (hd : IsCompact D) : IsCompact {x : Row K n | arch x ∈ B ∧ ultr x ∈ D} := by
  let f : Arch K n × Ultr K n → Row K n := fun z i ↦ (z.1 i,z.2 i)
  have hf : Continuous f := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  have h : f '' (B ×ˢ D) = {x : Row K n | arch x ∈ B ∧ ultr x ∈ D} :=
    Set.ext fun x ↦ ⟨by rintro ⟨z,hz,rfl⟩; exact hz,fun hx ↦ ⟨(arch x,ultr x),hx,rfl⟩⟩
  rw [←h]
  exact (hb.prod hd).image hf

structure Test (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  φ : Arch K n → ℂ
  ψ : Ultr K n → ℂ
  smooth : ContDiff ℝ ∞ φ
  finite : Continuous ψ
  stable : ∀ᶠ y in 𝓝 0, ∀ x, ψ (x+y) = ψ x
  compactA : HasCompactSupport φ
  compactF : HasCompactSupport ψ

namespace Test
variable (F : Test K n)

def eval (x : Row K n) := F.φ (arch x) * F.ψ (ultr x)

lemma continuous_eval : Continuous F.eval :=
  (F.smooth.continuous.comp arch_cont).mul (F.finite.comp ultr_cont)

lemma compact_eval : HasCompactSupport F.eval := by
  refine HasCompactSupport.intro
    (compact_rectangle F.compactA.isCompact F.compactF.isCompact) ?_
  intro x hx
  by_contra h
  have hn := mul_ne_zero_iff.mp h
  exact hx ⟨subset_tsupport _ hn.1,subset_tsupport _ hn.2⟩

def flat (R : ℝ) := {y : Row K n | ‖arch y‖ ≤ R ∧ ∀ x, F.ψ (x + ultr y) = F.ψ x}
def reach (R : ℝ) := {x : Row K n | ‖arch x‖ ≤ R ∧ ultr x ∈ tsupport F.ψ}

lemma compact_reach (R : ℝ) : IsCompact (F.reach R) := by
  have h := compact_rectangle (isCompact_closedBall (0:Arch K n) R) F.compactF.isCompact
  simpa only [Metric.mem_closedBall,dist_zero_right,reach] using h

theorem increments (k : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ R : ℝ, 0 ≤ R → ∀ ts : List (Row K n),
      ts.length = k → (∀ t ∈ ts, t ∈ F.flat R) →
      ∀ x, ‖increment ts F.eval x‖ ≤ C * R^k ∧
        (increment ts F.eval x ≠ 0 → ∀ t ∈ F.flat R, x+t ∈ F.reach (L+(k+1:ℝ)*R)) := by
  obtain ⟨C,hC,h⟩ := Lattice.smooth k F.compactA F.smooth
  obtain ⟨L,hL⟩ := F.compactA.isCompact.isBounded.exists_norm_le
  obtain ⟨P,hP⟩ := F.compactF.exists_bound_of_continuous F.finite
  refine ⟨C*P,max L 0,mul_nonneg hC ((norm_nonneg _).trans (hP 0)),le_max_right _ _,
    fun R hR ts hts ht x ↦ ?_⟩
  have ht' : ∀ a ∈ ts.map arch, ‖a‖ ≤ R := by
    intro a ha; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha;exact (ht y hy).1
  have hs : ∀ t ∈ ts, ∀ y, F.ψ (y + ultr t) = F.ψ y := fun t he ↦ (ht _ he).2
  unfold eval
  erw [@increment_split (Arch K n) _ _ (Row K n) (Ultr K n) _ _ arch ultr F.ψ ts hs F.φ x]
  constructor
  · rw [norm_mul,mul_right_comm C]
    exact mul_le_mul (h R hR _ (by rw [List.length_map,hts]) ht' _) (hP _)
      (norm_nonneg _) (by positivity)
  intro hx y hy
  have hn := mul_ne_zero_iff.mp hx
  rw [reach,Set.mem_setOf_eq,map_add,map_add]
  refine ⟨?_,subset_tsupport F.ψ (by change F.ψ (ultr x+ultr y) ≠ 0;rw [hy.2];exact hn.2)⟩
  have h1 := Lattice.nonzero (f:=F.φ) hR
    (fun a ha ↦ (hL a (subset_tsupport _ ha)).trans (le_max_left L 0)) _ ht' _ hn.1
  rw [List.length_map,hts] at h1
  rw [add_mul,one_mul,←add_assoc]
  exact (norm_add_le _ _).trans (add_le_add h1 hy.1)

end Test
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMFlow
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

def flow (K : Type u) [Field K] [NumberField K] (n : ℕ) (t : ℝ) : Ambient K n :=
  (split K n).symm (dilate K (fun _ ↦ Real.exp (-t)) (fun _ ↦ Real.exp_pos _),1)

lemma flow_split (t : ℝ) : split K n (flow K n t) =
    (dilate K (fun _ ↦ Real.exp (-t)) (fun _ ↦ Real.exp_pos _),1) :=
  (split K n).apply_symm_apply _

lemma level_flow (K : Type u) [Field K] [NumberField K] (n : ℕ) (t : ℝ) :
    level (flow K n t) = dimRow K n * t := by
  unfold flow
  rw [←depth,depth_dilate,Finset.sum_const,Finset.card_univ,Fintype.card_ulift,
    Fintype.card_fin,nsmul_eq_mul,Real.log_exp,dimRow,Nat.cast_mul]
  ring

lemma arch_move (g : Ambient K n) (x : Row K n) :
    arch (move g x) = move (split K n g).1 (arch x) :=
  funext ((RingHom.fst _ _).map_vecMul g.val x)

lemma ultr_move (g : Ambient K n) (x : Row K n) :
    ultr (move g x) = move (split K n g).2 (ultr x) :=
  funext ((RingHom.snd _ _).map_vecMul g.val x)

lemma flow_arch (t : ℝ) (x : Row K n) :
    arch (move (flow K n t) x) = Real.exp (-t) • arch x := by
  rw [arch_move,flow_split]
  funext i
  change (arch x ᵥ* Matrix.diagonal
    (fun _ ↦ algebraMap ℝ (realRing K) (Real.exp (-t)))) i = _
  rw [vecMul_diagonal,Pi.smul_apply,Algebra.smul_def,mul_comm]

lemma flow_ultr (t : ℝ) (x : Row K n) :
    ultr (move (flow K n t) x) = ultr x := by
  rw [ultr_move,flow_split,move_one]
  rfl

lemma flow_arch_norm (t : ℝ) (x : Row K n) :
    ‖arch (move (flow K n t) x)‖ = Real.exp (-t) * ‖arch x‖ := by
  rw [flow_arch]
  erw [norm_smul (Real.exp (-t)) (arch x),Real.norm_of_nonneg (Real.exp_pos _).le]

lemma arch_norm (g : Ambient K n) (x : Row K n) :
    ‖arch (move g x)‖ ≤ n * ‖arch x‖ * Real.exp (logHeight (split K n g)) := by
  rw [arch_move]
  let p := split K n g
  change ‖arch x ᵥ* p.1.val‖ ≤ _
  rw [vecMul_eq_sum,mul_assoc,←nsmul_eq_mul]
  have e : n = Finset.univ.card (α:=Ix.{u} n) := by
    rw [Finset.card_univ,Fintype.card_ulift,Fintype.card_fin]
  conv_rhs => lhs;rw [e]
  rw [←Finset.sum_const]
  apply norm_sum_le_of_le
  intro i _
  refine (norm_smul_le (arch x i) (p.1.val i)).trans (mul_le_mul (norm_le_pi_norm (arch x) i) ?_
    (norm_nonneg _) (norm_nonneg _))
  change size p i ≤ Real.exp (logHeight p)
  exact (Real.log_le_iff_le_exp (size_pos p i)).mp
    ((le_abs_self _).trans (logHeight_bound _ _))

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

namespace Test
variable (F : Test K n)

lemma uniform {I : Type u} [Fintype I] [DecidableEq I] {R : Type u}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {C : Set (GL I R)}
    (hc : IsCompact C) {T : Set (I → R)} (ht : T ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0:R), ∀ g ∈ C, ∀ y : I → R, (∀ i, y i ∈ V) → move g y ∈ T := by
  obtain ⟨W,hw,ho,h0⟩ := mem_nhds_iff.mp
    ht
  let f : GL I R × (I → R) → (I → R) := fun p ↦ move p.1 p.2
  have h : C ×ˢ {0} ⊆ f ⁻¹' W := by
    rintro ⟨g,y⟩ ⟨_,hy⟩
    obtain rfl : y = 0 := hy
    change move g 0 ∈ W
    rw [map_zero]; exact h0
  have hf : Continuous f := move_cont
  obtain ⟨A,U,_,hu,ha,h1,hi⟩ := generalized_tube_lemma hc isCompact_singleton
    (ho.preimage hf) h
  have hx : U ∈ 𝓝 (0:I → R) := hu.mem_nhds (h1 (Set.mem_singleton _))
  rw [nhds_pi] at hx
  obtain ⟨I,_,t,ht,he⟩ := Filter.mem_pi.mp hx
  refine ⟨⋂ i, t i,Filter.iInter_mem.mpr ht,fun g hr y hy ↦ ?_⟩
  have hy' : y ∈ U := he fun i _ ↦ Set.mem_iInter.mp (hy i) i
  exact hw (hi (show (g,y) ∈ A ×ˢ U from ⟨ha hr,hy'⟩))

lemma tube_zero :
    ∃ V ∈ 𝓝 (0:FiniteRing K), ∀ g : Point K n, Reduced g →
      ∀ y : Ultr K n, (∀ i, y i ∈ V) → ∀ x, F.ψ (x + move g.2 y) = F.ψ x := by
  obtain ⟨C,hc,hg⟩ := compact_finite_part K n
  obtain ⟨V,hV,h⟩ := uniform (I:=Ix.{u} n) (R:=FiniteRing K) hc (show
    {y | ∀ x : Ultr K n, F.ψ (x+y)=F.ψ x} ∈ 𝓝 0 from F.stable)
  exact ⟨V,hV,fun g hr y hy ↦ h _ (hg g hr) y hy⟩

lemma small_domain :
    ∃ D : Set (Row K n), MeasurableSet D ∧ IsCompact (closure D) ∧
      (∀ x, ∃! g : principal K n, g.val+x ∈ D) ∧
      ∀ g : Ambient K n, Reduced (split K n g) → ∀ y ∈ D,
        ∀ x, F.ψ (x + ultr (move g y)) = F.ψ x := by
  obtain ⟨V,hV,hv⟩ := F.tube_zero
  obtain ⟨U,hu,ho,h0⟩ := mem_nhds_iff.mp
    (inter_mem hV ((open_int K).mem_nhds ((O K).zero_mem)))
  obtain ⟨L,hL,ha⟩ := adjust (ho.mem_nhds h0)
  let B := Metric.closedBall (0:realRing K) L ×ˢ U
  let C := Set.univ.pi fun _ : Ix.{u} n ↦ B
  have hc : MeasurableSet C := MeasurableSet.pi Set.countable_univ
    fun _ _ ↦ measurableSet_closedBall.prod ho.measurableSet
  have he (x : Row K n) : ∃ g : principal K n, g.val + x ∈ C := by
    choose a ha' using fun i ↦ ha (x i)
    refine ⟨⟨_,(principal_iff _).mpr ⟨a,rfl⟩⟩,fun i _ ↦ ⟨?_,(ha' i).2⟩⟩
    rw [Metric.mem_closedBall,dist_zero_right];exact (ha' i).1.le
  obtain ⟨D,hd,hD,h⟩ := additive_domain (principal K n) hc he
  refine ⟨D,hD,?_,h,fun g hg y hy ↦ ?_⟩
  · let T := Set.univ.pi fun _ : Ix.{u} n ↦ Metric.closedBall (0:realRing K) L ×ˢ
      (O K : Set (FiniteRing K))
    have ht : IsCompact T := isCompact_univ_pi fun _ ↦
      (isCompact_closedBall _ _).prod (compact_int K)
    have hs : D ⊆ T := fun x hx i hi ↦ ⟨(hd hx i hi).1,(hu (hd hx i hi).2).2⟩
    exact ht.of_isClosed_subset isClosed_closure (closure_minimal hs ht.isClosed)
  rw [ultr_move]
  exact hv _ hg _ fun i ↦ (hu (hd hy i trivial).2).1

end Test
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
open scoped Pointwise
namespace Lattice
variable (Γ : AddSubgroup A) [Countable Γ] [DiscreteTopology Γ]
variable {μ : Measure A} [μ.IsAddHaarMeasure]
variable {D : Set A}
variable {E : Type v} [NormedAddCommGroup E]

lemma shift_mass (μ : Measure A) [μ.IsAddHaarMeasure] (e : A ≃ₜ+ A) {B : Set A}
    (hb : MeasurableSet B) : μ.real (e ⁻¹' B) = Real.exp (logShift e)*μ.real B := by
  rw [Measure.real,preimage e μ hb,exp_shift,ENNReal.toReal_mul,ENNReal.coe_toReal]
  rfl

end Lattice
end BUFM.PositiveBG.Rankin.Scale
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

namespace Test
variable (F : Test K n)

theorem good_domain :
    ∃ D : Set (Row K n), MeasurableSet D ∧ IsCompact (closure D) ∧
      IsAddFundamentalDomain (principal K n) D (Periodic.add K n) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Ambient K n), Reduced (split K n g) → ∀ t,
        Set.MapsTo (move (flow K n t * g)) D
          (F.flat (M*Real.exp (-t+logHeight (split K n g)))) := by
  obtain ⟨D,hd,hc,h,he⟩ := F.small_domain
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn arch_cont.continuousOn
  refine ⟨D,hd,hc, IsAddFundamentalDomain.mk' hd.nullMeasurableSet h,
    n*max M 0, by positivity, fun g hg t y hy ↦ ?_⟩
  have em : move (flow K n t * g) y = move g (move (flow K n t) y) := by
    rw [move_mul];rfl
  constructor
  · rw [em]
    refine (arch_norm g _).trans ?_
    rw [flow_arch_norm,Real.exp_add]
    have h' := (hM y (subset_closure hy)).trans (le_max_left M 0)
    calc
      _ ≤ n * (Real.exp (-t) * max M 0) * Real.exp (logHeight (split K n g)) := by
        gcongr
      _ = _ := by ring
  · rw [em,ultr_move,flow_ultr,←ultr_move]
    exact he g hg y hy

lemma reach_tight {t H L P : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ H) (hl : 0 ≤ L) (hp : 0 ≤ P) :
    F.reach (L + P * Real.exp (-t+H)) ⊆ move (flow K n H) ⁻¹' F.reach (L+P) := by
  rintro x ⟨hx,hf⟩
  refine ⟨?_,by rw [flow_ultr]; exact hf⟩
  rw [flow_arch_norm]
  refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans ?_
  rw [mul_add,mul_left_comm _ P,←Real.exp_add,show -H+(-t+H) = -t by ring]
  exact add_le_add (mul_le_of_le_one_left hl (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)))
    (mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))

lemma mass_bound {t H L P : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ H) (hl : 0 ≤ L) (hp : 0 ≤ P) :
    (Periodic.add K n).real (F.reach (L + P * Real.exp (-t+H))) ≤
      Real.exp (dimRow K n * H) * (Periodic.add K n).real (F.reach (L+P)) := by
  have he := (move (flow K n H)).toHomeomorph.isCompact_preimage.mpr (F.compact_reach (L+P))
  have h := measureReal_mono (μ:=Periodic.add K n) (F.reach_tight ht hh hl hp) he.measure_ne_top
  refine h.trans (le_of_eq ?_)
  rw [shift_mass _ _ (F.compact_reach _).measurableSet]
  exact congrArg (fun r ↦ Real.exp r * (Periodic.add K n).real (F.reach (L+P))) (level_flow K n H)

end Test
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

namespace Test
variable (F : Test K n)

def theta (g : Ambient K n) := point (principal K n) (F.eval ∘ move g)
def spike (g : Ambient K n) := F.theta g - F.eval 0

lemma triangle (N : ℕ) {C P V t H q : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ P) (hv : 0 ≤ V)
    (ht : 0 ≤ t) :
    C * (P * Real.exp (-t+H))^(N+1) *
      (Real.exp (N*t+q) * (Real.exp (N*H) * V)) ≤
    (C * P^(N+1) * V) * Real.exp (q + (2*N+1)*H) := by
  rw [mul_pow,←Real.exp_nat_mul]
  have h : ((N+1:ℕ):ℝ) * (-t+H) + (N*t+q) + N*H ≤ q+(2*N+1)*H := by
    push_cast;linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (by positivity : 0 ≤ C * P^(N+1) * V))
  conv_rhs => rhs;rw [Real.exp_add,Real.exp_add]
  ring

theorem theta_error :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ g : Ambient K n, Reduced (split K n g) → ∀ t, 0 ≤ t →
    ‖d • F.theta (flow K n t * g) -
      Real.exp (dimRow K n * t + level g) • ∫ x, F.eval x ∂Periodic.add K n‖ ≤
    C * Real.exp (level g + (2*dimRow K n+1)*logHeight (split K n g)) := by
  obtain ⟨D,hd,hD,h,M,hM,hm⟩ := F.good_domain
  let N := dimRow K n
  let μ := Periodic.add K n
  obtain ⟨C,L,hC,hL,hc⟩ := F.increments (N+1)
  let P := (((N+1:ℕ):ℝ)+1)*M
  have hp : 0 ≤ P := by dsimp [P];positivity
  have hd' : 0 < μ.real D := ENNReal.toReal_pos (h.measure_ne_zero (NeZero.ne _))
    (ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure) hD.measure_lt_top))
  refine ⟨μ.real D,C * M^(N+1) * μ.real (F.reach (L+P)),hd',by positivity,?_⟩
  intro g hg t ht
  let H := logHeight (split K n g)
  let R := M*Real.exp (-t+H)
  have hr : 0 ≤ R := by dsimp [R];positivity
  let B := F.reach (L+(((N+1:ℕ):ℝ)+1)*R)
  have hb : IsCompact B := F.compact_reach _
  have ha := quadrature h hd hD (move (flow K n t * g)) N F.compact_eval F.continuous_eval
    hb (hm g hg t) (by positivity : 0 ≤ C * R^(N+1)) (hc _ hr)
  have hq : logShift (move (flow K n t * g)) = N*t+level g :=
    (level_add _ _).trans (by rw [level_flow])
  rw [hq,shift_mass _ _ hb.measurableSet,hq] at ha
  refine ha.trans ?_
  have he : B = F.reach (L+P*Real.exp (-t+H)) := by unfold B P R;rw [mul_assoc]
  rw [he]
  have hh := F.mass_bound ht (show 0 ≤ H from logHeight_nonneg _) hL hp
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    (by positivity)).trans (triangle N hC hM measureReal_nonneg ht)

end Test
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
open scoped Pointwise
namespace Lattice
variable (Γ : AddSubgroup A) [Countable Γ] [DiscreteTopology Γ]
variable {μ : Measure A} [μ.IsAddHaarMeasure]
variable {D : Set A}
variable {E : Type v} [NormedAddCommGroup E]
variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

lemma moving_cont {f : A → ℂ} (hf : HasCompactSupport f) (h : Continuous f)
    (m : G → (A ≃ₜ+ A)) (hm : Continuous (fun p : G × A ↦ m p.1 p.2))
    (he : ∀ g x, m g⁻¹ (m g x) = x) :
    Continuous (fun g ↦ point Γ (f ∘ m g)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds g
  let r : G × A → A := fun x ↦ m x.1⁻¹ x.2
  have hc : Continuous r := hm.comp (continuous_fst.inv.prodMk continuous_snd)
  have hb := (hU.prod hf.isCompact).image hc
  have h0 := (AddSubgroup.isClosed_of_discrete (H:=Γ)).isClosedEmbedding_subtypeVal.isCompact_preimage hb
  have h' := h0.finite (by infer_instance)
  have hh : Continuous (fun y : G ↦ ∑ x ∈ h'.toFinset, f (m y x.val)) :=
    continuous_finset_sum _ fun x _ ↦ h.comp (hm.comp (continuous_id.prodMk continuous_const))
  apply hh.continuousAt.congr_of_eventuallyEq
  filter_upwards [hu] with y hy
  apply tsum_eq_sum
  intro x hx
  by_contra h1
  exact hx (h'.mem_toFinset.mpr ⟨(y,m y x.val),⟨hy,subset_tsupport _ h1⟩,he y x.val⟩)

end Lattice
end BUFM.PositiveBG.Rankin.Scale
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

namespace Test
variable (F : Test K n)

theorem spike_error (B : ℝ) :
    ∃ (c : ℂ) (C : ℝ), 0 ≤ C ∧ ∀ g : Ambient K n, Reduced (split K n g) → level g ≤ B →
      ∀ t, 0 ≤ t → ‖F.spike (flow K n t * g) - Real.exp (dimRow K n*t+level g) • c‖ ≤
      C * Real.exp (((2*dimRow K n+1:ℕ):ℝ)*logHeight (split K n g)) := by
  obtain ⟨d,C,hd,hC,h⟩ := F.theta_error
  refine ⟨d⁻¹ • (∫ x, F.eval x ∂Periodic.add K n),
    d⁻¹*(C*Real.exp B)+‖F.eval 0‖,by positivity,fun g hg hb t ht ↦ ?_⟩
  have hh := mul_le_mul_of_nonneg_left (h g hg t ht) (inv_pos.mpr hd).le
  rw [←Real.norm_of_nonneg (inv_pos.mpr hd).le,←norm_smul,smul_sub,
    inv_smul_smul₀ hd.ne',smul_comm d⁻¹,Real.norm_of_nonneg (inv_pos.mpr hd).le] at hh
  unfold spike
  rw [sub_right_comm,add_mul,show ((2*dimRow K n+1:ℕ):ℝ)=2*dimRow K n+1 by push_cast;rfl]
  refine (norm_sub_le _ _).trans (add_le_add (hh.trans ?_) ?_)
  · rw [Real.exp_add,mul_assoc d⁻¹, mul_assoc C]
    gcongr
  · apply le_mul_of_one_le_right (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg (by positivity) (logHeight_nonneg _))

lemma theta_cont : Continuous F.theta :=
  Lattice.moving_cont (principal K n) F.compact_eval F.continuous_eval
    move move_cont (fun y x ↦ (move y).symm_apply_apply x)

lemma spike_cont : Continuous F.spike := F.theta_cont.sub continuous_const

abbrev Rational (K : Type u) [Field K] (n : ℕ) := Ix.{u} n → K
abbrev Nonzero (K : Type u) [Field K] (n : ℕ) := {x : Rational K n // x ≠ 0}

def enumerate (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Rational K n ≃ principal K n := by
  let f : Rational K n → principal K n := fun x ↦ ⟨entire K ∘ x,(principal_iff _).mpr ⟨x,rfl⟩⟩
  exact Equiv.ofBijective f
    ⟨fun x y h ↦ funext fun i ↦ (entire K).injective (congrFun (congrArg Subtype.val h) i),
      fun z ↦ by obtain ⟨x,hx⟩ := (principal_iff _).mp z.property; exact ⟨x,Subtype.ext hx⟩⟩

lemma theta_rows (g : Ambient K n) : F.theta g =
    ∑' x : Rational K n, F.eval (move g (entire K ∘ x)) :=
  ((enumerate K n).tsum_eq (fun x ↦ F.eval (move g x.val))).symm

lemma abs_rows (f : Row K n → ℂ) (h : HasCompactSupport f) :
    Summable (fun x : Rational K n ↦ f (entire K ∘ x)) := by
  exact (summable_point (principal K n) h).comp_injective
    (i:=enumerate K n) (enumerate K n).injective

lemma rows_summable (g : Ambient K n) :
    Summable (fun x : Rational K n ↦ F.eval (move g (entire K ∘ x))) := by
  exact abs_rows (F.eval ∘ move g) (F.compact_eval.comp_homeomorph (move g).toHomeomorph)

lemma spike_rows (g : Ambient K n) : F.spike g =
    ∑' x : Nonzero K n, F.eval (move g (entire K ∘ x.val)) := by
  have h := (F.rows_summable g).tsum_subtype_add_tsum_subtype_compl ({0} : Set (Rational K n))
  rw [tsum_subtype ({0} : Set (Rational K n)) (fun x ↦ F.eval (move g (entire K ∘ x))),tsum_eq_single (f:=({0}:Set (Rational K n)).indicator (fun x ↦ F.eval (move g (entire K ∘ x)))) (0:Rational K n)
    (fun x hx ↦ Set.indicator_of_not_mem (show x ∉ ({0}:Set (Rational K n)) from hx) _), Set.indicator_of_mem (Set.mem_singleton _)] at h
  have e : entire K ∘ (0:Rational K n) = (0:Row K n) := funext fun _ ↦ map_zero _
  rw [e,map_zero] at h
  rw [spike,theta_rows,←h,add_sub_cancel_left]
  rfl

end Test
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end




end


-- KMOrbit
section

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Orbit
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
variable {Γ : Subgroup G} [Countable Γ]
variable {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Domain (Γ : Subgroup G) where
  set : Set G
  measurable : MeasurableSet set
  uniq : ∀ x : G, ∃! g : Γ, g.val*x ∈ set

def Auto (Γ : Subgroup G) (f : G → E) : Prop :=
  ∀ g : Γ, ∀ x, f (g.val*x) = f x

namespace Domain

def shift (D : Domain Γ) (g : G) : Domain Γ where
  set := (fun x ↦ x*g) ⁻¹' D.set
  measurable := D.measurable.preimage (MeasurableEquiv.mulRight g).measurable
  uniq x := by
    simpa only [Set.mem_preimage,mul_assoc] using D.uniq (x*g)

theorem iso (D : Domain Γ) : IsFundamentalDomain Γ D.set μ :=
  IsFundamentalDomain.mk' D.measurable.nullMeasurableSet D.uniq

abbrev measure (D : Domain Γ) (μ : Measure G) := μ.restrict D.set

theorem transfer (D S : Domain Γ) {f : G → E} (h : Auto Γ f) :
    Integrable f (D.measure μ) ↔ Integrable f (S.measure μ) :=
  D.iso.integrableOn_iff S.iso h

theorem equality (D S : Domain Γ) {f : G → E} (h : Auto Γ f) :
    ∫ x, f x ∂D.measure μ = ∫ x, f x ∂S.measure μ := D.iso.setIntegral_eq S.iso h

theorem int_shift (D : Domain Γ) {f : G → E} (h : Auto Γ f) (g : G) :
    ∫ x, f (x*g) ∂D.measure μ = ∫ x, f x ∂D.measure μ := by
  have h' : Auto Γ (fun x ↦ f (x*g)) := fun a x ↦ by dsimp;rw [mul_assoc,h]
  rw [D.equality (D.shift g) h']
  exact (measurePreserving_mul_right μ g).setIntegral_preimage_emb
    (MeasurableEquiv.mulRight g).measurableEmbedding f D.set

theorem finite_shift (D : Domain Γ) {f : G → E} (h : Auto Γ f) (g : G) :
    Integrable (fun x ↦ f (x*g)) (D.measure μ) ↔ Integrable f (D.measure μ) := by
  have h' : Auto Γ (fun x ↦ f (x*g)) := fun a x ↦ by dsimp;rw [mul_assoc,h]
  rw [D.transfer (D.shift g) h']
  have he := (MeasurableEquiv.mulRight g).measurableEmbedding
  exact ((measurePreserving_mul_right μ g).restrict_preimage_emb he D.set).integrable_comp_emb he

theorem positive [TopologicalSpace G] [OpensMeasurableSpace G] [μ.IsOpenPosMeasure] (D : Domain Γ) {f : G → ℝ}
    (h : Auto Γ f) (hc : Continuous f) (hi : Integrable f (D.measure μ))
    (hp : 0 ≤ f) {y : G} (hy : f y ≠ 0) :
    0 < ∫ x, f x ∂D.measure μ := by
  rw [integral_pos_iff_support_of_nonneg hp hi]
  have he : IsOpen (Function.support f) := isOpen_ne_fun hc continuous_const
  have hu : 0 < μ (Function.support f) := he.measure_pos _ ⟨y,hy⟩
  by_contra! hn
  have h0 : μ (Function.support f ∩ D.set) = 0 := by
    rw [←Measure.restrict_apply he.measurableSet]
    exact le_antisymm hn bot_le
  have h1 : Function.support f ⊆ ⋃ a : Γ, (fun x ↦ a.val * x) ⁻¹' (Function.support f ∩ D.set) := by
    intro x hx
    obtain ⟨a,ha⟩ := (D.uniq x).exists
    exact Set.mem_iUnion.mpr ⟨a,⟨show f (a.val*x) ≠ 0 by rw [h];exact hx,ha⟩⟩
  exact hu.not_le ((measure_mono h1).trans ((measure_iUnion_le _).trans (by
    simp only [measure_preimage_mul, h0, tsum_zero,le_refl])))

end Domain
end BUFM.PositiveBG.Rankin.Orbit
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
structure Chart (K : Type u) [Field K] [NumberField K] (n : ℕ) extends Domain (Gamma K n) where
  reduced : ∀ x ∈ set, Reduced (split K n x)

def chart (K : Type u) [Field K] [NumberField K] (n : ℕ) : Chart K n := by
  let D := Classical.choose (reduced_domain K n)
  have h := Classical.choose_spec (reduced_domain K n)
  exact ⟨⟨D,h.2.1,h.2.2⟩,fun _ hx ↦ h.1 hx⟩

abbrev Chart.μ (D : Chart K n) := D.measure (haar K n)

lemma Chart.rapid (D : Chart K n) : Integrable decay D.μ :=
  (decay_integrable K n).mono_set (fun g hg ↦ D.reduced g hg)

def sample (x : X.V) (g : Ambient K n) : ℂ := ev x (split K n g)

lemma sample_auto (x : X.V) : Auto (Gamma K n) (sample x) := by
  intro a g
  obtain ⟨P,hP⟩ := a.property
  change diagonalEmbedding K n P = a.val at hP
  rw [sample,←hP,map_mul,split_rational,ev,X.discrete.left _ x.property]
  rfl

lemma sample_cont (x : X.V) : Continuous (sample x) :=
  (ev_cont x).comp (split K n).continuous

lemma level_auto : Auto (Gamma K n) level := by
  intro a g
  obtain ⟨P,hP⟩ := a.property
  change diagonalEmbedding K n P = a.val at hP
  rw [level_add,←hP,level_rational,zero_add]

lemma unit_bounds (h : OnUnitarySpectrum X) : X.UniformBounds := by
  obtain ⟨χ,hχ,hu⟩ := h
  exact X.bounded_of_unitary hχ hu

def gauge (K : Type u) [Field K] [NumberField K] (n : ℕ) (t : ℝ) :=
  flow K n (t/(dimRow K n))

def gaugeUnit (K : Type u) [Field K] [NumberField K] (n : ℕ) (t : ℝ) :=
  Units.map (RingHom.fst (realRing K) (FiniteRing K)).toMonoidHom
    (atScale K (Real.exp_pos (-(t/(dimRow K n)))))

lemma gauge_scalar (K : Type u) [Field K] [NumberField K] (n : ℕ) (t : ℝ) :
    split K n (gauge K n t) = (Adelic.scalar n (gaugeUnit K n t),1) := by
  rw [gauge,flow_split]
  refine Prod.ext (Units.ext ?_) rfl
  exact (Matrix.scalar_apply _).symm

lemma gauge_central (g : Ambient K n) (t : ℝ) : g * gauge K n t = gauge K n t * g := by
  apply (split K n).injective
  rw [map_mul,map_mul,gauge_scalar]
  exact Prod.ext (scalar_central _ _) ((mul_one _).trans (one_mul _).symm)

lemma gauge_level (K : Type u) [Field K] [NumberField K] (hn : 0 < n) (t : ℝ) :
    level (gauge K n t) = t := by
  rw [gauge,level_flow,mul_div_cancel₀ _ (by exact_mod_cast (dimRow_pos K hn).ne')]

lemma gauge_add (K : Type u) [Field K] [NumberField K] (n : ℕ) (s t : ℝ) :
    gaugeUnit K n (s+t) = gaugeUnit K n s * gaugeUnit K n t := by
  apply Units.ext
  change algebraMap ℝ (realRing K) (Real.exp (-((s+t)/(dimRow K n)))) =
    algebraMap ℝ (realRing K) (Real.exp (-(s/(dimRow K n)))) *
    algebraMap ℝ (realRing K) (Real.exp (-(t/(dimRow K n))))
  rw [add_div,neg_add,Real.exp_add,map_mul]

def rate (χ : Idelic K →* ℂˣ) (n : ℕ) (t : ℝ) :=
  (χ (1,coordinates (gaugeUnit K n t))).val

theorem gauge_phase {χ : Idelic K →* ℂˣ} (hu : ∀ z, ‖(χ z).val‖ = 1) (n : ℕ) :
    Phase (rate χ n) := by
  refine ⟨fun t ↦ hu _,fun s t ↦ ?_⟩
  unfold rate
  rw [gauge_add,map_mul]
  have h : ∀ x y : SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.components K,
      ((1 : Ideles K),x*y) = (1,x) * (1,y) :=
    fun x y ↦ Prod.ext (one_mul (1:Ideles K)).symm rfl
  rw [h,map_mul,Units.val_mul]

lemma sample_shift {χ : Idelic K →* ℂˣ} (h : Central X.V χ)
    (x : X.V) (g : Ambient K n) (t : ℝ) :
    sample x (g * gauge K n t) = rate χ n t * sample x g := by
  rw [sample,map_mul,gauge_scalar,←map_one (Adelic.scalar n (R:=FiniteRing K)),ev,h.action]
  rfl

theorem phase_exists (h : OnUnitarySpectrum X) :
    ∃ φ, Phase φ ∧ ∀ (x : X.V) (g : Ambient K n) t,
      sample x (g * gauge K n t) = φ t * sample x g := by
  obtain ⟨χ,hχ,hu⟩ := h
  exact ⟨_,gauge_phase hu n,sample_shift hχ⟩

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}

lemma Test.spike_auto (F : Test K n) : Auto (Gamma K n) F.spike := by
  intro a g
  have hv (b : Gamma K n) (x : principal K n) : move b.val x.val ∈ principal K n := by
    obtain ⟨P,hp⟩ := b.property
    change diagonalEmbedding K n P = b.val at hp
    rw [←hp];exact Periodic.stable x.property _
  let e : principal K n ≃ principal K n :=
    { toFun := fun x ↦ ⟨_,hv a x⟩
      invFun := fun x ↦ ⟨_,hv a⁻¹ x⟩
      left_inv := fun x ↦ Subtype.ext ((move a.val).symm_apply_apply _)
      right_inv := fun x ↦ Subtype.ext ((move a.val).apply_symm_apply _) }
  unfold spike theta point
  rw [move_mul]
  exact congrArg (fun z ↦ z-F.eval 0) (e.tsum_eq (fun x ↦ F.eval (move g x.val)))

lemma sample_rapid (hx : OnUnitarySpectrum X) (x : X.V) (k : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Ambient K n, Reduced (split K n g) → |level g| ≤ B →
      ‖sample x g‖ * Real.exp (k * logHeight (split K n g)) ≤ C * decay g := by
  obtain ⟨C,hC,h⟩ := rapid_compact X.positive (unit_bounds hx) x (k+1) B
  refine ⟨C,hC,fun g hg hb ↦ ?_⟩
  have he : |depth (split K n g)| ≤ B := by
    rw [depth,ContinuousMulEquiv.symm_apply_apply];exact hb
  have hh := h _ hg he
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add,←mul_assoc] at hh
  rw [decay,Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact hh

lemma test_auto {a : Ambient K n} {f : Ambient K n → ℂ} (h : Auto (Gamma K n) f) :
    Auto (Gamma K n) (fun g ↦ f (g*a)) := by
  intro x g; dsimp;rw [mul_assoc,h]

lemma sample_cap (hx : OnUnitarySpectrum X) (x : X.V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖sample x g‖ ≤ C :=
  ⟨_,sup_nonneg (unit_bounds hx) x,fun _ ↦ sup_bound (unit_bounds hx) x _⟩

variable {D : Chart K n}

lemma bound_decay {E : Type v} [NormedAddCommGroup E] {f : Ambient K n → E}
    (hf : Continuous f) {C : ℝ} (h : ∀ g, Reduced (split K n g) → ‖f g‖ ≤ C*decay g) :
    Integrable f D.μ :=
  (D.rapid.const_mul C).mono' hf.aestronglyMeasurable
    ((ae_restrict_mem D.measurable).mono fun g hg ↦ h _ (D.reduced _ hg))

def supported (f : Ambient K n → ℂ) (k : ℕ) : Prop :=
  Continuous f ∧ ∃ B C : ℝ, 0 ≤ C ∧ ∀ g, Reduced (split K n g) → f g ≠ 0 →
    |level g| ≤ B ∧ ‖f g‖ ≤ C * Real.exp (k * logHeight (split K n g))

lemma supported.integrable {f : Ambient K n → ℂ} {k : ℕ} (h : supported f k)
    (hx : OnUnitarySpectrum X) (x : X.V) :
    Integrable (fun g ↦ f g * sample x g) D.μ := by
  obtain ⟨hf,B,C,hC,h⟩ := h
  obtain ⟨M,hM,hm⟩ := sample_rapid hx x k B
  apply bound_decay (hf.mul (sample_cont x)) (C:=C*M)
  intro g hg
  by_cases he : f g = 0
  · rw [he,zero_mul,norm_zero]; unfold decay; positivity
  obtain ⟨hb,hh⟩ := h _ hg he
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_comm (Real.exp _),mul_assoc C]
  exact mul_le_mul_of_nonneg_left (hm _ hg hb) hC

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}

def Weight (w : ℝ → ℂ) := Continuous w ∧ HasCompactSupport w

variable {w : ℝ → ℂ}

lemma Weight.cap (h : Weight w) : ∃ B M : ℝ, 0 ≤ M ∧
    ∀ s, w s ≠ 0 → |s| ≤ B ∧ ‖w s‖ ≤ M := by
  obtain ⟨M,hm⟩ := h.2.exists_bound_of_continuous h.1
  obtain ⟨B,hb⟩ := h.2.isCompact.isBounded.exists_norm_le
  exact ⟨B,M,(norm_nonneg _).trans (hm 0),fun s hs ↦
    ⟨(Real.norm_eq_abs _).symm.trans_le (hb _ (subset_tsupport _ hs)), hm _⟩⟩

lemma Weight.weighted (h : Weight w) :
    Weight (fun s ↦ w s * (Real.exp s:ℂ)) :=
  ⟨h.1.mul (Complex.continuous_ofReal.comp Real.continuous_exp),h.2.mul_right⟩

lemma Weight.translate (h : Weight w) (t : ℝ) : Weight (fun s ↦ w (s+t)) :=
  ⟨h.1.comp (continuous_id.add continuous_const),h.2.comp_homeomorph (Homeomorph.addRight _)⟩

lemma Weight.reflect (h : Weight w) : Weight (fun s ↦ w (-s)) :=
  ⟨h.1.comp continuous_neg,h.2.comp_homeomorph (Homeomorph.neg _)⟩

variable (D : Chart K n)

def moment (w : ℝ → ℂ) (x : X.V) (f : Ambient K n → ℂ) (g : Ambient K n) :=
  w (level g) * sample x g * f g

lemma moment_cont (hw : Weight w) (x : X.V) {f : Ambient K n → ℂ} (hf : Continuous f) :
    Continuous (moment w x f) := ((hw.1.comp level_cont).mul (sample_cont x)).mul hf

lemma moment_auto (w : ℝ → ℂ) (x : X.V) {f : Ambient K n → ℂ} (hf : Auto (Gamma K n) f) :
    Auto (Gamma K n) (moment w x f) := by
  intro a g;rw [moment,level_auto,sample_auto x,hf];rfl

theorem moment_bound (hw : Weight w) (hx : OnUnitarySpectrum X) (x : X.V) (k : ℕ) :
    ∃ B C : ℝ, 0 ≤ C ∧ (∀ s, w s ≠ 0 → |s| ≤ B) ∧
      ∀ f : Ambient K n → ℂ, Continuous f → ∀ R : ℝ, 0 ≤ R →
      (∀ g, Reduced (split K n g) → |level g| ≤ B →
        ‖f g‖ ≤ R * Real.exp (k * logHeight (split K n g))) →
      Integrable (moment w x f) D.μ ∧
      (∫ g, ‖moment w x f g‖ ∂D.μ) ≤ C*R := by
  obtain ⟨B,M,hM,hm⟩ := hw.cap
  obtain ⟨L,hL,hl⟩ := sample_rapid hx x k B
  have hp : 0 ≤ ∫ g, decay g ∂D.μ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨B,M*L*(∫ g, decay g ∂D.μ), by positivity,fun _ hs ↦ (hm _ hs).1,fun f hf R hR h ↦ ?_⟩
  have h1 : ∀ᵐ g ∂D.μ, ‖moment w x f g‖ ≤ (M*L*R) * decay g := by
    filter_upwards [ae_restrict_mem D.measurable] with g hg
    by_cases he : w (level g) = 0
    · rw [moment,he,zero_mul,zero_mul,norm_zero];unfold decay;positivity
    obtain ⟨hb,hh⟩ := hm _ he
    have hr := D.reduced _ hg
    rw [moment,norm_mul,norm_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hh (norm_nonneg _)) (h _ hr hb)
      (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = M*R*(‖sample x g‖ * Real.exp (k * logHeight (split K n g))) := by ring
      _ ≤ M*R*(L*decay g) := mul_le_mul_of_nonneg_left (hl _ hr hb) (by positivity)
      _ = _ := by ring
  have hi := D.rapid.const_mul (M*L*R)
  have hg := hi.mono' (moment_cont hw x hf).aestronglyMeasurable h1
  refine ⟨hg,(integral_mono_ae hg.norm hi h1).trans ?_⟩
  rw [integral_const_mul];exact le_of_eq (by ring)

lemma moment_bounded (hw : Weight w) (hx : OnUnitarySpectrum X) (x : X.V)
    {f : Ambient K n → ℂ} (hf : Continuous f) {R : ℝ} (h : ∀ g, ‖f g‖ ≤ R) :
    Integrable (moment w x f) D.μ := by
  obtain ⟨_,_,_,_,hc⟩ := moment_bound D hw hx x 0
  exact (hc f hf R ((norm_nonneg _).trans (h 1)) fun g _ _ ↦ by simpa using h g).1

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
namespace Test
variable (F : Test K n)

theorem spike_gauge (hn : 0 < n) (B : ℝ) :
    ∃ (c : ℂ) (C : ℝ), 0 ≤ C ∧ ∀ g : Ambient K n, Reduced (split K n g) → level g ≤ B →
      ∀ t, 0 ≤ t → ‖F.spike (g * gauge K n t) - c * Real.exp t * Real.exp (level g)‖ ≤
      C * Real.exp (((2*dimRow K n+1:ℕ):ℝ)*logHeight (split K n g)) := by
  obtain ⟨c,C,hC,h⟩ := F.spike_error B
  refine ⟨c,C,hC,fun g hg hb t ht ↦ ?_⟩
  have hh := h g hg hb (t / dimRow K n) (by positivity)
  rw [mul_div_cancel₀ _ (by exact_mod_cast (dimRow_pos K hn).ne'),Real.exp_add,
    Complex.real_smul,Complex.ofReal_mul,mul_comm _ c,←mul_assoc c] at hh
  rw [gauge_central]
  exact hh

variable (D : Chart K n)
variable {w : ℝ → ℂ} {f : Ambient K n → ℂ}

def estimate (w : ℝ → ℂ) (x : X.V) (f : Ambient K n → ℂ) (t : ℝ) :=
  moment w x (fun g ↦ f g * F.spike (g * gauge K n t))

def residual (w : ℝ → ℂ) (x : X.V) (f : Ambient K n → ℂ) :=
  moment (fun s ↦ w s * Real.exp s) x f

theorem gauge_bound (hw : Weight w) (hx : OnUnitarySpectrum X) (x : X.V) :
    ∃ (c : ℂ) (M : ℝ), 0 ≤ M ∧ ∀ f : Ambient K n → ℂ, Continuous f →
    ∀ R : ℝ, 0 ≤ R → (∀ g, ‖f g‖ ≤ R) → ∀ t : ℝ, 0 ≤ t →
      Integrable (F.estimate w x f t) D.μ ∧
      ‖(∫ g, F.estimate w x f t g ∂D.μ) -
        (c * ∫ g, residual w x f g ∂D.μ) * Real.exp t‖ ≤ M*R := by
  let k := 2*dimRow K n+1
  obtain ⟨B,L,hL,_,hl⟩ := moment_bound D hw hx x k
  obtain ⟨c,C,hC,h⟩ := F.spike_gauge X.positive B
  refine ⟨c,L*C,by positivity,fun f hf R hR hr t ht ↦ ?_⟩
  let b (g : Ambient K n) := f g *
    (F.spike (g * gauge K n t) - c * Real.exp t * Real.exp (level g))
  have hb : Continuous b := hf.mul
    ((F.spike_cont.comp (continuous_id.mul continuous_const)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp level_cont.rexp)))
  have h1 : ∀ g, Reduced (split K n g) → |level g| ≤ B →
      ‖b g‖ ≤ (R*C)*Real.exp (k * logHeight (split K n g)) := by
    intro g hg he
    unfold b
    rw [norm_mul,mul_assoc R]
    exact mul_le_mul (hr g) (h _ hg (le_trans (le_abs_self _) he) _ ht)
      (norm_nonneg _) hR
  obtain ⟨hi,hh⟩ := hl b hb (R*C) (by positivity) h1
  have he : F.estimate w x f t = fun g ↦
      moment w x b g + (c * Real.exp t) * residual w x f g := by
    funext g;unfold estimate residual moment b;ring
  have h2 : Integrable (residual w x f) D.μ :=
    moment_bounded D hw.weighted hx x hf hr
  rw [he]
  refine ⟨hi.add (h2.const_mul _),?_⟩
  rw [integral_add hi (h2.const_mul _),integral_const_mul,mul_right_comm c,
    add_sub_cancel_right,mul_right_comm L,mul_assoc L]
  exact (norm_integral_le_integral_norm _).trans hh

end Test
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}

structure Bounded (f : Ambient K n → ℂ) (χ : ℝ → ℂ) : Prop where
  auto : Auto (Gamma K n) f
  cont : Continuous f
  cap : ∃ R : ℝ, 0 ≤ R ∧ ∀ g, ‖f g‖ ≤ R
  phase : Phase χ
  flow : ∀ g t, f (g * gauge K n t) = χ t * f g

lemma samples_bounded (h : OnUnitarySpectrum X) :
    ∃ χ, ∀ x : X.V, ∀ a : Ambient K n, Bounded (fun g ↦ sample x (g*a)) χ := by
  obtain ⟨χ,hχ,he⟩ := phase_exists h
  refine ⟨χ,fun x a ↦ ⟨test_auto (sample_auto x), (sample_cont x).comp
    (continuous_id.mul continuous_const),?_,hχ,?_⟩⟩
  · obtain ⟨R,hR,hr⟩ := sample_cap h x
    exact ⟨R,hR,fun g ↦ hr _⟩
  intro g t
  dsimp
  rw [mul_assoc,←gauge_central,←mul_assoc,he]

namespace Test
variable (F : Test K n) (D : Chart K n)
variable {w : ℝ → ℂ} {f : Ambient K n → ℂ} {χ ψ : ℝ → ℂ}

def kernel (w : ℝ → ℂ) (x : X.V) (f : Ambient K n → ℂ) (t : ℝ) :=
  moment (fun s ↦ w (s-t)) x (fun g ↦ f g * F.spike g)

lemma kernel_auto (w : ℝ → ℂ) (x : X.V) (h : Auto (Gamma K n) f) (t : ℝ) :
    Auto (Gamma K n) (F.kernel w x f t) := by
  apply moment_auto
  intro a g
  dsimp;rw [h,F.spike_auto]

lemma kernel_gauge (w : ℝ → ℂ) (x : X.V) (hf : Bounded f χ)
    (he : ∀ g t, sample x (g * gauge K n t) = ψ t * sample x g) (t : ℝ) :
    (fun g ↦ F.kernel w x f t (g * gauge K n t)) =
      fun g ↦ (ψ t * χ t) * F.estimate w x f t g := by
  funext g;dsimp only [kernel,estimate,moment]
  rw [level_add,gauge_level K X.positive,add_sub_cancel_right,he,hf.flow]
  ring

theorem kernel_estimate (hw : Weight w) (hx : OnUnitarySpectrum X) (x : X.V)
    (hp : Phase ψ) (he : ∀ g t, sample x (g * gauge K n t) = ψ t * sample x g) :
    ∃ (c : ℂ) (M : ℝ), 0 ≤ M ∧ ∀ f : Ambient K n → ℂ, Bounded f χ →
    ∀ R : ℝ, 0 ≤ R → (∀ g, ‖f g‖ ≤ R) → ∀ t : ℝ, 0 ≤ t →
      Integrable (F.kernel w x f t) D.μ ∧
      ‖(∫ g, F.kernel w x f t g ∂D.μ) -
        (c * ∫ g, residual w x f g ∂D.μ) * Real.exp t * (ψ t * χ t)‖ ≤ M*R := by
  obtain ⟨c,M,hM,h⟩ := F.gauge_bound D hw hx x
  refine ⟨c,M,hM,fun f hf R hR hr t ht ↦ ?_⟩
  obtain ⟨hi,hh⟩ := h f hf.cont R hR hr t ht
  have h1 := F.kernel_gauge w x hf he t
  have h2 := F.kernel_auto w x hf.auto t
  constructor
  · apply (D.toDomain.finite_shift h2 (gauge K n t)).mp
    rw [h1]; exact hi.const_mul _
  rw [←D.toDomain.int_shift h2 (gauge K n t),h1,integral_const_mul,
    mul_comm _ (ψ t * χ t),←mul_sub,norm_mul,norm_mul,hp.unit,hf.phase.unit,one_mul,one_mul]
  exact hh

theorem kernel_law (hw : Weight w) (hx : OnUnitarySpectrum X) (x : X.V)
    (hf : Bounded f χ) :
    ∃ (ψ : ℝ → ℂ) (c : ℂ), Phase ψ ∧
      (∀ g t, sample x (g * gauge K n t) = ψ t * sample x g) ∧
      Oscillatory (fun t ↦ ∫ g, F.kernel w x f t g ∂D.μ)
        (c * ∫ g, residual w x f g ∂D.μ) (fun t ↦ ψ t * χ t) := by
  obtain ⟨ψ,hp,he⟩ := phase_exists hx
  obtain ⟨c,M,hM,h⟩ := F.kernel_estimate (χ:=χ) D hw hx x hp (he x)
  obtain ⟨R,hR,hr⟩ := hf.cap
  refine ⟨ψ,c,hp,he x,fun s hs ↦ ⟨M*R,fun t ht ↦ ?_⟩⟩
  exact (h f hf R hR hr t ht.le).2.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (by positivity)))

end Test
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end




end


-- KMMixed
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
variable {w : ℝ → ℂ} {f : Ambient K n → ℂ}

def mixed (w : ℝ → ℂ) (x : X.V) (f : Ambient K n → ℂ) (t : ℝ) :=
  moment (fun s ↦ w (s-t)) x f

lemma mixed_auto (w : ℝ → ℂ) (x : X.V) (h : Auto (Gamma K n) f) (t : ℝ) :
    Auto (Gamma K n) (mixed w x f t) := moment_auto _ _ h

theorem mixed_estimate (D : Chart K n) (hw : Weight w) (hx : OnUnitarySpectrum X) (x : X.V) :
    ∃ B M : ℝ, 0 ≤ M ∧ ∀ f : Ambient K n → ℂ, Continuous f → Auto (Gamma K n) f →
    ∀ R : ℝ, 0 ≤ R → (∀ g, -B ≤ level g → ‖f g‖ ≤ R) → ∀ t : ℝ, 0 ≤ t →
      Integrable (mixed w x f t) D.μ ∧ ‖∫ g, mixed w x f t g ∂D.μ‖ ≤ M*R := by
  obtain ⟨B,M,hM,_,h⟩ := moment_bound D hw hx x 0
  obtain ⟨χ,hχ,he⟩ := phase_exists hx
  refine ⟨B,M,hM,fun f hf ha R hR hr t ht ↦ ?_⟩
  let b : Ambient K n → ℂ := fun g ↦ χ t * f (g*gauge K n t)
  have hb : Continuous b := continuous_const.mul
    (hf.comp (continuous_id.mul continuous_const))
  have h1 : ∀ g, Reduced (split K n g) → |level g| ≤ B →
      ‖b g‖ ≤ R * Real.exp ((0:ℕ) * logHeight (split K n g)) := by
    intro g _ hg
    unfold b
    rw [norm_mul,hχ.unit,one_mul,Nat.cast_zero,zero_mul,Real.exp_zero,mul_one]
    apply hr
    rw [level_add,gauge_level K X.positive]
    exact (abs_le.mp hg).1.trans (le_add_of_nonneg_right ht)
  have hu : (fun g ↦ mixed w x f t (g*gauge K n t)) = moment w x b := by
    funext g
    dsimp only [mixed,moment,b]
    rw [level_add,gauge_level K X.positive,add_sub_cancel_right,he]
    ring
  obtain ⟨hi,hh⟩ := h _ hb R hR h1
  have h2 := mixed_auto w x ha t
  constructor
  · apply (D.toDomain.finite_shift h2 (gauge K n t)).mp
    rw [hu];exact hi
  rw [←D.toDomain.int_shift h2 (gauge K n t),hu]
  exact (norm_integral_le_integral_norm _).trans hh

theorem mixed_law (D : Chart K n) (hw : Weight w) (hx : OnUnitarySpectrum X) (x : X.V)
    (hf : Continuous f) (ha : Auto (Gamma K n) f)
    (h : ∀ a : ℝ, ∃ R, ∀ g, a ≤ level g → ‖f g‖ ≤ R) :
    Oscillatory (fun t ↦ ∫ g, mixed w x f t g ∂D.μ) 0 (fun _ ↦ 1) := by
  obtain ⟨B,M,hM,hm⟩ := mixed_estimate D hw hx x
  obtain ⟨R,hR⟩ := h (-B)
  intro s hs
  refine ⟨M * max R 0,fun t ht ↦ ?_⟩
  rw [zero_mul,zero_mul,sub_zero]
  exact (hm f hf ha _ (le_max_right R 0) (fun _ hg ↦ (hR _ hg).trans (le_max_left _ _))
    t ht.le).2.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
def Marked (g : Point K n) (M : ℝ) : Prop :=
  ∃ (v : Arch K n) (w : Ultr K n) (c : Ix.{u} n → K), c ≠ 0 ∧
    (∀ i, ‖v i‖ ≤ M) ∧ (∀ i, w i ∈ O K) ∧
    g.1.val *ᵥ v = original K ∘ c ∧ g.2.val *ᵥ w = adele K ∘ c

variable {g : Point K n} {M : ℝ}

lemma Marked.invariant (h : Marked g M) (P : GL (Ix.{u} n) K) : Marked (rational P*g) M := by
  obtain ⟨v,w,c,hc,hv,hw,h1,h2⟩ := h
  refine ⟨v,w,P.val *ᵥ c,fun he ↦ hc (Matrix.mulVec_injective_of_isUnit P.isUnit ?_),hv,hw,?_,?_⟩
  · rw [he,mulVec_zero]
  · change ((rational P).1.val * g.1.val) *ᵥ v = _
    rw [←mulVec_mulVec,h1]
    exact (funext ((original K).map_mulVec P.val c)).symm
  · change ((rational P).2.val * g.2.val) *ᵥ w = _
    rw [←mulVec_mulVec,h2]
    exact (funext ((adele K).map_mulVec P.val c)).symm

lemma Marked.lower (h : Marked g M) (hg : Reduced g) :
    ∃ i, 1 ≤ (n * M) * size g i := by
  obtain ⟨v,w,c,hc,hv,hw,h1,h2⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  refine ⟨i,?_⟩
  have h3 : 1 ≤ ‖original K (c i)‖ := by
    by_contra! hs
    apply hi
    apply no_small
    refine ⟨fun σ ↦ (norm_le_pi_norm _ _).trans_lt hs,?_⟩
    apply integral_range
    change (adele K ∘ c) i ∈ O K
    rw [←h2]
    exact (O K).sum_mem (fun j _ ↦ mul_int (hg.integral i j) (hw j))
  refine h3.trans ?_
  change ‖(original K ∘ c) i‖ ≤ _
  rw [←h1,mul_assoc,mul_comm M,←nsmul_eq_mul]
  have hh := norm_sum_le_of_le Finset.univ
    (f:=fun j ↦ g.1.val i j * v j) (n:=fun _ ↦ size g i * M)
    (fun j _ ↦ (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm (g.1.val i) j)
      (hv j) (norm_nonneg _) (size_pos g i).le))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_ulift,Fintype.card_fin] at hh
  exact hh

lemma depth_compare {d u r : ℝ} (hu : 0 < u) (hr : 0 < r) (h : 1 ≤ r * u) (N k : ℕ) :
    Real.exp (k*d) ≤ Real.exp (k*|N*Real.log u + d|) * r^(k*N) := by
  rw [←Real.exp_log hr,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,
    Nat.cast_mul]
  have h1 := Real.log_nonneg h
  rw [Real.log_mul hr.ne' hu.ne'] at h1
  have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) h1
  rw [mul_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [h2,le_abs_self (N * Real.log u + d)]) (Nat.cast_nonneg k)

theorem rapid_marked (hx : OnUnitarySpectrum X) (x : X.V) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Point K n) (M : ℝ), 0 < M → Marked g M →
      ‖ev x g‖ * Real.exp (k * depth g) ≤ C * (n*M)^(k*dimRow K n) := by
  obtain ⟨C,hC,hc⟩ := rapid_row (unit_bounds hx) x k
  refine ⟨C,hC,fun g M hm h ↦ ?_⟩
  obtain ⟨P,hp⟩ := Spectrum.reduce g
  obtain ⟨i,hi⟩ := (h.invariant P).lower hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast X.positive
  have h' := hc _ hp i
  rw [depth_mul,depth_rational,zero_add,ev,X.discrete.left _ x.property] at h'
  refine (mul_le_mul_of_nonneg_left
    (depth_compare (d:=depth g) (size_pos _ i) (mul_pos hn hm) hi (dimRow K n) k)
    (norm_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right h' (by positivity)

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}

lemma marks_from_pin {p : Point K n} {j : Ix.{u} n} (hp : Pins p j)
    {a : Point K n} {M : ℝ} {d : K} (hd : d ≠ 0)
    (ha : ∀ i, ‖(a.1⁻¹).val i j * original K d‖ ≤ M)
    (hf : ∀ i, (a.2⁻¹).val i j * adele K d ∈ O K) : Marked (p*a) M := by
  let v (i : Ix.{u} n) := (a.1⁻¹).val i j * original K d
  let w (i : Ix.{u} n) := (a.2⁻¹).val i j * adele K d
  let c (i : Ix.{u} n) := (1 : Matrix (Ix.{u} n) (Ix.{u} n) K) i j * d
  have e {R : Type u} [CommRing R] (q b : GL (Ix.{u} n) R) (r : K →+* R)
      (h : ∀ i, q.val i j = (1:Matrix (Ix.{u} n) (Ix.{u} n) R) i j) :
      (q*b).val *ᵥ (fun i ↦ (b⁻¹).val i j * r d) = r ∘ c := by
    funext i
    have h1 : (q*b).val * (b⁻¹).val = q.val := by
      rw [Units.val_mul,mul_assoc,Units.mul_inv,mul_one]
    change ∑ k, (q*b).val i k * ((b⁻¹).val k j * r d) = r (c i)
    simp only [←mul_assoc,←Finset.sum_mul,←Matrix.mul_apply,h1,h,c,map_mul]
    rw [Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  refine ⟨v,w,c,?_,ha,hf,e p.1 a.1 _ hp.1,e p.2 a.2 _ hp.2⟩
  intro he
  have hh := congrFun he j
  exact hd (by simpa only [c,Matrix.one_apply_eq,one_mul,Pi.zero_apply] using hh)

lemma weighted_rapid (hx : OnUnitarySpectrum X) (x : X.V) (s b r : ℝ) :
    ∃ (k : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ (g : Point K n) (U : ℝ), 0 < U → Marked g U →
      b ≤ depth g → ‖ev x g‖ * Real.exp (s*depth g) ≤
      M * U^k * Real.exp (-r*depth g) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (r+s)
  obtain ⟨C,hC,hc⟩ := rapid_marked hx x k
  refine ⟨k*dimRow K n,C * n^(k*dimRow K n) * Real.exp ((r+s-k)*b),by positivity,?_⟩
  intro g U hu hg hd
  have he : s*depth g ≤ k*depth g + ((r+s-k)*b + -r*depth g) := by
    nlinarith only [mul_le_mul_of_nonpos_left hd (sub_nonpos.mpr hk.le)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (norm_nonneg _)).trans ?_
  rw [Real.exp_add,←mul_assoc,Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (hc _ _ hu hg) (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow];ring

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end




end
