import CoreBatch10093
import JrAutoLLCParabolic




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.Journal.PartialFlags
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {P : Panel.Place.{u}}
    {i j : ι} {σ : Equiv.Perm ι}

theorem left_descent (h : σ ≠ 1) : ∃ i j, i ⋖ j ∧ σ.symm j < σ.symm i := by
  letI : LocallyFiniteOrder ι := Fintype.toLocallyFiniteOrder
  by_contra! hp
  have hs : StrictMono σ.symm := by
    apply (strictMono_iff_forall_covBy _).mpr
    exact fun i j hij ↦ lt_of_le_of_ne (hp i j hij) (σ.symm.injective.ne hij.lt.ne)
  have he : σ.symm = 1 := by
    apply moves
    intro i
    apply wellFounded_lt.induction i
    intro j ih
    exact le_of_not_gt (fun hi ↦ (not_lt_of_ge (ih _ hi)) (hs hi))
  exact h (inv_eq_one.mp he)

theorem parabolic_closed [TopologicalSpace F] [T2Space F] (d : ι → ι) :
    IsClosed (parabolic F d : Set (GL ι F)) := by
  change IsClosed {g : GL ι F | g ∈ parabolic F d}
  simp only [parabolic_iff,Set.setOf_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

def root (h : i ⋖ j) (c : F) : GL ι F :=
  GeneralLinearGroup.mkOfDetNeZero (transvection i j c)
    (by rw [Matrix.det_transvection_of_ne _ _ h.lt.ne]; exact one_ne_zero)

theorem root_val (h : i ⋖ j) (c : F) (a b : ι) :
    (root h c).val a b = (1 : Matrix ι ι F) a b + if a = i ∧ b = j then c else 0 := by
  change transvection i j c a b = _
  simp only [transvection,add_apply,stdBasisMatrix,of_apply,eq_comm]

theorem root_neg (h : i ⋖ j) (c : F) : root h (-c) * root h c = 1 := by
  apply Units.ext
  change transvection i j (-c) * transvection i j c = (1 : Matrix ι ι F)
  rw [transvection_mul_transvection_same _ _ h.lt.ne,neg_add_cancel]
  simp

theorem root_step (h : i ⋖ j) (c : F) : root h c ∈ parabolic F (erase i j) := by
  apply parabolic_iff.mpr
  intro a b hab
  rw [root_val,Matrix.one_apply_ne ((erase_mono h).reflect_lt hab).ne,zero_add]
  apply if_neg
  rintro ⟨rfl,rfl⟩
  simp [erase,h.lt.ne] at hab

theorem one_upper_entry (h : i ⋖ j) {g : GL ι F} (hg : g ∈ parabolic F (erase i j))
    (he : g.val i j = 0) : g ∈ lower ι F := by
  apply lower_iff.mpr
  intro a b hab
  by_cases h' : a = i ∧ b = j
  · rw [h'.1,h'.2,he]
  exact erase_entry h hg hab h'

theorem slide (h : i ⋖ j) {g : GL ι F} (hg : g ∈ parabolic F (erase i j))
    (hn : g ∉ lower ι F) {c : F} (hc : c ≠ 0) :
    ∃ t : F, g * clearColumn h t * root h (-c) ∈ lower ι F := by
  have hx : g.val i j ≠ 0 := fun he ↦ hn (one_upper_entry h hg he)
  let t := c⁻¹ - g.val i i / g.val i j
  refine ⟨t,one_upper_entry h ((parabolic F (erase i j)).mul_mem
    ((parabolic F _).mul_mem hg (contains (erase_mono h) (clear_lower h t))) (root_step h _)) ?_⟩
  change ((g.val * transvection j i t) * transvection i j (-c)) i j = 0
  rw [mul_transvection_apply_same,mul_transvection_apply_of_ne _ _ _ _ h.lt.ne',
    mul_transvection_apply_same,show t = c⁻¹ - g.val i i / g.val i j from rfl,
    sub_mul,div_mul_cancel₀ _ hx,add_sub_cancel,neg_mul,mul_inv_cancel_left₀ hc,add_neg_cancel]

theorem lower_after_w (h : i ⋖ j) (hd : σ.symm j < σ.symm i) (c : F) :
    (weyl ι F σ)⁻¹ * clearColumn h c * weyl ι F σ ∈ Nplus ι F := by
  let y := (weyl ι F σ)⁻¹ * clearColumn h c * weyl ι F σ
  have he (a b : ι) : y.val a b = (clearColumn h c).val (σ a) (σ b) := by
    rw [← weyl_conj σ y a b]
    simp [y,mul_assoc]
  have hf (a b : ι) (hba : b ≤ a) : y.val a b = (1 : Matrix ι ι F) a b := by
    rw [he]
    change transvection j i c (σ a) (σ b) = _
    rw [transvection,add_apply,stdBasisMatrix,of_apply,if_neg,add_zero]
    · simp [Matrix.one_apply]
    rintro ⟨ha,hb⟩
    rw [ha,hb,σ.symm_apply_apply,σ.symm_apply_apply] at hd
    exact (not_lt_of_ge hba) hd
  exact nplus_iff.mpr ⟨fun a b hab ↦ (hf a b hab.le).trans (Matrix.one_apply_ne hab.ne'),
    fun a ↦ (hf _ _ le_rfl).trans (Matrix.one_apply_eq _)⟩

theorem root_not_orbit (h : i ⋖ j) (hd : σ.symm j < σ.symm i) {c : F} (hc : c ≠ 0)
    {b n : GL ι F} (hb : b ∈ lower ι F) (hn : n ∈ Nplus ι F) :
    root h c * weyl ι F σ ≠ b * weyl ι F σ * n := by
  intro he
  let w := weyl ι F σ
  let y := w * n⁻¹ * w⁻¹
  have hy : root h c * y = b := by
    unfold y w
    rw [← mul_assoc,← mul_assoc,he,mul_inv_cancel_right,mul_inv_cancel_right]
  have e (a b : ι) : y.val a b = n⁻¹.val (σ.symm a) (σ.symm b) := by
    simpa only [σ.apply_symm_apply] using weyl_conj σ n⁻¹ (σ.symm a) (σ.symm b)
  have h₀ := lower_iff.mp hb i j h.lt
  rw [← hy] at h₀
  change (transvection i j c * y.val) i j = 0 at h₀
  have hin := nplus_iff.mp ((Nplus ι F).inv_mem hn)
  rw [transvection_mul_apply_same,e,e,hin.1 _ _ hd,hin.2,mul_one,zero_add] at h₀
  exact hc h₀

end BUFM.LLC
end
