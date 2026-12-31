import CoreBatch00342
import Mathlib.RingTheory.Valuation.LocalSubring
import CoreBatch00280


-- Positive.FlagChartEvaluation
section


/-! # Affine coordinate maps and their effect on the topology -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}
open Topology TopologicalSpace

namespace Space
variable [Fintype J]


abbrev cell (d : J → Index ι) (B : Type u) [CommRing B] (σ : J → Equiv.Perm ι) :=
  family d (MvPolynomial.C : B →+* Coord d B) (representatives d σ MvPolynomial.X)

theorem cell_field (σ : J → Equiv.Perm ι) (f : Coord d B →+* E) :
    cell d B σ (kernelPoint f) =
    pt d (f.comp C) (representatives d σ (f ∘ X)) := by
  change evaluate _ _ _ _ = _
  rw [on_field,change_rep]

theorem cell_eval (σ : J → Equiv.Perm ι) (b : B →+* E) (x : Slots d → E) :
    cell d B σ (kernelPoint (eval₂Hom b x)) = pt d b (representatives d σ x) := by
  rw [cell_field,show (eval₂Hom b x).comp C = b by ext r; simp,
    show ⇑(eval₂Hom b x) ∘ X = x by funext i; simp]

theorem detects (σ : J → Equiv.Perm ι) (P : Coord d B) (q : PrimeSpectrum (Coord d B)) :
    cell d B σ q ∈ hit σ P ↔ P ∉ q.asIdeal := by
  obtain ⟨E,_,f,rfl⟩ := generic_point q
  rw [cell_field]
  change P ∈ locusTest _ _ _ _ ↔ f P ≠ 0
  rw [eval_test _ _ (transition.refl d (representatives d σ (f ∘ X)))]
  have he : eval₂Hom (f.comp C) (f ∘ X) = f := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  rw [he]

theorem image_open (σ : J → Equiv.Perm ι) (P : Coord d B) :
    (cell d B σ) '' (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (Coord d B))) =
      hit σ P := by
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (detects σ P q).mpr hq
  obtain ⟨E,_,b,U,rfl⟩ := exists_pt z
  rintro ⟨x,hx,hp⟩
  exact ⟨kernelPoint (eval₂Hom b x),hp,
    (cell_eval σ b x).trans (Space.ext rfl (unchanged b hx.symm))⟩

end Space

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagChartEmbedding
section


/-! # The coordinate maps are open embeddings and represent local points -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}
open Topology TopologicalSpace

namespace Space
variable [Fintype J]


theorem embedding (d : J → Index ι) (B : Type u) [CommRing B] (σ : J → Equiv.Perm ι) :
    IsOpenEmbedding (cell d B σ) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (cell d B σ).continuous ?_ ?_
  · intro z y he
    apply PrimeSpectrum.ext
    ext P
    exact not_iff_not.mp (by rw [← detects σ,he,detects])
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.isOpenMap_iff.mpr
  rintro W ⟨P,rfl⟩
  rw [image_open]
  exact opened σ P

theorem in_chart (b : B →+* E) (U : Frames J ι E) :
    pt d b U ∈ Set.range (cell d B σ) ↔ ∃ x, transition d U (representatives d σ x) := by
  constructor
  · rintro ⟨q,hq⟩
    have h : cell d B σ q ∈ hit σ 1 := (detects σ 1 q).mpr
      (q.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr)
    rw [hq] at h
    obtain ⟨x,hx,-⟩ := h
    exact ⟨x,hx⟩
  rintro ⟨x,hx⟩
  exact ⟨_, (cell_eval σ b x).trans (Space.ext rfl (unchanged b hx.symm))⟩

omit [Fintype J] in
theorem mono (f g : Coord d B →+* Λ) (he : f.comp C = g.comp C)
    (ht : transition d (change f (representatives d σ X)) (change g (representatives d σ X))) :
    f = g := by
  rw [change_rep,change_rep] at ht
  exact MvPolynomial.ringHom_ext (fun b ↦ DFunLike.congr_fun he b)
    (fun i ↦ congrFun (unique_rep ht) i)

theorem local_lift [IsLocalRing Λ] [IsNoetherianRing Λ]
    (b : B →+* Λ) (U : Frames J ι Λ)
    (hm : family d b U (kernelPoint (residue Λ)) ∈ Set.range (cell d B σ)) :
    ∃ f : Coord d B →+* Λ, f.comp C = b ∧ transition d (change f (representatives d σ X)) U := by
  have he : family d b U (kernelPoint (residue Λ)) = _ := on_field d b U (residue Λ)
  rw [he,in_chart] at hm
  obtain ⟨x,hx⟩ := hm
  obtain ⟨y,hy⟩ := lift_within hx.symm
  refine ⟨eval₂Hom b y,by ext r; simp,?_⟩
  rw [change_rep,show ⇑(eval₂Hom b y) ∘ X = y by funext k; simp]
  exact hy

end Space

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagValuationPivot
section


/-! # Pivots of maximal absolute value in an invertible matrix -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

namespace Pivot
variable {U V W : GL ι E} {O : ValuationSubring E} {n : ℕ} {i j k : ι}


theorem maximal (O : ValuationSubring E) (U : GL ι E) (j : ι) :
    ∃ k, U.val k j ≠ 0 ∧ ∀ i, U.val i j * (U.val k j)⁻¹ ∈ O := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ O.valuation (U.val i j)) ⟨j,Finset.mem_univ _⟩
  have hv (i : ι) := (O.valuation_le_iff (U.val i j) (U.val k j)).mp (hk i (Finset.mem_univ _))
  have hn : U.val k j ≠ 0 := by
    intro he
    have hz (i) : U.val i j = 0 := by
      obtain ⟨a,ha⟩ := hv i
      rw [← ha,he,mul_zero]
    have h := Matrix.ext_iff.mpr U.inv_val j j
    simp [Matrix.mul_apply,hz] at h
  refine ⟨k,hn,fun i ↦ ?_⟩
  obtain ⟨a,ha⟩ := hv i
  rw [← ha,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  exact a.prop

def IntegralStart (O : ValuationSubring E) (o : Index ι) (U : GL ι E) (n : ℕ) :=
  ∀ j, rankOf o j < n → (∀ i, U.val i j ∈ O) ∧
    ∀ i, rankOf o i ≤ rankOf o j → U.val i j = (1 : Matrix ι ι E) i j

def Upper (o : Index ι) (U : GL ι E) := On (upper (rankOf o)) U.val

theorem Upper.mul (h : Upper o U) (h' : Upper o V) : Upper o (U*V) :=
  Pattern.multiply (upper_order _) h h'

theorem upper_transvection (h : rankOf o i < rankOf o j) (c : E) :
    On (upper (rankOf o)) (transvection i j c) := by
  intro a b hab
  have hn : a ≠ b := fun he ↦ hab (le_of_eq (congrArg (rankOf o) he))
  have ht : ¬(i = a ∧ j = b) := by
    rintro ⟨rfl,rfl⟩
    exact hab h.le
  simp [transvection,stdBasisMatrix,hn,ht]

end Pivot

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagEliminateColumn
section


/-! # Clearing the part of a column in all preceding rows by upper triangular operations -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

namespace Pivot
variable {U V W : GL ι E} {O : ValuationSubring E} {n : ℕ} {i j k : ι}


theorem fix_column (U : GL ι E) (hij : rankOf o i < rankOf o j)
    (hi : ∀ a, rankOf o a ≤ rankOf o i → U.val a i = (1 : Matrix ι ι E) a i) :
    ∃ V : GL ι E, Upper o V ∧ (∀ k, k ≠ j → ∀ a, (U*V).val a k = U.val a k) ∧
      (U*V).val i j = 0 ∧ ∀ a, rankOf o a < rankOf o i → (U*V).val a j = U.val a j := by
  have hn : i ≠ j := fun e ↦ hij.ne (congrArg (rankOf o) e)
  let c := -U.val i j
  have hv : IsUnit (transvection i j c) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_transvection_of_ne _ _ hn]
    exact isUnit_one
  refine ⟨hv.unit,upper_transvection hij c,fun k hk a ↦ ?_,?_,fun a ha ↦ ?_⟩
  · exact mul_transvection_apply_of_ne i j a k hk c U.val
  · rw [Units.val_mul,hv.unit_spec,mul_transvection_apply_same,hi i le_rfl,
      one_apply_eq,mul_one]
    exact add_neg_cancel _
  have h : a ≠ i := fun e ↦ ha.ne (congrArg (rankOf o) e)
  rw [Units.val_mul,hv.unit_spec,mul_transvection_apply_same,hi a ha.le,one_apply_ne h,
    mul_zero,add_zero]

theorem clear_front (hu : IntegralStart O o U n) (hj : rankOf o j = n)
    (r : ℕ) (hr : r ≤ n) :
    ∃ V : GL ι E, Upper o V ∧ (∀ k, k ≠ j → ∀ a, (U*V).val a k = U.val a k) ∧
      ∀ a, rankOf o a < r → (U*V).val a j = 0 := by
  induction r with
  | zero => exact ⟨1,identity (upper_order _),by simp,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ r ih =>
    obtain ⟨V,hv,he,hz⟩ := ih (by omega)
    have hn : n < Fintype.card ι := hj ▸ (o j).isLt
    let i := o.symm ⟨r,by omega⟩
    have hi : rankOf o i = r := by simp [i,rankOf]
    have hij : rankOf o i < rankOf o j := by omega
    have hne : i ≠ j := fun e ↦ hij.ne (congrArg (rankOf o) e)
    obtain ⟨W,hw,hc,ha,hb⟩ := fix_column (U*V) hij
      (fun a h ↦ (he i hne a).trans ((hu i (by omega)).2 a h))
    refine ⟨V*W,hv.mul hw,fun k hk a ↦ ?_,fun a h ↦ ?_⟩
    · rw [← mul_assoc,hc k hk,he k hk]
    rw [← mul_assoc]
    by_cases heq : a = i
    · rwa [heq]
    have hl : rankOf o a ≠ rankOf o i := fun e ↦ heq (o.injective (Fin.ext e))
    rw [hb a (by omega),hz a (by omega)]

end Pivot

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagBoundedStep
section


/-! # Enlarging an integral normalized frame by one column -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

namespace Pivot
variable {U V W : GL ι E} {O : ValuationSubring E} {n : ℕ} {i j k : ι}


theorem scaling (o : Index ι) (U : GL ι E) (j : ι) {c : E} (hc : c ≠ 0) :
    ∃ V : GL ι E, Upper o V ∧
      (∀ k, k ≠ j → ∀ a, (U*V).val a k = U.val a k) ∧
      ∀ a, (U*V).val a j = U.val a j * c := by
  let d : ι → E := fun i ↦ if i = j then c else 1
  have hu : On (upper (rankOf o)) (diagonal d) :=
    fun a b he ↦ diagonal_apply_ne _ (fun h ↦ he (le_of_eq (congrArg _ h)))
  have h : IsUnit (diagonal d) := Patch.triangular_unit hu fun a ↦ by
    rw [diagonal_apply_eq]
    unfold d
    split
    · exact hc
    exact one_ne_zero
  refine ⟨h.unit,hu,fun k hk a ↦ ?_, fun a ↦ ?_⟩
  · rw [Units.val_mul,h.unit_spec,mul_diagonal]
    simp [d,hk]
  rw [Units.val_mul,h.unit_spec,mul_diagonal]
  simp [d]

theorem insert_column (hu : IntegralStart O o U n) (hj : rankOf o j = n)
    (hz : ∀ a, rankOf o a < n → U.val a j = 0) :
    ∃ (σ : Equiv.Perm ι) (V : GL ι E), Upper o V ∧
      IntegralStart O o (rows E σ * (U*V)) (n+1) := by
  obtain ⟨k,hk,hO⟩ := maximal O U j
  have hk' : n ≤ rankOf o k := le_of_not_gt fun h ↦ hk (hz _ h)
  obtain ⟨V,hv,he,hs⟩ := scaling o U j (inv_ne_zero hk)
  let σ := Equiv.swap j k
  have front (i) (hi : rankOf o i < n) : σ i = i :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst i; omega) (fun h ↦ by subst i; omega)
  refine ⟨σ,V,hv,fun l hl ↦ ?_⟩
  by_cases h : l = j
  · subst l
    refine ⟨fun i ↦ ?_,fun i hi ↦ ?_⟩
    · rw [rows_apply,hs]
      exact hO _
    rw [rows_apply,hs]
    by_cases hm : i = j
    · subst i
      rw [show σ j = k from Equiv.swap_apply_left _ _,mul_inv_cancel₀ hk,one_apply_eq]
    have hne : rankOf o i ≠ rankOf o j := fun e ↦ hm (o.injective (Fin.ext e))
    rw [front i (by omega),hz i (by omega),zero_mul,one_apply_ne hm]
  have hne : rankOf o l ≠ rankOf o j := fun e ↦ h (o.injective (Fin.ext e))
  obtain ⟨ha,hb⟩ := hu l (by omega)
  refine ⟨fun i ↦ ?_,fun i hi ↦ ?_⟩
  · rw [rows_apply,he l h]
    exact ha _
  rw [rows_apply,he l h,front i (by omega),hb i hi]

end Pivot

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagIntegralReduction
section


/-! # Every valued field flag lies on an affine cell with integral coordinates -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

namespace Pivot
variable {U V W : GL ι E} {O : ValuationSubring E} {n : ℕ} {i j k : ι}


theorem initial_columns (O : ValuationSubring E) (o : Index ι) (U : GL ι E)
    (n : ℕ) (hn : n ≤ Fintype.card ι) :
    ∃ (σ : Equiv.Perm ι) (V : GL ι E), Upper o V ∧ IntegralStart O o (rows E σ * (U*V)) n := by
  induction n with
  | zero => exact ⟨1,1,identity (upper_order _),fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨σ,V,hv,hx⟩ := ih (by omega)
    let j := o.symm ⟨n,hn⟩
    have hj : rankOf o j = n := by simp [j,rankOf]
    obtain ⟨W,hw,he,hz⟩ := clear_front hx hj n le_rfl
    have hu : IntegralStart O o ((rows E σ * (U*V))*W) n := by
      intro k hk
      have hne : k ≠ j := fun h ↦ by subst k; omega
      simp only [he k hne]
      exact hx k hk
    obtain ⟨τ,L,hl,hh⟩ := insert_column hu hj hz
    refine ⟨σ*τ,V*W*L,(hv.mul hw).mul hl,?_⟩
    have e : rows E (σ*τ) * (U*(V*W*L)) = rows E τ * (rows E σ * (U*V)*W*L) := by
      simp only [mul_assoc]
      apply Units.ext
      ext a b
      rw [rows_apply,rows_apply,rows_apply]
      rfl
    rw [e]
    exact hh

theorem integral (O : ValuationSubring E) (o : Index ι) (U : GL ι E) :
    ∃ (σ : Equiv.Perm ι) (x : Roots (rankOf o) → O),
      On (upper (rankOf o)) (U.inv * ((rows E σ)⁻¹ *
        rep o (fun k ↦ (x k).val)).val) := by
  obtain ⟨σ,V,hv,hx⟩ := initial_columns O o U _ le_rfl
  let M := rows E σ * (U*V)
  have h : Reduced o M.val := fun i j ↦ (hx j (o j).isLt).2 i
  refine ⟨σ,fun k ↦ ⟨M.val k.val.2 k.val.1,(hx _ (o k.val.1).isLt).1 _⟩,?_⟩
  rw [unpack h]
  unfold M
  rw [inv_mul_cancel_left,Units.val_mul,← Matrix.mul_assoc,U.inv_val,Matrix.one_mul]
  exact hv

end Pivot

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagValuationCover
section


/-! # The finite affine covering and integral representatives over valuation rings -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}
open Topology TopologicalSpace

namespace Space
variable [Fintype J]


omit [Fintype J] in
theorem integral_reps (d : J → Index ι) (U : Frames J ι E) (O : ValuationSubring E) :
    ∃ (σ : J → Equiv.Perm ι) (x : Slots d → O),
      transition d U (change O.subtype (representatives d σ x)) := by
  choose σ x hx using fun j ↦ Pivot.integral O (d j) (U j)
  refine ⟨σ,fun k ↦ x k.1 k.2,?_⟩
  rw [change_rep]
  intro j
  exact hx j

theorem cover (x : Space d B) : ∃ σ, x ∈ Set.range (cell d B σ) := by
  obtain ⟨E,_,b,U,rfl⟩ := exists_pt x
  obtain ⟨σ,y,h⟩ := integral_reps d U (⊤ : ValuationSubring E)
  rw [change_rep] at h
  exact ⟨σ,(in_chart _ _).mpr ⟨_,h⟩⟩

theorem union_cells (d : J → Index ι) (B : Type u) [CommRing B] :
    (⋃ σ, Set.range (cell d B σ)) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (cover x)

instance : QuasiSober (Space d B) := by
  let S := Set.range (fun σ ↦ Set.range (cell d B σ))
  haveI : ∀ s : S, QuasiSober s.val := by
    rintro ⟨_,σ,rfl⟩
    exact (embedding d B σ).isEmbedding.toHomeomorph.symm.isOpenEmbedding.quasiSober
  apply quasiSober_of_open_cover S
  · rintro ⟨_,σ,rfl⟩
    exact (embedding d B σ).isOpen_range
  unfold S
  rw [Set.sUnion_range]
  exact union_cells d B

instance [IsNoetherianRing B] : NoetherianSpace (Space d B) := by
  haveI h (σ) : NoetherianSpace (Set.range (cell d B σ)) :=
    NoetherianSpace.range _ (cell d B σ).continuous
  have ht := NoetherianSpace.iUnion (fun σ ↦ Set.range (cell d B σ))
  rw [union_cells] at ht
  exact noetherian_univ_iff.mp ht

end Space

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagValuationCenter
section



/-! # A valuation ring centered at a prescribed specialization -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}
open Topology TopologicalSpace

namespace Space
variable [Fintype J]


theorem center (b : B →+* E) (q : PrimeSpectrum B)
    (hs : kernelPoint b ⤳ q) :
    ∃ (O : ValuationSubring E) (a : B →+* O),
      O.subtype.comp a = b ∧ kernelPoint ((residue O).comp a) = q := by
  let R := Localization.AtPrime q.asIdeal
  let i := algebraMap B R
  have hl : RingHom.ker b ≤ q.asIdeal := (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr
    ((PrimeSpectrum.le_iff_specializes _ _).mpr hs)
  have hu (t : q.asIdeal.primeCompl) : IsUnit (b t.val) :=
    isUnit_iff_ne_zero.mpr fun he ↦ t.prop (hl he)
  let g : R →+* E := IsLocalization.lift hu
  obtain ⟨O,ho,hg⟩ := exists_factor_valuationRing g
  let r : R →+* O := g.codRestrict O.toSubring ho
  haveI : IsLocalHom r := hg
  refine ⟨O,r.comp i, IsLocalization.lift_comp hu, PrimeSpectrum.ext ?_⟩
  ext x
  change residue O (r (i x)) = 0 ↔ _
  rw [residue_eq_zero_iff,mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff R q.asIdeal x

theorem valuation_specialization (O : ValuationSubring E) :
    kernelPoint O.subtype ⤳ kernelPoint (residue O) := by
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  apply (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp
  intro x hx
  have hx' : x = 0 := Subtype.ext hx
  rw [hx']
  exact Ideal.zero_mem _

theorem specialize (x : Space d B) (q : PrimeSpectrum B) (h : x.base ⤳ q) :
    ∃ y : Space d B, x ⤳ y ∧ y.base = q := by
  obtain ⟨E,_,b,U,rfl⟩ := exists_pt x
  obtain ⟨O,a,ha,hq⟩ := center b q h
  obtain ⟨σ,z,hz⟩ := integral_reps d U O
  let V := representatives d σ z
  have he : evaluate d a V (kernelPoint O.subtype) = pt d b U := by
    rw [on_field,ha]
    exact Space.ext rfl (unchanged b hz.symm)
  refine ⟨evaluate d a V (kernelPoint (residue O)),?_,?_⟩
  · rw [← he]
    exact (valuation_specialization O).map (continuous_eval d a V)
  rw [on_field]
  exact hq

end Space

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagClosedProjection
section


/-! # Closedness of the structural projection by valuation centers and generic points -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}
open Topology TopologicalSpace

namespace Space
variable [Fintype J]


theorem generic_image (x : Space d B) {s : Set (Space d B)} (h : IsGenericPoint x s) :
    base '' s = closure {x.base} := by
  ext q
  rw [← specializes_iff_mem_closure]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (h.specializes hy).map cont
  intro hs
  obtain ⟨y,hy,hq⟩ := specialize x q hs
  exact ⟨y,by rw [← h.def]; exact specializes_iff_mem_closure.mp hy,hq⟩

theorem isClosed_base [IsNoetherianRing B] : IsClosedMap (base (d:=d) (B:=B)) := by
  intro s hs
  obtain ⟨S,hf,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  have hu : base '' s = ⋃ t ∈ S, base '' t := by
    rw [he,Set.sUnion_eq_biUnion,Set.image_iUnion]
    simp only [Set.image_iUnion]
  rw [hu]
  apply hf.isClosed_biUnion
  intro t ht
  obtain ⟨x,hx⟩ := QuasiSober.sober (hi t ht) (hc t ht)
  rw [generic_image x hx]
  exact isClosed_closure

def variety (d : J → Index ι) (B : Type u) [CommRing B] [IsNoetherianRing B] :
    Variety d B where
  Y := Space d B
  P := ⟨base,cont,isClosed_base⟩
  family := family d
  over := underlying d
  natural := natural d
  basis := fun b _ _ ↦ basis b

end Space

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagAtlasTheorem
section


/-! # A covered complete-flag scheme over an arbitrary Noetherian base -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}
open Topology TopologicalSpace

namespace Space
variable [Fintype J]


def patch (d : J → Index ι) (B : Type u) [CommRing B] [IsNoetherianRing B]
    (σ : J → Equiv.Perm ι) : (variety d B).Chart where
  D := Coord d B
  j := C
  ft := by
    rw [← MvPolynomial.algebraMap_eq, algebraMap_finiteType_iff_algebra_finiteType]
    exact Algebra.FiniteType.mvPolynomial B (Slots d)
  U := representatives d σ X
  emb := embedding d B σ
  mono := fun f g ↦ mono (σ:=σ) f g
  localPoint := fun b U ↦ local_lift (σ:=σ) b U

theorem covered (d : J → Index ι) (B : Type u) [CommRing B] [IsNoetherianRing B] :
    (variety d B).Covered := by
  intro y
  obtain ⟨σ,hσ⟩ := cover (d:=d) (B:=B) y
  exact ⟨patch d B σ,hσ⟩

theorem projectivity : Projectivity.{u} := by
  intro B ι J _ _ _ _ _ d
  letI := Fintype.ofFinite J
  exact ⟨variety d B,covered d B⟩

end Space

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.CompositionSeriesWithSpecifiedSimpleQuotients
section


/-! # Composition series with specified simple quotients and maps to a simple representation -/
noncomputable section
namespace BUFM.Jacquet.Factors
universe u
set_option maxHeartbeats 1200000
variable {G F V W X Y : Type u} [Group G] [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F X}
    {b : G →* Module.End F Y}
def simple (r : G →* Module.End F V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule F V, Preserved r U → U = ⊥ ∨ U = ⊤

def quotientOf (r : G →* Module.End F V) (s : G →* Module.End F W) : Prop :=
  ∃ p : W →ₗ[F] V, Function.Surjective p ∧ ∀ g x, p (s g x) = r g (p x)

def constituent (r : G →* Module.End F V) (s : G →* Module.End F W) : Prop :=
  ∃ (U : Submodule F W) (h : Preserved s U), quotientOf r h.subaction

structure Factor (G F : Type u) [Group G] [Field F] where
  space : Type u
  [group : AddCommGroup space]
  [module : Module F space]
  action : G →* Module.End F space
  irreducible : simple action

attribute [instance] Factor.group Factor.module

inductive Chain (G F : Type u) [Group G] [Field F] :
    {W : Type u} → [AddCommGroup W] → [Module F W] →
      (G →* Module.End F W) → List (Factor G F) → Prop where
  | zero {W : Type u} [AddCommGroup W] [Module F W] (s : G →* Module.End F W)
      (h : Subsingleton W) : Chain G F s []
  | step {W : Type u} [AddCommGroup W] [Module F W] (s : G →* Module.End F W)
      (A : Factor G F) (p : W →ₗ[F] A.space) (hp : Function.Surjective p)
      (he : ∀ g x, p (s g x) = A.action g (p x)) (hk : Preserved s (LinearMap.ker p))
      {L : List (Factor G F)} (tail : Chain G F hk.subaction L) : Chain G F s (A :: L)


theorem full_range (hr : simple r) (f : W →ₗ[F] V)
    (he : ∀ g x, f (s g x) = r g (f x)) (h : ∃ x, f x ≠ 0) :
    Function.Surjective f := by
  have hp : Preserved r (LinearMap.range f) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨s g x, he g x⟩
  rcases hr.2 _ hp with h0|h1
  · obtain ⟨x,hx⟩ := h
    have hx' := LinearMap.mem_range_self f x
    rw [h0, Submodule.mem_bot] at hx'
    exact (hx hx').elim
  exact LinearMap.range_eq_top.mp h1

theorem quotient_of_kernel (hr : simple r) (ht : simple t) (p : W →ₗ[F] X)
    (hp : ∀ g x, p (s g x) = t g (p x))
    (f : W →ₗ[F] V) (hf : Function.Surjective f) (he : ∀ g x, f (s g x) = r g (f x))
    (hk : LinearMap.ker p ≤ LinearMap.ker f) : quotientOf r t := by
  haveI := hr.1
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨w,rfl⟩ := hf v
  have hs : Function.Surjective p :=
    full_range ht p hp ⟨w,fun hw ↦ hv (hk (show w ∈ LinearMap.ker p from hw))⟩
  obtain ⟨l,hl⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have h (y : W) : (f.comp l) (p y) = f y := by
    have hk' : l (p y) - y ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hl, LinearMap.id_apply, sub_self]
    have hf' := LinearMap.mem_ker.mp (hk hk')
    rwa [map_sub, sub_eq_zero] at hf'
  refine ⟨f.comp l,?_,?_⟩
  · intro u
    obtain ⟨x,rfl⟩ := hf u
    exact ⟨p x,h x⟩
  intro g x
  obtain ⟨w,rfl⟩ := hs x
  rw [← hp, h, h, he]

end BUFM.Jacquet.Factors

end
end


-- Positive.LocatingAnIrreducibleSubquotientInACompositionSeries
section


/-! # Locating a simple subquotient in a finite composition series -/
noncomputable section
namespace BUFM.Jacquet.Factors
universe u
set_option maxHeartbeats 1200000
variable {G F V W X Y : Type u} [Group G] [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F X}
    {b : G →* Module.End F Y}
theorem in_head_or_kernel (hr : simple r) (ht : simple t)
    (p : W →ₗ[F] X) (hp : ∀ g x, p (s g x) = t g (p x))
    (hk : Preserved s (LinearMap.ker p)) (h : constituent r s) :
    quotientOf r t ∨ constituent r hk.subaction := by
  obtain ⟨D,hD,f,hf,he⟩ := h
  by_cases h₀ : LinearMap.ker (p.comp D.subtype) ≤ LinearMap.ker f
  · exact Or.inl (quotient_of_kernel hr ht (p.comp D.subtype)
      (s:=hD.subaction) (fun g x ↦ hp g x.val) f hf he h₀)
  right
  let U := D.comap (LinearMap.ker p).subtype
  have hU : Preserved hk.subaction U := fun g x hx ↦ hD g x.val hx
  let j : U →ₗ[F] D := ((LinearMap.ker p).subtype.comp U.subtype).codRestrict D
    (fun x ↦ x.property)
  have eq : ∀ g x, (f.comp j) (hU.subaction g x) = r g ((f.comp j) x) := by
    intro g x
    exact he g (j x)
  refine ⟨U,hU,f.comp j,full_range hr _ eq ?_, eq⟩
  obtain ⟨x,hx,hfx⟩ := Set.not_subset.mp h₀
  let z : U := ⟨⟨x.val, hx⟩,x.property⟩
  exact ⟨z,hfx⟩

theorem by_composition_series {L : List (Factor G F)} (h : Chain G F s L)
    (hr : simple r) (hv : constituent r s) : ∃ A ∈ L, quotientOf r A.action := by
  induction h with
  | zero s h =>
      obtain ⟨U,_,f,hf,_⟩ := hv
      haveI := hr.1
      haveI := h
      obtain ⟨x,hx⟩ := exists_ne (0 : V)
      obtain ⟨v,rfl⟩ := hf x
      exact (hx ((congrArg f (Subsingleton.elim v 0)).trans (map_zero f))).elim
  | step s A p _ he hk _ ih =>
      rcases in_head_or_kernel hr A.irreducible p he hk hv with ha|ha
      · exact ⟨A,List.mem_cons_self,ha⟩
      obtain ⟨B,hB,hb⟩ := ih ha
      exact ⟨B,List.mem_cons_of_mem _ hB,hb⟩

end BUFM.Jacquet.Factors

end
end


-- Positive.TransportOfSimpleSubquotientsBetweenTwoCompositionSeries
section


/-! # Lifting a simple constituent along the inclusions of a composition series -/
noncomputable section
namespace BUFM.Jacquet.Factors
universe u
set_option maxHeartbeats 1200000
variable {G F V W X Y : Type u} [Group G] [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F X}
    {b : G →* Module.End F Y}
theorem through_subspace (i : X →ₗ[F] W) (hi : Function.Injective i)
    (he : ∀ g x, i (t g x) = s g (i x)) (h : quotientOf r t) :
    constituent r s := by
  obtain ⟨p,hp,hp'⟩ := h
  have hU : Preserved s (LinearMap.range i) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨t g x,he g x⟩
  let e := LinearEquiv.ofInjective i hi
  refine ⟨_,hU,p.comp e.symm.toLinearMap,hp.comp e.symm.surjective,?_⟩
  intro g v
  obtain ⟨x,rfl⟩ := e.surjective v
  have eq : hU.subaction g (e x) = e (t g x) := Subtype.ext (he g x).symm
  rw [eq,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,e.symm_apply_apply,e.symm_apply_apply,hp']

theorem into_ambient {U : Submodule F W} (hU : Preserved s U)
    (h : constituent r hU.subaction) : constituent r s := by
  obtain ⟨D,hD,q⟩ := h
  exact through_subspace (U.subtype.comp D.subtype)
    (U.subtype_injective.comp D.subtype_injective) (t:=hD.subaction) (fun _ _ ↦ rfl) q


theorem of_composition_series {L : List (Factor G F)} (h : Chain G F s L)
    (hv : ∃ A ∈ L, quotientOf r A.action) : constituent r s := by
  induction h with
  | zero s h =>
      obtain ⟨A,hA,_⟩ := hv
      exact (List.not_mem_nil hA).elim
  | step s A p hp he hk _ ih =>
      obtain ⟨B,hB,hb⟩ := hv
      rcases List.mem_cons.mp hB with rfl|hB
      · obtain ⟨q,hq,he'⟩ := hb
        apply through_subspace (t:=s) (LinearMap.id (R:=F) (M:=_)) Function.injective_id
          (fun _ _ ↦ rfl)
        refine ⟨q.comp p,hq.comp hp,?_⟩
        intro g x
        rw [LinearMap.comp_apply,he,he',LinearMap.comp_apply]
      exact into_ambient hk (ih ⟨B,hB,hb⟩)

def same_factors (s : G →* Module.End F W) (t : G →* Module.End F X) : Prop :=
  ∃ L M, Chain G F s L ∧ Chain G F t M ∧ L.Perm M

theorem same_factors.transport (he : same_factors s t)
    (hr : simple r) (h : constituent r s) : constituent r t := by
  obtain ⟨L,M,hL,hM,hp⟩ := he
  obtain ⟨A,hA,hq⟩ := by_composition_series hL hr h
  exact of_composition_series hM ⟨A,hp.mem_iff.mp hA,hq⟩

end BUFM.Jacquet.Factors

end
end


-- Extended755.E040
section


/-! # Realizing an isomorphism with a layer of an invariant series -/
noncomputable section
namespace BUFM.Jacquet
open Module
universe u
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 430000
variable {F G V W : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    {π : G →* Module.End F V} {σ : G →* Module.End F W} {n : ℕ}

structure StableSeries (π : G →* Module.End F V) (n : ℕ) where
  step : Fin (n+1) → Submodule F V
  stable : ∀ i, Preserved π (step i)
  increasing : Monotone step
  initial : step 0 = ⊥
  final : step (Fin.last _) = ⊤

namespace StableSeries

variable (C : StableSeries π n)
def lower (i : Fin n) : Submodule F (C.step i.succ) :=
  (C.step i.castSucc).comap (C.step i.succ).subtype

def layer (i : Fin n) (σ : G →* Module.End F W) : Prop :=
  ∃ e : ((C.step i.succ) ⧸ (C.lower i)) ≃ₗ[F] W,
    ∀ g x, e ((C.lower i).mkQ ((C.stable i.succ).subaction g x)) =
      σ g (e ((C.lower i).mkQ x))

theorem in_representation {i : Fin n} (h : C.layer i σ) :
    ∃ (X : Submodule F V) (hx : Preserved π X)
      (f : X →ₗ[F] W), Function.Surjective f ∧ ∀ g x, f (hx.subaction g x) = σ g (f x) := by
  obtain ⟨e,he⟩ := h
  exact ⟨C.step i.succ,C.stable _,e.toLinearMap.comp (C.lower i).mkQ,
    e.surjective.comp (C.lower i).mkQ_surjective,he⟩

end StableSeries
end BUFM.Jacquet
end
end


-- Extended755.E317
section


/-! # The length of a strict stable series of a simple representation -/
noncomputable section
namespace BUFM.Jacquet
open Module
universe u
set_option maxHeartbeats 2500000
variable {G F V W : Type u} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {π : G →* Module.End F V} {ρ : G →* Module.End F W} {n : ℕ}

theorem StableSeries.strict_step (Z : StableSeries π n) {i : Fin n}
    [Nontrivial W] (h : Z.layer i ρ) :
    Z.step i.castSucc ≠ Z.step i.succ := by
  obtain ⟨e,_⟩ := h
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨y,rfl⟩ := e.surjective w
  obtain ⟨x,rfl⟩ := (Z.lower i).mkQ_surjective y
  intro hz
  have hx : (Z.lower i).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
    (show x.val ∈ Z.step i.castSucc from hz.symm ▸ x.prop)
  exact hw (by rw [hx,map_zero])

theorem StableSeries.length_of_simple (Z : StableSeries π n) [Nontrivial W]
    (e : V ≃ₗ[F] W) (he : ∀ g x, e (π g x) = ρ g (e x))
    (hs : ∀ U, Preserved ρ U → U = ⊥ ∨ U = ⊤)
    (h : ∀ i : Fin n, Z.step i.castSucc ≠ Z.step i.succ) :
    n = 1 := by
  haveI : Nontrivial V := e.symm.injective.nontrivial
  have h₀ : 0 < n := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact bot_ne_top (Z.initial.symm.trans Z.final)
  by_contra hn
  let i : Fin n := ⟨0,h₀⟩
  let j : Fin n := ⟨1,by omega⟩
  let X := Z.step i.succ
  have hp : Preserved ρ (X.map e.toLinearMap) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨π g x, Z.stable i.succ g x hx,he g x⟩
  have hi : Function.Injective (Submodule.map e.toLinearMap) :=
    Submodule.map_injective_of_injective (f:=e.toLinearMap) e.injective
  have hu : X = ⊤ := by
    rcases hs _ hp with hb|ht
    · exact (h i (Z.initial.trans (hi (hb.trans (Submodule.map_bot _).symm)).symm)).elim
    · apply hi
      rwa [Submodule.map_top,LinearMap.range_eq_top.mpr
        (show Function.Surjective e.toLinearMap from e.surjective)]
  have hv : Z.step j.castSucc = ⊤ := hu
  exact h j (le_antisymm (Z.increasing (Fin.castSucc_le_succ j)) (hv.symm ▸ le_top))
end BUFM.Jacquet

end
end
