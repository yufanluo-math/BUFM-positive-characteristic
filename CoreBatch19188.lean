import KMHeads


-- KMUnipotent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

namespace Cell
variable (F : Cell K n)

def Q (m : ℕ) : Measure (Ambient K n) :=
  if hm : m < n then Q (m+1) ⋆ₘ F.unipotent (ULift.up ⟨m,hm⟩) else Measure.dirac 1
termination_by n-m

lemma Q_end (m : ℕ) (h : n ≤ m) : F.Q m = Measure.dirac 1 := by
  rw [Q,dif_neg (not_lt.mpr h)]

lemma Q_step (j : Ix.{u} n) : F.Q (idx j) = F.Q (idx j+1) ⋆ₘ F.unipotent j := by
  rw [Q,dif_pos j.down.isLt]

lemma commute {p : Measure (Ambient K n)} [SFinite p] (j : Ix.{u} n)
    (h : ∀ x : Row K n, Normal p (C j x)) :
    p ⋆ₘ F.unipotent j = F.unipotent j ⋆ₘ p := by
  have he := Normal.atoms (p:=p) (a:=C j ∘ (heads j (K:=K))) fun a ↦ h _
  have hc : Measurable (C j (R:=Adeles K)) := (col_cont _ _).measurable
  have ht := Normal.swap (p:=p) (ν:=F.ν) hc h
  change p ⋆ₘ (atoms _ ⋆ₘ F.ν.map (C j)) = (atoms _ ⋆ₘ F.ν.map (C j)) ⋆ₘ p
  rw [←mix_assoc,he,mix_assoc,ht,mix_assoc]

theorem Q_laws (m : ℕ) : Law (F.Q m) ∧
    ∀ g : Ambient K n, Active m g → Special g → Normal (F.Q m) g := by
  by_cases hm : m < n
  · let j : Ix.{u} n := ULift.up ⟨m,hm⟩
    have ht : F.Q m = F.Q (m+1) ⋆ₘ F.unipotent j := F.Q_step j
    obtain ⟨hl,hn⟩ := Q_laws (m+1)
    haveI := hl.finite
    rw [ht]
    refine ⟨hl.mix (F.law j) (F.commute j (fun x ↦ hn _ (active_col j (idx j) x) (special_column j x))),
      fun g hg hs ↦ (hn g (hg.weaken (Nat.le_succ _)) hs).mix (F.normal j hg hs)⟩
  rw [F.Q_end m (le_of_not_gt hm)]
  exact ⟨Law.dirac,fun g _ _ ↦ Normal.dirac g⟩
termination_by n-m

instance Q_finite (m : ℕ) : SFinite (F.Q m) := (F.Q_laws m).1.finite

theorem stable_Q {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {f : Ambient K n → E} (hf : Measurable f) (m : ℕ)
    (H : ∀ j : Ix.{u} n, m ≤ idx j → ∀ x g, f (C j x*g) = f g) :
    Rankin.Stages.Stable (F.Q m) f := by
  by_cases hm : m < n
  · let j : Ix.{u} n := ULift.up ⟨m,hm⟩
    rw [show F.Q m = F.Q (m+1) ⋆ₘ F.unipotent j from F.Q_step j]
    exact Stable.mix hf (stable_Q hf (m+1) (fun i hi ↦ H i (le_trans (Nat.le_succ m) hi)))
      (F.stable j hf (H j (le_refl m)))
  rw [F.Q_end m (le_of_not_gt hm)]
  intro g; simp
termination_by n-m

end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMBlocks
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

abbrev AL (K : Type u) [CommRing K] (n : ℕ) := GL (Ix.{u} n) K

variable {R : Type u} [CommRing R] {g h : AL R n}
  {i k : Ix.{u} n}

lemma row_one (hg : ∀ a, g.val i a = (1 : Matrix (Ix.{u} n) (Ix.{u} n) R) i a) :
    (g*h).val i k = h.val i k := by
  rw [Units.val_mul,Matrix.mul_apply]
  simp only [hg,←Matrix.mul_apply,Matrix.one_mul]

lemma col_one (hh : ∀ a, h.val a k = (1 : Matrix (Ix.{u} n) (Ix.{u} n) R) a k) :
    (g*h).val i k = g.val i k := by
  rw [Units.val_mul,Matrix.mul_apply]
  simp only [hh,←Matrix.mul_apply,Matrix.mul_one]

def block (K : Type u) [CommRing K] (n l r : ℕ) : Subgroup (AL K n) where
  carrier := {g | ∀ a b, l ≤ idx a ∨ r ≤ idx b →
    g.val a b = (1 : Matrix (Ix.{u} n) (Ix.{u} n) K) a b}
  one_mem' := fun _ _ _ ↦ rfl
  mul_mem' := by
    intro g h hg hh a b hab
    rcases hab with ha | hb
    · exact (row_one (fun i ↦ hg a i (.inl ha))).trans (hh a b (.inl ha))
    exact (col_one (fun i ↦ hh i b (.inr hb))).trans (hg a b (.inr hb))
  inv_mem' := by
    intro g hg a b hab
    rcases hab with ha | hb
    · rw [←row_one (g:=g) (fun i ↦ hg a i (.inl ha)),mul_inv_cancel,Units.val_one]
    rw [←col_one (h:=g) (fun i ↦ hg i b (.inr hb)),inv_mul_cancel,Units.val_one]

abbrev Linear (R : Type u) [CommRing R] (n m : ℕ) := block R n m m
abbrev Mira (R : Type u) [CommRing R] (n m : ℕ) := block R n (m-1) m

theorem linear_iff {m : ℕ} : g ∈ Linear R n m ↔ Active m g := Iff.rfl

variable {r : AL K n} {m : ℕ}

lemma mira_iff : r ∈ Mira K n m ↔ Data.Mirabolic m r := by
  refine ⟨fun h ↦ ⟨fun a b e ↦ h a b (e.imp_left (by omega)),fun a b ha ↦ h a b (.inl (by omega))⟩,
    fun h a b e ↦ ?_⟩
  rcases e with ha | hb
  · exact h.line a b (by omega)
  exact h.corner a b (.inr hb)

lemma linear_in_mira (hr : r ∈ Linear K n m) : r ∈ Mira K n (m+1) :=
  mira_iff.mpr (Data.one_more hr)

lemma mira_in_linear : Mira K n m ≤ Linear K n m :=
  fun _ hr ↦ (mira_iff.mp hr).corner

theorem to_mira (j : Ix.{u} n) (x : Head K j) : C j x.val ∈ Mira K n (idx j+1) :=
  mira_iff.mpr (Data.mir_col _ _ _)

lemma active_all (r : AL K n) : r ∈ Linear K n n := by
  intro a b e
  have ha : idx a < n := a.down.isLt
  have hb : idx b < n := b.down.isLt
  omega

lemma mira_one (hr : r ∈ Mira K n 1) : r = 1 := by
  apply Units.ext
  exact Matrix.ext fun i k ↦ hr _ _ (.inl (Nat.zero_le _))

end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

variable (j : Ix.{u} n)
abbrev Li (j : Ix.{u} n) (K : Type u) [Field K] := Linear K n (idx j)
abbrev Mi (j : Ix.{u} n) (K : Type u) [Field K] := Mira K n (idx j+1)
lemma C_neg (x : Ix.{u} n → K) : C j (-x) = (C j x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [←C_add,add_neg_cancel,C_zero]

lemma trivial_column (x : Head K j) (h : C j x.val ∈ Li j K) : x = 0 := by
  apply Subtype.ext;funext i
  change x.val i = 0
  by_cases hi : idx i < idx j
  · have he := h i j (.inr (le_refl _))
    simp only [C,col_entry,hi,and_self,eq_self_iff_true,if_true,add_eq_left] at he
    exact he
  exact x.property i (le_of_not_gt hi)

lemma rectify {r : AL K n} (hr : r ∈ Mi j K) :
    ∃ x : Head K j, C j x.val * r ∈ Li j K := by
  let x := front j (fun i ↦ -(r.val i j))
  have hx : C j x.val * r ∈ Mi j K := (Mi j K).mul_mem (to_mira _ _) hr
  refine ⟨x,fun a b e ↦ ?_⟩
  change idx j ≤ idx a ∨ idx j ≤ idx b at e
  rcases e with ha | hb
  · exact hx a b (.inl ha)
  rcases lt_or_eq_of_le hb with hlt | he
  · exact hx a b (.inr hlt)
  have hbj : b = j := ULift.ext _ _ (Fin.ext he.symm)
  subst b
  by_cases ha : idx a < idx j
  · rw [C,col_left,if_pos (And.intro ha ha),hr j j (.inl (le_refl _)),
      Matrix.one_apply_eq,mul_one, Matrix.one_apply_ne (fun h ↦ (ne_of_lt ha) (congrArg idx h))]
    change _ + (if idx a < idx j then -(r.val a j) else 0) = 0
    rw [if_pos ha,add_neg_cancel]
  exact hx a j (.inl (le_of_not_gt ha))

def mir_prod (p : Li j K × Head K j) : Mi j K :=
  ⟨p.1.val*C j p.2.val,(Mi j K).mul_mem (linear_in_mira p.1.property) (to_mira _ _)⟩

lemma mir_bijective : Function.Bijective (mir_prod (K:=K) j) := by
  constructor
  · rintro ⟨g,x⟩ ⟨h,y⟩ e
    have he : g.val * C j x.val = h.val * C j y.val := congrArg Subtype.val e
    have ht : h.val⁻¹*g.val = C j (y-x).val := by
      apply mul_right_cancel (b:=C j x.val)
      rw [mul_assoc,he,inv_mul_cancel_left,←C_add]
      exact congrArg (C j) (sub_add_cancel _ _).symm
    have hv : C j (y-x).val ∈ Li j K :=
      ht ▸ (Li j K).mul_mem ((Li j K).inv_mem h.property) g.property
    have hh : y = x := sub_eq_zero.mp (trivial_column _ _ hv)
    subst y
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  intro r
  obtain ⟨x,hx⟩ := rectify j (K:=K) ((Mi j K).inv_mem r.property)
  refine ⟨(⟨_,(Li j K).inv_mem hx⟩,x),Subtype.ext ?_⟩
  change (C j x.val * r.val⁻¹)⁻¹ * C j x.val = r.val
  rw [_root_.mul_inv_rev,inv_inv,inv_mul_cancel_right]

def mir (K : Type u) [Field K] [NumberField K] (j : Ix.{u} n) :
    (Li j K × Head K j) ≃ Mi j K :=
  Equiv.ofBijective _ (mir_bijective j)

end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

abbrev Face (K : Type u) [Field K] (n m : ℕ) :=
  {b : Ix.{u} n → K // b ≠ 0 ∧ ∀ i, m ≤ idx i → b i = 0}

variable {m : ℕ} {p : Ix.{u} n}



def lift (hp : idx p + 1 = m) (b : Face K n m) : AL K n :=
  Classical.choose (prescribed_row (p:=p) (by omega : idx p < m) b.property.2 b.property.1)

lemma lift_spec (hp : idx p + 1 = m) (b : Face K n m) :
    lift hp b ∈ Linear K n m ∧ ∀ i, (lift hp b).val p i = b.val i :=
  Classical.choose_spec (prescribed_row (p:=p) (by omega : idx p < m) b.property.2 b.property.1)

def project (hp : idx p + 1 = m) (r : Linear K n m) : Face K n m := by
  refine ⟨r.val.val p,?_,fun i hi ↦ ?_⟩
  · intro h
    have he : (r.val*r.val⁻¹).val p p = 0 := by
      rw [Units.val_mul,Matrix.mul_apply];simp [h]
    rw [mul_inv_cancel,Units.val_one,Matrix.one_apply_eq] at he
    exact one_ne_zero he
  rw [r.property p i (.inr hi),Matrix.one_apply_ne]
  intro he;subst i;omega

lemma row_eq (hp : idx p + 1 = m) (r s : Linear K n m) (h : ∀ i, r.val.val p i = s.val.val p i) :
    r.val * s.val⁻¹ ∈ Mira K n m := by
  have hl := (Linear K n m).mul_mem r.property ((Linear K n m).inv_mem s.property)
  intro a b e
  rcases e with ha | hb
  · by_cases he : a = p
    · subst a
      have ht : (r.val * s.val⁻¹).val p b = (s.val * s.val⁻¹).val p b := by
        rw [Units.val_mul,Units.val_mul,Matrix.mul_apply,Matrix.mul_apply]
        simp only [h]
      rw [ht,mul_inv_cancel,Units.val_one]
    have hn : idx a ≠ idx p := fun e ↦ he (ULift.ext _ _ (Fin.ext e))
    exact hl _ _ (.inl (by omega))
  exact hl _ _ (.inr hb)

def row_prod (hp : idx p + 1 = m) (x : Mira K n m × Face K n m) : Linear K n m :=
  ⟨x.1.val * lift hp x.2,(Linear K n m).mul_mem (mira_in_linear x.1.property)
    (lift_spec hp x.2).1⟩

theorem project_prod (hp : idx p + 1 = m) (x : Mira K n m × Face K n m) :
    project hp (row_prod hp x) = x.2 := by
  apply Subtype.ext;funext i
  change (x.1.val * lift hp x.2).val p i = x.2.val i
  rw [row_one (g:=x.1.val) (fun a ↦ (mira_iff.mp x.1.property).line p a hp.ge)]
  exact (lift_spec hp x.2).2 _

lemma row_bijective (hp : idx p + 1 = m) : Function.Bijective (row_prod (K:=K) hp) := by
  constructor
  · rintro ⟨r,x⟩ ⟨s,y⟩ e
    have ht : x = y := (project_prod hp (r,x)).symm.trans
      ((congrArg (project hp) e).trans (project_prod hp (s,y)))
    subst y
    have he : r.val * lift hp x = s.val * lift hp x := congrArg Subtype.val e
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  intro r
  let b := project hp r
  have h : r.val * (lift hp b)⁻¹ ∈ Mira K n m :=
    row_eq (hp:=hp) r ⟨_,(lift_spec hp b).1⟩ (fun i ↦ ((lift_spec hp b).2 i).symm)
  exact ⟨(⟨_,h⟩,b),Subtype.ext (inv_mul_cancel_right _ _)⟩

def rows (K : Type u) [Field K] [NumberField K] (hp : idx p+1=m) :
    (Mira K n m × Face K n m) ≃ Linear K n m :=
  Equiv.ofBijective _ (row_bijective hp)

end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

scoped instance arith_linear (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Countable (AL K n) :=
  Function.Injective.countable (f:=fun g : AL K n ↦ fun i k ↦ g.val i k)
    (fun _ _ h ↦ Units.ext (Matrix.ext fun i k ↦ congrFun (congrFun h i) k))

def A (H : Subgroup (AL K n)) : Measure (Ambient K n) :=
  atoms (fun h : H ↦ diagonalEmbedding K n h.val)

instance A_finite (H : Subgroup (AL K n)) : SFinite (A H) := by unfold A;infer_instance

lemma A_law (H : Subgroup (AL K n)) : Law (A H) :=
  atoms_law ((diagonalEmbedding K n).comp H.subtype)

lemma A_stable {H : Subgroup (AL K n)} {E : Type*} {f : Ambient K n → E}
    (h : ∀ r ∈ H, ∀ g, f (diagonalEmbedding K n r*g) = f g) : Rankin.Stages.Stable (A H) f :=
  Stable.atoms fun r g ↦ h _ r.property g

lemma A_column (j : Ix.{u} n) :
    A (Mira K n (idx j+1)) =
    A (Linear K n (idx j)) ⋆ₘ atoms (fun x : Head K j ↦ diagonalEmbedding K n (C j x.val)) := by
  rw [A,A,atoms_mix]
  symm
  exact atoms_equiv _ _ (mir K j) fun p ↦ (map_mul (diagonalEmbedding K n) p.1.val
    (C j p.2.val)).symm

def repr {m : ℕ} {p : Ix.{u} n} (hp : idx p+1=m) (b : Face K n m) :=
  diagonalEmbedding K n (lift hp b)

lemma A_rows {m : ℕ} {p : Ix.{u} n} (hp : idx p+1=m) :
    A (Linear K n m) = A (Mira K n m) ⋆ₘ atoms (repr hp) := by
  rw [A,A,atoms_mix]
  symm
  exact atoms_equiv _ _ (rows K hp) fun p ↦ (map_mul (diagonalEmbedding K n) p.1.val
    (lift hp p.2)).symm

lemma A_last : A (Linear K n n) = atoms (diagonalEmbedding K n) := by
  let e : Linear K n n ≃ AL K n := ⟨Subtype.val,fun r ↦ ⟨r,active_all r⟩,
    fun _ ↦ rfl,fun _ ↦ rfl⟩
  exact atoms_equiv _ _ e fun _ ↦ rfl

lemma A_one : A (Mira K n 1) = Measure.dirac 1 := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [A,atoms_int _ hf,lintegral_dirac' _ hf]
  have ht : ∀ g : Mira K n 1, g = 1 := fun g ↦ Subtype.ext (mira_one g.property)
  rw [tsum_eq_single 1 (fun g hg ↦ (hg (ht g)).elim)]
  change f (diagonalEmbedding K n 1) = _
  rw [map_one]

end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMSteps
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

section
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {q r s : Measure G} [SFinite q] [SFinite r] [SFinite s]

lemma associate (p : Measure G) [SFinite p] (h : (r ⋆ₘ s) ⋆ₘ q = q ⋆ₘ (r ⋆ₘ s)) :
    (p ⋆ₘ (q ⋆ₘ r)) ⋆ₘ s = (p ⋆ₘ (r ⋆ₘ s)) ⋆ₘ q := by
  rw [mix_assoc,mix_assoc,mix_assoc,h]

lemma mix_left_unit (p : Measure G) [SFinite p] : Measure.dirac 1 ⋆ₘ p = p := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [mix_int hf,lintegral_dirac' _ (Measurable.lintegral_prod_right (by fun_prop))]
  simp only [one_mul]

lemma mix_right_unit (p : Measure G) [SFinite p] : p ⋆ₘ Measure.dirac 1 = p := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [mix_int hf]
  exact lintegral_congr fun x ↦ by rw [lintegral_dirac' _ (by fun_prop),mul_one]

end

namespace Cell
variable (F : Cell K n)

def G (m : ℕ) := F.Q m ⋆ₘ A (Linear K n m)
def J (m : ℕ) := F.Q m ⋆ₘ A (Mira K n m)

instance G_finite (m : ℕ) : SFinite (F.G m) := by unfold G;infer_instance
instance J_finite (m : ℕ) : SFinite (F.J m) := by unfold J;infer_instance

lemma law_subgroup {H : Subgroup (AL K n)} {m : ℕ} (h : H ≤ Linear K n m) :
    Law (F.Q m ⋆ₘ A H) := by
  apply (F.Q_laws m).1.mix (A_law H)
  apply Normal.atoms
  intro r
  exact (F.Q_laws m).2 _ ((linear_iff.mp (h r.property)).map (entire K)) (special_rational _)

theorem law_G (m : ℕ) : Law (F.G m) := F.law_subgroup (H:=Linear K n m) le_rfl

theorem law_J (m : ℕ) : Law (F.J m) := F.law_subgroup mira_in_linear

theorem G_rows {m : ℕ} {p : Ix.{u} n} (hp : idx p+1=m) :
    F.J m ⋆ₘ atoms (repr hp) = F.G m := by
  rw [G,J,A_rows hp,mix_assoc]

theorem G_column (j : Ix.{u} n) :
    F.J (idx j+1) ⋆ₘ F.ν.map (C j) = F.G (idx j) := by
  have hc : F.unipotent j ⋆ₘ A (Linear K n (idx j)) =
      A (Linear K n (idx j)) ⋆ₘ F.unipotent j := by
    apply Normal.atoms
    intro r
    exact F.normal j ((linear_iff.mp r.property).map (entire K)) (special_rational _)
  rw [G,J,F.Q_step j,A_column]
  rw [F.factor] at hc ⊢
  exact associate _ hc

theorem step (j : Ix.{u} n) (hj : 0 < idx j) :
    Transition (F.J (idx j+1)) (F.G (idx j)) (F.J (idx j)) F.ν (C j)
      (repr (prev_step hj).symm) :=
  ⟨F.G_column j,F.G_rows _,(F.law_G _).symmetric,(col_cont _ _).measurable⟩

theorem G_initial : F.G n = atoms (diagonalEmbedding K n) := by
  rw [G,F.Q_end n le_rfl,A_last,mix_left_unit]

theorem J_final : F.J 1 = F.Q 1 := by rw [J,A_one,mix_right_unit]

theorem stable_J {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {f : Ambient K n → E} (hf : Measurable f) (m : ℕ)
    (H : ∀ j : Ix.{u} n, m ≤ idx j → ∀ x g, f (C j x*g) = f g)
    (h : ∀ r : AL K n, Data.Mirabolic m r → ∀ g, f (diagonalEmbedding K n r*g) = f g) :
    Rankin.Stages.Stable (F.J m) f :=
  Stable.mix hf (F.stable_Q hf m H) (A_stable fun r hr ↦ h r (mira_iff.mp hr))

end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMCover
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

variable {H : Type v} [Group H] [Countable H]

lemma cover_atoms (a : H →* G) (D : Window (atoms a)) : Nonempty (Cover (atoms a)) := by
  obtain ⟨δ,hδ,h⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero
    (fun _ : H ↦ 1) (fun _ ↦ ENNReal.one_ne_top)
  let w := fun g : G ↦ ∑' i : H, D.w (a i*g) * (δ i : ℝ≥0∞)
  have hm : Measurable w := Measurable.ennreal_tsum fun i ↦
    (D.meas.comp (measurable_const.mul measurable_id)).mul measurable_const
  have ht (g : G) : ∑' i, D.w (a i*g) = 1 := (act_atoms D.meas g).symm.trans (D.normalized g)
  refine ⟨⟨w,hm,fun g hz ↦ ?_,fun g ↦ ?_⟩⟩
  · apply (one_ne_zero : (1:ℝ≥0∞) ≠ 0)
    refine (ht g).symm.trans ?_
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    exact (mul_eq_zero.mp (ENNReal.tsum_eq_zero.mp hz i)).resolve_right
      (ENNReal.coe_ne_zero.mpr (hδ i).ne')
  rw [act_atoms hm]
  unfold w
  rw [ENNReal.tsum_comm]
  apply le_trans _ h.le
  apply le_of_eq;apply tsum_congr;intro i
  rw [ENNReal.tsum_mul_right]
  congr 1
  simp only [←mul_assoc,←map_mul]
  exact ((Equiv.mulLeft i).tsum_eq fun k ↦ D.w (a k*g)).trans (ht _)

end BUFM.PositiveBG.Rankin.Stages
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

namespace Cell
variable (F : Cell K n)

lemma tiles_initial (D : Chart K n) (g : Ambient K n) :
    ∃! r : AL K n, diagonalEmbedding K n r * g ∈ D.set := by
  obtain ⟨a,ha,hu⟩ := D.uniq g
  obtain ⟨r,hr⟩ := a.property
  refine ⟨r,by dsimp only;rw [hr];exact ha,fun s hs ↦ ?_⟩
  have he : diagonalEmbedding K n s = diagonalEmbedding K n r :=
    (congrArg Subtype.val (hu ⟨_,s,rfl⟩ hs)).trans hr.symm
  apply Units.ext;apply Matrix.ext
  intro i k
  exact (entire K).injective (congrArg (fun t : Ambient K n ↦ t.val i k) he)

def initial (D : Chart K n) : Rankin.Stages.Window (F.G n) where
  w := D.set.indicator 1
  meas := measurable_one.indicator D.measurable
  normalized g := by
    rw [F.G_initial,act_atoms (measurable_one.indicator D.measurable)]
    obtain ⟨r,hr,hu⟩ := tiles_initial D g
    rw [tsum_eq_single r fun s hs ↦ Set.indicator_of_not_mem (fun h ↦ hs (hu s h)) _,
      Set.indicator_of_mem hr]
    rfl

theorem base_initial (D : Chart K n) : (F.initial D).base (Periodic.haar K n) = D.μ :=
  withDensity_indicator_one D.measurable

def last {m : ℕ} (hm : 0 < m) (hn : m ≤ n) : Ix.{u} n := ULift.up ⟨m-1,by omega⟩

lemma last_spec {m : ℕ} (hm : 0 < m) (hn : m ≤ n) : idx (last.{u} hm hn)+1=m :=
  Nat.sub_add_cancel hm

lemma nonempty_face {m : ℕ} {p : Ix.{u} n} (hp : idx p+1=m) :
    Nonempty (Face K n m) := ⟨project hp 1⟩

theorem cover_G (m : ℕ) (hn : m ≤ n) : Nonempty (Cover (F.G m)) := by
  rcases hn.eq_or_lt with rfl|hlt
  · have hi := F.initial (chart K m)
    rw [F.G_initial] at hi ⊢
    exact cover_atoms _ hi
  let j : Ix.{u} n := ULift.up ⟨m,hlt⟩
  obtain ⟨D⟩ := cover_G (m+1) hlt
  haveI := nonempty_face (K:=K) (p:=j) (m:=m+1) rfl
  have S : Cover (F.J (m+1)) := D.rows (F.G_rows (p:=j) rfl)
  exact ⟨S.prob (a:=C j) (col_cont _ _).measurable (F.G_column j)⟩
termination_by n-m

def cutG (m : ℕ) (hn : m ≤ n) : Rankin.Stages.Window (F.G m) :=
  (Classical.choice (F.cover_G m hn)).cut (F.law_G m)

def cutJ (m : ℕ) (hm : 0 < m) (hn : m ≤ n) : Rankin.Stages.Window (F.J m) :=
  haveI := nonempty_face (K:=K) (last_spec hm hn)
  ((Classical.choice (F.cover_G m hn)).rows (F.G_rows (last_spec hm hn))).cut (F.law_J m)
end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMLadder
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

structure Stage (m : ℕ) (f : Ambient K n → ℂ) : Prop where
  cont : Continuous f
  stable : (datum K).Stable m f
  cusp : (datum K).Cusp m f
  coarse : (datum K).Coarse m f

abbrev down (j : Ix.{u} n) (f : Ambient K n → ℂ) := (datum K).projectColumn j f

def pair (f h : Ambient K n → ℂ) (g : Ambient K n) := f g * conj (h g)

namespace Stage
variable {m : ℕ} {f h : Ambient K n → ℂ} {j : Ix.{u} n}

theorem lower (hf : Stage (idx j+1) f) (hj : 0 < idx j) : Stage (idx j) (down j f) :=
  ⟨(hf.stable.col hf.cont _).continuous,hf.stable.lower hf.cont hj,
    hf.cusp.lower hf.stable hf.cont,hf.coarse.lower (hf.stable.col hf.cont _)⟩

theorem phase (hf : Stage m f) {u : Ambient K n} (hu : FormTests.UnitUpper u)
    (ha : Agree m u 1) (g : Ambient K n) :
    f (u*g) = (datum K).phase u * f g := by
  have he := hf.coarse g hu FormTests.UnitUpper.one ha
  rw [Data.weight,Data.weight,Data.phase_one,one_mul,inv_one,one_mul] at he
  have hn : (datum K).phase u ≠ 0 := (datum K).nz _
  rw [←he,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem phase_col (hf : Stage m f) (hj : m ≤ idx j) (x : Row K n) (g : Ambient K n) :
    f (C j x*g) = (datum K).phase (C j x) * f g := by
  apply hf.phase (upper_col j (idx j) x)
  intro a b hb
  rw [col_entry,if_neg,add_zero]
  · rfl
  rintro ⟨_,_,rfl⟩;omega

lemma pair_cont (hf : Stage m f) (hh : Stage m h) : Continuous (pair f h) :=
  hf.cont.mul (Complex.continuous_conj.comp hh.cont)

theorem pair_stable (hf : Stage m f) (hh : Stage m h) (F : Cell K n) :
    Rankin.Stages.Stable (F.J m) (pair f h) := by
  refine F.stable_J (hf.pair_cont hh).measurable m (fun j hj x g ↦ ?_) (fun r hr g ↦ ?_)
  · have hu : ‖(datum K).phase (C j x)‖ = 1 := (datum K).unit _
    let a := (datum K).phase (C j x)
    have ha : a*conj a = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖a‖ = 1 from hu];simp
    rw [pair,pair,hf.phase_col hj,hh.phase_col hj,map_mul,mul_mul_mul_comm,ha,one_mul]
  change f ((datum K).rational r*g) * conj (h ((datum K).rational r*g)) = _
  rw [hf.stable _ hr,hh.stable _ hr]
  rfl

def harmonic (j : Ix.{u} n) (f : Ambient K n → ℂ) (g : Ambient K n) :=
  (datum K).harmonic (Data.along j f g)

lemma harmonic_eq (f : Ambient K n → ℂ) (g : Ambient K n) (b : Ix.{u} n → K) :
    harmonic j f g b = (datum K).coefficient j f g (-b) := by
  simp only [harmonic,Data.harmonic,Data.coefficient,Data.wave_conj]

lemma harmonic_support (hf : Stage (idx j+1) f) (hj : 0 < idx j)
    (g : Ambient K n) (b : Ix.{u} n → K) (hb : harmonic j f g b ≠ 0) :
    b ≠ 0 ∧ ∀ i, idx j ≤ idx i → b i=0 := by
  rw [harmonic_eq] at hb
  refine ⟨fun h ↦ ?_,fun i hi ↦ ?_⟩
  · subst b;rw [neg_zero] at hb
    exact hb (hf.cusp.no_constant hf.stable hf.cont hj g)
  have he := hf.stable.frequency hf.cont (nontrivial K) hb i hi
  exact neg_eq_zero.mp he

lemma harmonic_row (hf : Stage (idx j+1) f) (hj : 0 < idx j) (g : Ambient K n)
    (b : Face K n (idx j)) :
    harmonic j f g b.val = down j f (repr (prev_step hj).symm b*g) := by
  let r := lift (prev_step hj).symm b
  obtain ⟨hr,he⟩ : Active (idx j) r ∧ ∀ i, r.val (previous j) i = b.val i :=
    lift_spec (prev_step hj).symm b
  change _ = (datum K).projectColumn j f ((datum K).rational r * g)
  rw [hf.stable.translate hf.cont hr, harmonic_eq]
  apply Data.avg_congr
  intro x
  rw [Data.segment_last _ hj,←Data.neg]
  change _ * (datum K).wave (-b.val) x =
    _ * (datum K).χ (-∑ a, (datum K).ι (r.val (previous j) a) * x a)
  simp only [he,Data.wave,Pi.neg_apply,map_neg,neg_mul,Finset.sum_neg_distrib]
  rfl

end Stage
end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

namespace Stage
variable {m : ℕ} {f h : Ambient K n → ℂ} {j : Ix.{u} n}

theorem along_pair (hf : Stage (idx j+1) f) (hh : Stage (idx j+1) h) (F : Cell K n)
    (g : Ambient K n) :
    (∫ x, pair f h (C j x*g) ∂F.ν) =
      (datum K).avg (fun x ↦ Data.along j f g x * conj (Data.along j h g x)) := by
  exact F.avg (f:=fun x ↦ Data.along j f g x * conj (Data.along j h g x))
    (fun t x ↦ by dsimp only;rw [hf.stable.along_period hf.cont,hh.stable.along_period hh.cont])
    ((Data.along_cont _ hf.cont _).mul (Complex.continuous_conj.comp (Data.along_cont _ hh.cont _)))

theorem parseval (hf : Stage (idx j+1) f) (hh : Stage (idx j+1) h) (F : Cell K n)
    (hj : 0 < idx j) (g : Ambient K n) :
    HasSum (fun b : Face K n (idx j) ↦ pair (down j f) (down j h) (repr (prev_step hj).symm b*g))
      (∫ x, pair f h (C j x*g) ∂F.ν) := by
  rw [hf.along_pair hh]
  let c := fun b ↦ harmonic j f g b * conj (harmonic j h g b)
  let s := {b : Ix.{u} n → K | b ≠ 0 ∧ ∀ i, idx j ≤ idx i → b i = 0}
  have hs : Function.support c ⊆ s := fun b hb ↦
    hf.harmonic_support hj g b (left_ne_zero_of_mul (Function.mem_support.mp hb))
  have he : (fun b : Face K n (idx j) ↦ pair (down j f) (down j h) (repr (prev_step hj).symm b*g))
      = c ∘ (Subtype.val : s → _) := by
    funext b
    rw [Function.comp_apply];unfold c
    rw [hf.harmonic_row hj,hh.harmonic_row hj];rfl
  rw [he,hasSum_subtype_iff_of_support_subset hs]
  exact (datum K).parseval (nontrivial K) (hf.stable.along_period hf.cont g)
    (hh.stable.along_period hh.cont g) (Data.along_cont _ hf.cont g) (Data.along_cont _ hh.cont g)

end Stage
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMWeights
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

lemma enorm_sum {B T : Type*} [MeasurableSpace T] {μ : Measure T}
    (a : T → ℂ) (b : B → ℂ)
    (h : HasSum (fun i ↦ b i * conj (b i)) (∫ x, a x*conj (a x) ∂μ))
    (hi : Integrable (fun x ↦ Complex.normSq (a x)) μ) :
    (∫⁻ x, ‖a x * conj (a x)‖ₑ ∂μ) = ∑' i, ‖b i * conj (b i)‖ₑ := by
  simp only [Complex.mul_conj,integral_complex_ofReal,Complex.hasSum_ofReal] at h
  have he (x : ℂ) : ‖x * conj x‖ₑ = ENNReal.ofReal (Complex.normSq x) := by
    rw [←ofReal_norm_eq_enorm,Complex.mul_conj,Complex.norm_real,Real.norm_of_nonneg
      (Complex.normSq_nonneg _)]
  simp only [he]
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦
    Complex.normSq_nonneg (a x)),←h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ Complex.normSq_nonneg (b i)) h.summable]

structure Fixed (w : Ambient K n → ℂ) : Prop where
  meas : Measurable w
  shift : ∀ j x g, w (C j x*g) = w g
  rational : ∀ r ∈ Mira K n n, ∀ g, w (diagonalEmbedding K n r*g) = w g

def weighted (w f h : Ambient K n → ℂ) (g : Ambient K n) := w g * pair f h g

def Square (w f : Ambient K n → ℂ) (μ : Measure (Ambient K n)) :=
  Integrable (weighted w f f) μ

variable {m : ℕ} {w f h : Ambient K n → ℂ} {j : Ix.{u} n}

lemma Fixed.stable (hw : Fixed w) (F : Cell K n) (hm : m ≤ n) :
    Rankin.Stages.Stable (F.J m) w := by
  refine F.stable_J hw.meas m (fun j _ ↦ hw.shift j) (fun r hr ↦ hw.rational r ?_)
  exact mira_iff.mpr ⟨hr.corner.weaken hm,fun a b ha ↦ hr.line a b (hm.trans ha)⟩

lemma Fixed.row (hw : Fixed w) {p : Ix.{u} n} (hp : idx p + 1 = m) (hm : m < n)
    (b : Face K n m) (g : Ambient K n) : w (repr hp b*g) = w g := by
  apply hw.rational
  apply mira_iff.mpr
  exact Data.one_more ((linear_iff.mp (lift_spec hp b).1).weaken (by omega : m ≤ n-1)) |>
    (fun hr ↦ by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hr;exact hr)

lemma Fixed.measurable (hw : Fixed w) (hf : Stage m f) (hh : Stage m h) :
    Measurable (weighted w f h) := hw.meas.mul (hf.pair_cont hh).measurable

lemma Fixed.stationary (hw : Fixed w) (hf : Stage m f) (hh : Stage m h)
    (F : Cell K n) (hm : m ≤ n) :
    Rankin.Stages.Stable (F.J m) (weighted w f h) :=
  (hw.stable F hm).zip (hf.pair_stable hh F) (· * ·)

lemma Square.cross {μ : Measure (Ambient K n)} (hw : Fixed w)
    (hf : Stage m f) (hh : Stage m h)
    (hi : Square w f μ) (hk : Square w h μ) : Integrable (weighted w f h) μ := by
  refine (hi.norm.add hk.norm).mono' (hw.measurable hf hh).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ ?_)
  simp only [weighted,pair,norm_mul,RCLike.norm_conj,Pi.add_apply]
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [sq_nonneg (‖f g‖-‖h g‖),sq_nonneg ‖f g‖,sq_nonneg ‖h g‖]

lemma Cell.finite_integral (F : Cell K n) {a : Row K n → ℝ} (ha : Continuous a) :
    Integrable a F.ν :=
  (ContinuousOn.integrableOn_compact (μ:=F.μ) F.compact ha.continuousOn).mono_set subset_closure

end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

variable {m : ℕ} {w f h : Ambient K n → ℂ} {j : Ix.{u} n}

lemma Fixed.annulus (hw : Fixed w) (hf : Stage (idx j+1) f) (hh : Stage (idx j+1) h)
    (F : Cell K n) (hj : 0 < idx j) (g : Ambient K n) :
    (∫ x, weighted w f h (C j x*g) ∂F.ν) =
    ∑' b : Face K n (idx j), weighted w (down j f) (down j h) (repr (prev_step hj).symm b*g) := by
  have ht : idx j < n := j.down.isLt
  simp only [weighted,hw.shift,hw.row _ ht,integral_const_mul,tsum_mul_left,(hf.parseval hh F hj g).tsum_eq]

lemma Fixed.energy (hw : Fixed w) (hf : Stage (idx j+1) f)
    (F : Cell K n) (hj : 0 < idx j) (g : Ambient K n) :
    (∫⁻ x, ‖weighted w f f (C j x*g)‖ₑ ∂F.ν) =
    ∑' b : Face K n (idx j), ‖weighted w (down j f) (down j f) (repr (prev_step hj).symm b*g)‖ₑ := by
  have ht : idx j < n := j.down.isLt
  simp only [weighted,hw.shift,hw.row _ ht,enorm_mul,ENNReal.tsum_mul_left]
  rw [lintegral_const_mul' ‖w g‖ₑ _ enorm_ne_top]
  congr 1
  have hc : Continuous (fun x : Row K n ↦ f (C j x*g)) :=
    hf.cont.comp ((col_cont _ _).mul continuous_const)
  simp only [pair,enorm_mul] -- restore the product norm
  simpa only [enorm_mul] using enorm_sum (μ:=F.ν)
    (fun x ↦ f (C j x*g))
    (fun b : Face K n (idx j) ↦ down j f (repr (prev_step hj).symm b*g))
    (hf.parseval hf F hj g) (F.finite_integral (Complex.continuous_normSq.comp hc))

namespace Cell
variable (F : Cell K n)
  {D : Rankin.Stages.Window (F.J (idx j+1))} {U : Rankin.Stages.Window (F.J (idx j))}

theorem descent_square (hj : 0 < idx j) (hw : Fixed w) (hf : Stage (idx j+1) f)
    (hi : Square w f (D.base (Periodic.haar K n))) :
    Square w (down j f) (U.base (Periodic.haar K n)) := by
  have ht : idx j < n := j.down.isLt
  have hd := hf.lower hj
  have hm := (hw.measurable hd hd)
  have he := (F.step j hj).transfer (μ:=Periodic.haar K n) D (F.cutG _ ht.le) U
    (f:=fun g ↦ ‖weighted w f f g‖ₑ) (h:=fun g ↦ ‖weighted w (down j f) (down j f) g‖ₑ)
    (hw.measurable hf hf).enorm ((hw.stationary hf hf F ht).comp _) hm.enorm
    ((hw.stationary hd hd F ht.le).comp _) (hw.energy hf F hj)
  exact ⟨hm.aestronglyMeasurable,he.symm.trans_lt hi.hasFiniteIntegral⟩

theorem descent_pair (hj : 0 < idx j) (hw : Fixed w) (hf : Stage (idx j+1) f)
    (hh : Stage (idx j+1) h) (hi : Square w f (D.base (Periodic.haar K n)))
    (hk : Square w h (D.base (Periodic.haar K n))) :
    (∫ g, weighted w f h g ∂D.base (Periodic.haar K n)) =
      ∫ g, weighted w (down j f) (down j h) g ∂U.base (Periodic.haar K n) := by
  have ht : idx j < n := j.down.isLt
  have hd := hf.lower hj
  have he := hh.lower hj
  exact (F.step j hj).complex D (F.cutG _ ht.le) U
    (hw.measurable hf hh) (hw.stationary hf hh F ht) (Square.cross hw hf hh hi hk)
    (hw.measurable hd he) (hw.stationary hd he F ht.le)
    (Square.cross hw hd he (F.descent_square hj hw hf hi) (F.descent_square hj hw hh hk))
    (hw.annulus hf hh F hj)

end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMTerminal
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

namespace Window
variable {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] [SFinite p]
    (D U : Window p) (h : p.inv=p) {f : G → ℂ} (hf : Measurable f) (hs : Stable p f)
include h hf hs

lemma same : (D.base μ).map f = (U.base μ).map f := by
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH hf,lintegral_map hH hf]
  exact D.transfer U h (hH.comp hf) (hs.comp H)

lemma integrable_iff : Integrable f (D.base μ) ↔ Integrable f (U.base μ) := by
  apply Iff.trans (integrable_map_measure (g:=id) measurable_id.aestronglyMeasurable hf.aemeasurable).symm
  rw [D.same U h hf hs]
  exact integrable_map_measure (g:=id) measurable_id.aestronglyMeasurable hf.aemeasurable

lemma equal : (∫ g, f g ∂D.base μ) = ∫ g, f g ∂U.base μ := by
  refine (integral_map (f:=id) hf.aemeasurable measurable_id.aestronglyMeasurable).symm.trans ?_
  rw [D.same U h hf hs]
  exact integral_map hf.aemeasurable measurable_id.aestronglyMeasurable

end Window
end BUFM.PositiveBG.Rankin.Stages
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

def terminal (m : ℕ) (f : Ambient K n → ℂ) : Ambient K n → ℂ :=
  if hm : 1 < m ∧ m ≤ n then terminal (m-1) (down (Cell.last (Nat.zero_lt_of_lt hm.1) hm.2) f)
  else f
termination_by m

variable {m : ℕ} {w f h : Ambient K n → ℂ} {j : Ix.{u} n}

lemma terminal_one (f : Ambient K n → ℂ) : terminal 1 f = f := by
  rw [terminal,dif_neg (by omega)]

lemma terminal_step (hj : 0 < idx j) (f : Ambient K n → ℂ) :
    terminal (idx j+1) f = terminal (idx j) (down j f) := by
  rw [terminal,dif_pos (show 1 < idx j + 1 ∧ idx j+1 ≤ n from ⟨by omega,j.down.isLt⟩)]
  rfl

lemma terminal_translate (m : ℕ) (f : Ambient K n → ℂ) (a : Ambient K n) :
    terminal m (fun g ↦ f (g*a)) = fun g ↦ terminal m f (g*a) := by
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    have hd (j : Ix.{u} n) : down j (fun g ↦ f (g*a)) = fun g ↦ down j f (g*a) := by
      funext g;simp only [down,Data.projectColumn,Data.Flow.apply,mul_assoc]
    conv_lhs => rw [terminal]
    conv_rhs => ext g; rw [terminal]
    by_cases hm : 1 < m ∧ m ≤ n
    · simp only [dif_pos hm,hd,ih (m-1) (by omega)]
    simp only [dif_neg hm]

theorem Stage.terminal_stage (hm : 0 < m) (hn : m ≤ n) (hf : Stage m f) :
    Stage 1 (terminal m f) := by
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    by_cases h : m=1
    · subst m;rw [terminal_one];exact hf
    let i := Cell.last.{u} hm hn
    have ht : idx i + 1 = m := Cell.last_spec.{u} hm hn
    have hi : 0 < idx i := by omega
    rw [←ht] at hf ⊢
    rw [terminal_step hi]
    exact ih _ (by omega) hi i.down.isLt.le (hf.lower hi)

theorem Stage.terminal_nonzero (hm : 0 < m) (hn : m ≤ n) (hf : Stage m f)
    {g : Ambient K n} (hg : f g ≠ 0) :
    ∃ r : AL K n, terminal m f (diagonalEmbedding K n r*g) ≠ 0 := by
  induction m using Nat.strong_induction_on generalizing f g with
  | h m ih =>
    by_cases h : m=1
    · subst m;exact ⟨1,by rw [terminal_one,map_one,one_mul];exact hg⟩
    let i := Cell.last.{u} hm hn
    have ht : idx i + 1 = m := Cell.last_spec.{u} hm hn
    have hi : 0 < idx i := by omega
    rw [←ht] at hf ⊢
    obtain ⟨a,_,ha⟩ := hf.stable.propagate hf.cont hf.cusp hi (nontrivial K) hg
    obtain ⟨r,hr⟩ := ih _ (by omega) hi i.down.isLt.le (hf.lower hi) ha
    exact ⟨r*a,by rw [terminal_step hi,map_mul,mul_assoc];exact hr⟩

end Ascent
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
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

namespace Cell
variable (F : Cell K n) {m : ℕ} {w f h : Ambient K n → ℂ}

theorem descend (hm : 0 < m) (hn : m ≤ n) (hw : Fixed w)
    (hf : Stage m f) (hh : Stage m h)
    (D : Rankin.Stages.Window (F.J m)) (U : Rankin.Stages.Window (F.J 1))
    (hi : Square w f (D.base (Periodic.haar K n)))
    (hk : Square w h (D.base (Periodic.haar K n))) :
    Square w (terminal m f) (U.base (Periodic.haar K n)) ∧
    Square w (terminal m h) (U.base (Periodic.haar K n)) ∧
    (∫ g, weighted w f h g ∂D.base (Periodic.haar K n)) =
    ∫ g, weighted w (terminal m f) (terminal m h) g ∂U.base (Periodic.haar K n) := by
  induction m using Nat.strong_induction_on generalizing f h with
  | h m ih =>
    by_cases e : m = 1
    · subst m
      rw [terminal_one,terminal_one]
      have he := (F.law_J 1).symmetric
      exact ⟨(D.integrable_iff U he (hw.measurable hf hf) (hw.stationary hf hf F hn)).mp hi,
        (D.integrable_iff U he (hw.measurable hh hh) (hw.stationary hh hh F hn)).mp hk,
        D.equal U he (hw.measurable hf hh) (hw.stationary hf hh F hn)⟩
    let i := last.{u} hm hn
    have ht : idx i + 1 = m := last_spec.{u} hm hn
    have hj : 0 < idx i := by omega
    clear_value i
    have hle : idx i < m := by omega
    subst m
    let V := F.cutJ (idx i) hj i.down.isLt.le
    have ha := F.descent_square (U:=V) hj hw hf hi
    have hb := F.descent_square (U:=V) hj hw hh hk
    obtain ⟨a,b,c⟩ := ih (idx i) hle hj i.down.isLt.le (hf.lower hj) (hh.lower hj) V ha hb
    rw [terminal_step hj,terminal_step hj]
    exact ⟨a,b,(F.descent_pair (U:=V) hj hw hf hh hi hk).trans c⟩

end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMMass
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

namespace Test
variable (T : Test K n)
def post (g : Ambient K n) : Test K n where
  φ := T.φ ∘ move (split K n g).1
  ψ := T.ψ ∘ move (split K n g).2
  smooth := by
    let L : Arch K n →L[ℝ] Arch K n :=
      ⟨(vecMulLinear (split K n g).1.val).restrictScalars ℝ,(move (split K n g).1).continuous⟩
    change ContDiff ℝ ∞ (T.φ ∘ L)
    exact T.smooth.comp (ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Arch K n) (F:=Arch K n) (n:=∞) L)
  finite := T.finite.comp (move _).continuous
  stable := by
    let e := move (split K n g).2
    have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
    filter_upwards [ht.eventually T.stable] with y hy
    intro x
    change T.ψ (e (x+y)) = T.ψ (e x)
    rw [map_add,hy]
  compactA := T.compactA.comp_homeomorph (move _).toHomeomorph
  compactF := T.compactF.comp_homeomorph (move _).toHomeomorph

lemma post_eval (g : Ambient K n) (x : Row K n) : (T.post g).eval x = T.eval (move g x) := by
  rw [eval,eval,arch_move,ultr_move];rfl

def positive (x : Row K n) : ℂ := ‖T.eval x‖

lemma positive_support : HasCompactSupport T.positive :=
  T.compact_eval.norm.comp_left (g:=Complex.ofReal) Complex.ofReal_zero

lemma positive_cont : Continuous T.positive := Complex.continuous_ofReal.comp T.continuous_eval.norm

def mass (g : Ambient K n) := point (principal K n) (T.positive ∘ move g)

lemma mass_cont : Continuous T.mass :=
  Lattice.moving_cont (principal K n) T.positive_support T.positive_cont
    move move_cont (fun y x ↦ (move y).symm_apply_apply x)

lemma mass_post (g a : Ambient K n) : T.mass (g*a) = (T.post a).mass g := by
  rw [mass,mass,move_mul]
  apply tsum_congr;intro x
  exact congrArg Complex.ofReal (congrArg Norm.norm (T.post_eval a (move g x.val)).symm)

lemma mass_auto : Auto (Gamma K n) T.mass := by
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
  unfold mass point
  rw [move_mul]
  exact e.tsum_eq (fun x ↦ T.positive (move g x.val))

lemma mass_eq (g : Ambient K n) :
    ‖T.mass g‖ = ∑' x : Rational K n, ‖T.eval (move g (entire K ∘ x))‖ := by
  have he : T.mass g = ∑' x : Rational K n, T.positive (move g (entire K ∘ x)) :=
    ((enumerate K n).tsum_eq (fun x ↦ T.positive (move g x.val))).symm
  rw [he]
  simp only [positive,←Complex.ofReal_tsum,Complex.norm_real,Real.norm_of_nonneg
    (tsum_nonneg (fun _ ↦ norm_nonneg _))]

lemma flow_zero : flow K n 0 = 1 := by
  apply (split K n).injective
  rw [flow_split,map_one]
  refine Prod.ext (Units.ext ?_) rfl
  change diagonal (fun _ ↦ algebraMap ℝ (realRing K) (Real.exp (-0))) = _
  simp only [neg_zero,Real.exp_zero,map_one,Matrix.diagonal_one]
  rfl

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
namespace Test
variable (T : Test K n)

theorem mass_growth (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Ambient K n, Reduced (split K n g) → level g ≤ B →
    ‖T.mass g‖ ≤ C * Real.exp (dimRow K n * logHeight (split K n g)) := by
  obtain ⟨D,hd,hD,h,M,hM,hm⟩ := T.good_domain
  let μ := Periodic.add K n
  obtain ⟨C,L,hC,hL,hc⟩ := T.increments 0
  have hd' : 0 < μ.real D := ENNReal.toReal_pos (h.measure_ne_zero (NeZero.ne _))
    (ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure) hD.measure_lt_top))
  refine ⟨C * Real.exp B * μ.real (T.reach (L+M)) / μ.real D,by positivity,?_⟩
  intro g hg hB
  let H := logHeight (split K n g)
  let R := M * Real.exp (-0+H)
  have hR : 0 ≤ R := by unfold R;positivity
  have hs := hc _ hR [] rfl (by simp)
  simp only [Lattice.increment,id_eq,pow_zero,mul_one,Nat.cast_zero,
    zero_add,one_mul] at hs
  have ht := hm g hg 0
  rw [flow_zero,one_mul] at ht
  let V := T.reach (L+R)
  have hv : IsCompact V := T.compact_reach _
  have hp := point_bound h hd hD (T.positive_support.comp_homeomorph (move g).toHomeomorph)
    ((move g).toHomeomorph.isCompact_preimage.mpr hv) hC
    (fun x ↦ by
      change ‖(‖T.eval (move g x)‖ : ℂ)‖ ≤ C
      rw [Complex.norm_real,norm_norm];exact (hs _).1)
    (fun x hx y hy ↦ by
      change move g (x+y) ∈ V
      rw [map_add]
      refine (hs _).2 (fun he ↦ hx ?_) _ (ht hy)
      change (‖T.eval (move g x)‖ : ℂ) = 0
      rw [he,norm_zero,Complex.ofReal_zero])
  change μ.real D * ‖T.mass g‖ ≤ C * μ.real (move g ⁻¹' V) at hp
  rw [shift_mass _ _ hv.measurableSet,←show level g = logShift (move g) from rfl] at hp
  have hh : μ.real V ≤ Real.exp (dimRow K n*H)*μ.real (T.reach (L+M)) :=
    T.mass_bound (le_refl 0) (show 0 ≤ H from logHeight_nonneg _) hL hM
  rw [div_mul_eq_mul_div,le_div_iff₀ hd',mul_comm]
  exact hp.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.exp_le_exp.mpr hB) hh measureReal_nonneg (Real.exp_pos _).le) hC).trans
      (le_of_eq (by unfold H;ring)))

variable {w : ℝ → ℂ}
theorem mass_integrable (D : Chart K n) (hw : Weight w) (hx : OnUnitarySpectrum X)
    (x : X.V) :
    Integrable (fun g ↦ (w (level g) * T.mass g) * sample x g) D.μ := by
  obtain ⟨B,M,hM,h⟩ := hw.cap
  obtain ⟨C,hC,hc⟩ := T.mass_growth B
  apply supported.integrable (k:=dimRow K n) _ hx x
  refine ⟨(hw.1.comp level_cont).mul T.mass_cont,B,M*C,by positivity,fun g hg he ↦ ?_⟩
  obtain ⟨hb,hm⟩ := h _ (left_ne_zero_of_mul he)
  refine ⟨hb,?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul hm (hc _ hg ((le_abs_self _).trans hb)) (norm_nonneg _) hM

theorem mass_shift (D : Chart K n) (hw : Weight w) (hx : OnUnitarySpectrum X)
    (x : X.V) (a : Ambient K n) :
    Integrable (fun g ↦ (w (level g) * T.mass g) * sample x (g*a)) D.μ := by
  let f := fun g ↦ (w (level g) * T.mass g) * sample x (g*a)
  have h : Auto (Gamma K n) f := by
    intro r g;dsimp only [f];rw [level_auto,T.mass_auto,mul_assoc r.val,sample_auto]
  apply (D.toDomain.finite_shift h a⁻¹).mp
  simp only [f,level_add,T.mass_post,inv_mul_cancel_right, mul_inv_cancel_right]
  exact (T.post a⁻¹).mass_integrable D (hw.translate _) hx x

end Test
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end
