import CoreBatch00280
import CoreBatch00118
import Mathlib.Algebra.Field.ULift
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exp


-- RedIPurity
section


/-! # Simultaneous pure vectors without restricted tensor products -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker
open Module LinearMap UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 1800000
variable {F V I H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {G : I → Type u} [∀ i, Group (G i)]
    {r : H →* Module.End F V} {R : ∀ i, G i →* Module.End F V}
    {A : Set (Module.End F V)} {x : V}

/-- A vector carried by one simple subrepresentation. -/
def Pure (r : H →* Module.End F V) (x : V) : Prop :=
  x = 0 ∨ ∃ D : Submodule F V, SimplePart r D ∧ x ∈ D

theorem Pure.apply (h : Pure r x) (T : Module.End F V)
    (ht : ∀ g y, T (r g y) = r g (T y)) : Pure r (T x) := by
  by_cases h0 : T x = 0
  · exact Or.inl h0
  rcases h with rfl | ⟨D,hd,hx⟩
  · exact (h0 (map_zero _)).elim
  have hx' : T x ∈ D.map T := ⟨x,hx,rfl⟩
  refine Or.inr ⟨D.map T, ⟨fun he ↦ h0 (by rwa [he,Submodule.mem_bot] at hx'), ?_, ?_⟩, hx'⟩
  · rintro g _ ⟨z,hz,rfl⟩
    exact ⟨_,hd.2.1 g z hz,ht g z⟩
  intro E he hp
  have hk : Preserved r (D ⊓ E.comap T) := by
    rintro g z ⟨hz,hz'⟩
    exact ⟨hd.2.1 g z hz,show T (r g z) ∈ E from (ht g z).symm ▸ hp g _ hz'⟩
  rcases hd.2.2 _ inf_le_left hk with hb | ht'
  · left
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨y,hy,rfl⟩ := he hz
    have hy' : y ∈ D ⊓ E.comap T := ⟨hy,hz⟩
    rw [hb,Submodule.mem_bot] at hy'
    rw [hy',map_zero]
    exact Submodule.zero_mem _
  · right
    refine le_antisymm he ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (show z ∈ D ⊓ E.comap T from ht'.symm ▸ hz).2

/-- The image of a vector under all endomorphisms commuting with one local action. -/
def copySpace (r : H →* Module.End F V) (x : V) : Submodule F V where
  carrier := {z | ∃ T : Module.End F V, (∀ g y, T (r g y) = r g (T y)) ∧ T x = z}
  zero_mem' := ⟨0,fun _ _ ↦ (map_zero _).symm,rfl⟩
  add_mem' := by
    rintro _ _ ⟨T,ht,rfl⟩ ⟨S,hs,rfl⟩
    exact ⟨T+S,fun g y ↦ by simp only [LinearMap.add_apply,ht,hs,map_add],rfl⟩
  smul_mem' := by
    rintro a _ ⟨T,ht,rfl⟩
    exact ⟨a • T,fun g y ↦ by simp only [LinearMap.smul_apply,ht,map_smul],rfl⟩

theorem Pure.of_copy (h : Pure r x) {y : V} (hy : y ∈ copySpace r x) : Pure r y := by
  obtain ⟨T,ht,rfl⟩ := hy
  exact h.apply T ht

theorem copy_self (r : H →* Module.End F V) (x : V) : x ∈ copySpace r x :=
  ⟨LinearMap.id,fun _ _ ↦ rfl,rfl⟩

theorem copy_stable (r : H →* Module.End F V) (x : V) (T : Module.End F V)
    (ht : ∀ g y, T (r g y) = r g (T y)) {y : V} (hy : y ∈ copySpace r x) :
    T y ∈ copySpace r x := by
  obtain ⟨S,hs,rfl⟩ := hy
  exact ⟨T.comp S,fun g z ↦ by rw [LinearMap.comp_apply, hs, ht]; rfl,rfl⟩

def Separate (R : ∀ i, G i →* Module.End F V) : Prop :=
  ∀ i j, i ≠ j → ∀ g t x, R i g (R j t x) = R j t (R i g x)

def AllPure (R : ∀ i, G i →* Module.End F V) (x : V) := ∀ i, Pure (R i) x

end BUFM.Jacquet.Whittaker
end


end


-- RedIAOne
section



/-! # Simple subspaces for one archimedean factor -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {A : Subalgebra F (Module.End F V)} {x : V} {M D E : Submodule F V}
    {r : H →* Module.End F V}

def Keeps (A : Subalgebra F (Module.End F V)) (M : Submodule F V) : Prop :=
  ∀ T ∈ A, ∀ y ∈ M, T y ∈ M

def Simple (A : Subalgebra F (Module.End F V)) (M : Submodule F V) : Prop :=
  M ≠ ⊥ ∧ Keeps A M ∧ ∀ N ≤ M, Keeps A N → N = ⊥ ∨ N = M

def Line (A : Subalgebra F (Module.End F V)) (x : V) : Prop :=
  x = 0 ∨ ∃ M, Simple A M ∧ x ∈ M

def Commutes (A : Subalgebra F (Module.End F V)) (T : Module.End F V) : Prop :=
  ∀ S ∈ A, ∀ v, T (S v) = S (T v)

def Joint (A : Subalgebra F (Module.End F V)) : Prop :=
  ∀ M, Keeps A M → (∀ T, Commutes A T → ∀ z ∈ M, T z ∈ M) → M = ⊥ ∨ M = ⊤

def orbit (A : Subalgebra F (Module.End F V)) (x : V) : Submodule F V where
  carrier := {y | ∃ T ∈ A, T x = y}
  zero_mem' := ⟨0,A.zero_mem,rfl⟩
  add_mem' := by
    rintro _ _ ⟨T,ht,rfl⟩ ⟨S,hs,rfl⟩
    exact ⟨T+S,A.add_mem ht hs,rfl⟩
  smul_mem' := by
    rintro c _ ⟨T,ht,rfl⟩
    exact ⟨c • T,Submodule.smul_mem A.toSubmodule c ht,rfl⟩

theorem orbit_self (A : Subalgebra F (Module.End F V)) (x : V) : x ∈ orbit A x := ⟨1,A.one_mem,rfl⟩

theorem orbit_keeps (A : Subalgebra F (Module.End F V)) (x : V) : Keeps A (orbit A x) := by
  rintro T ht _ ⟨S,hs,rfl⟩
  exact ⟨T*S,A.mul_mem ht hs,rfl⟩

theorem Keeps.orbit_le (h : Keeps A M) (hx : x ∈ M) : orbit A x ≤ M := by
  rintro _ ⟨T,ht,rfl⟩
  exact h _ ht _ hx

theorem Line.apply (h : Line A x) {T : Module.End F V} (ht : Commutes A T) : Line A (T x) := by
  by_cases h0 : T x = 0
  · exact Or.inl h0
  rcases h with rfl | ⟨D,hd,hx⟩
  · exact (h0 (map_zero _)).elim
  have hx' : T x ∈ D.map T := ⟨x,hx,rfl⟩
  refine Or.inr ⟨D.map T, ⟨fun he ↦ h0 (by rwa [he,Submodule.mem_bot] at hx'), ?_, ?_⟩, hx'⟩
  · rintro a ha _ ⟨z,hz,rfl⟩
    exact ⟨_,hd.2.1 a ha z hz,ht a ha z⟩
  intro E he hp
  have hk : Keeps A (D ⊓ E.comap T) := by
    rintro a ha z ⟨hz,hz'⟩
    exact ⟨hd.2.1 a ha z hz,show T (a z) ∈ E from (ht a ha z).symm ▸ hp a ha _ hz'⟩
  rcases hd.2.2 _ inf_le_left hk with hb | ht'
  · left
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨y,hy,rfl⟩ := he hz
    have hy' : y ∈ D ⊓ E.comap T := ⟨hy,hz⟩
    rw [hb,Submodule.mem_bot] at hy'
    rw [hy',map_zero]
    exact Submodule.zero_mem _
  · right
    refine le_antisymm he ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (show z ∈ D ⊓ E.comap T from ht'.symm ▸ hz).2

theorem Joint.span (j : Joint A) (hk : Keeps A M) (hn : M ≠ ⊥) :
    Submodule.span F {z | ∃ T, Commutes A T ∧ ∃ y ∈ M, T y = z} = ⊤ := by
  let S := {z | ∃ T, Commutes A T ∧ ∃ y ∈ M, T y = z}
  have hu : M ≤ Submodule.span F S := fun y hy ↦ Submodule.subset_span ⟨1,fun _ _ _ ↦ rfl,y,hy,rfl⟩
  have stay (T : Module.End F V) (hT : ∀ z ∈ S, T z ∈ S) (z : V)
      (hz : z ∈ Submodule.span F S) : T z ∈ Submodule.span F S := by
    induction hz using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span (hT a ha)
    | zero => rw [map_zero];exact zero_mem _
    | add _ _ _ _ ih jh => rw [map_add];exact Submodule.add_mem _ ih jh
    | smul a _ _ ih => rw [map_smul];exact Submodule.smul_mem _ a ih
  refine (j _ ?_ ?_).resolve_left (fun e ↦ hn (eq_bot_iff.mpr (hu.trans e.le)))
  · intro a ha
    apply stay
    rintro _ ⟨T,ht,y,hy,rfl⟩
    exact ⟨T,ht,_,hk _ ha _ hy,ht _ ha _⟩
  intro T ht
  apply stay
  rintro _ ⟨U,hu,y,hy,rfl⟩
  exact ⟨T*U,fun a ha z ↦ by rw [Module.End.mul_apply,hu _ ha,ht _ ha];rfl,y,hy,rfl⟩

theorem simple_of_finite (A : Subalgebra F (Module.End F V)) (x : V) (hx : x ≠ 0)
    (Z : Submodule F V) (hf : FiniteDimensional F Z)
    (hd : ∀ M ≤ orbit A x, Keeps A M → M ≠ ⊥ → M ⊓ Z ≠ ⊥) : ∃ M, Simple A M := by
  let P (d : ℕ) := ∃ M ≤ orbit A x, Keeps A M ∧ M ≠ ⊥ ∧
    finrank F ↥(M ⊓ Z : Submodule F V) = d
  have ex : ∃ d, P d := by
    refine ⟨_,_,le_rfl,orbit_keeps _ _,?_,rfl⟩
    intro e
    have hm := orbit_self A x
    rw [e,Submodule.mem_bot] at hm
    exact hx hm
  obtain ⟨M,le,hm,hn,eq⟩ := Nat.find_spec ex
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hd _ le hm hn)
  have hle := hm.orbit_le hz.1
  refine ⟨orbit A z,fun e ↦ ?_,orbit_keeps _ _,fun N hN h ↦ ?_⟩
  · have h := orbit_self A z
    rw [e,Submodule.mem_bot] at h
    exact hz0 h
  by_cases hb : N = ⊥
  · exact Or.inl hb
  right
  haveI : FiniteDimensional F ↥(M ⊓ Z : Submodule F V) := Submodule.finiteDimensional_of_le inf_le_right
  have he : N ⊓ Z = M ⊓ Z :=
    Submodule.eq_of_le_of_finrank_le (inf_le_inf (hN.trans hle) le_rfl)
      (eq.le.trans (Nat.find_min' ex ⟨N,(hN.trans hle).trans le,h,hb,rfl⟩))
  exact le_antisymm hN (h.orbit_le (show z ∈ N ⊓ Z from he.symm ▸ hz).1)


end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedITransport
section


/-! # Transport of local character functionals through finitely many places -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker
open Module LinearMap UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 1800000
variable {F V I H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {G : I → Type u} [∀ i, Group (G i)]
    {r : H →* Module.End F V} {R : ∀ i, G i →* Module.End F V}
    {A : Set (Module.End F V)} {x : V}

def Stable (A : Set (Module.End F V)) (D : Submodule F V) : Prop :=
  ∀ T ∈ A, ∀ y ∈ D, T y ∈ D

def Centralizes (A : Set (Module.End F V)) (R : ∀ i, G i →* Module.End F V) : Prop :=
  ∀ T ∈ A, ∀ i g y, T (R i g y) = R i g (T y)

def Joint (A : Set (Module.End F V)) (R : ∀ i, G i →* Module.End F V) : Prop :=
  ∀ D : Submodule F V, (∀ i, Preserved (R i) D) → Stable A D → D = ⊥ ∨ D = ⊤

/-- A product of local actions, with at most one factor at each place. -/
inductive Motion (R : ∀ i, G i →* Module.End F V) (y : V) : Set I → V → Prop where
  | start : Motion R y ∅ y
  | step {s : Set I} {z : V} (i : I) (g : G i)
      (hi : i ∉ s) (h : Motion R y s z) : Motion R y (insert i s) (R i g z)

variable {s : Set I} {y z : V}

theorem Motion.act (h : Motion R y s z) (hR : Separate R) (j : I) (a : G j) :
    Motion R y (insert j s) (R j a z) := by
  induction h with
  | start => exact .step j a (by simp) .start
  | @step t w i g hi h ih =>
    rcases eq_or_ne j i with rfl | hj
    · rw [Set.insert_idem, ← Module.End.mul_apply, ← map_mul]
      exact .step _ _ hi h
    · rw [hR j i hj a g w, Set.insert_comm]
      exact .step _ _ (by simp [hi,Ne.symm hj]) ih

theorem Motion.apply (h : Motion R y s z) (hc : Centralizes A R)
    {T : Module.End F V} (ht : T ∈ A) : Motion R (T y) s (T z) := by
  induction h with
  | start => exact .start
  | step i g hi h ih => rw [hc T ht]; exact .step i g hi ih

/-- A nonzero stable subspace generates by finite-place motions. -/
theorem generate (hR : Separate R) (hc : Centralizes A R) (hj : Joint A R)
    {M : Submodule F V} (hm : Stable A M) (hn : M ≠ ⊥) (D : Submodule F V)
    (hd : ∀ y ∈ M, ∀ s z, Motion R y s z → z ∈ D) : D = ⊤ := by
  let W : Set V := {z | ∃ y ∈ M, ∃ s, Motion R y s z}
  let P := Submodule.span F W
  have inv (T : Module.End F V) (ht : ∀ x ∈ W, T x ∈ W) : ∀ x ∈ P, T x ∈ P :=
    show P ≤ P.comap T from Submodule.span_le.mpr (fun x hx ↦ Submodule.subset_span (ht x hx))
  have hp : P ≠ ⊥ := by
    intro hz
    have hle : M ≤ P := fun x hx ↦ Submodule.subset_span ⟨x,hx,∅,.start⟩
    exact hn (eq_bot_iff.mpr (hle.trans_eq hz))
  have ht : P = ⊤ := by
    refine (hj P ?_ ?_).resolve_left hp
    · intro i g
      apply inv
      rintro _ ⟨y,hy,s,h⟩
      exact ⟨_,hy,_,h.act hR i g⟩
    · intro T hT
      apply inv
      rintro _ ⟨y,hy,s,h⟩
      exact ⟨_,hm T hT _ hy,_,h.apply hc hT⟩
  apply eq_top_iff.mpr
  rw [← ht]
  apply Submodule.span_le.mpr
  rintro z ⟨y,hy,s,h⟩
  exact hd _ hy _ _ h

theorem detected_pure (hR : Separate R) (hc : Centralizes A R) (hj : Joint A R)
    (hx : AllPure R x) (hx₀ : x ≠ 0) {f : V →ₗ[F] F} (hf : f ≠ 0) :
    ∃ y, AllPure R y ∧ f y ≠ 0 := by
  let W := {y : V | AllPure R y}
  let P := Submodule.span F W
  have inv (T : Module.End F V) (ht : ∀ y ∈ W, T y ∈ W) : ∀ y ∈ P, T y ∈ P :=
    show P ≤ P.comap T from Submodule.span_le.mpr (fun z hz ↦ Submodule.subset_span (ht z hz))
  have hp : P ≠ ⊥ := fun he ↦ hx₀ (show x ∈ (⊥ : Submodule F V) from
    (show P ≤ ⊥ from he.le) (Submodule.subset_span hx))
  have ht : P = ⊤ := by
    refine (hj P ?_ ?_).resolve_left hp
    · intro i g
      apply inv
      intro y hy j
      rcases eq_or_ne i j with rfl | hij
      · rcases hy i with rfl | ⟨D,hD,hmem⟩
        · exact Or.inl (map_zero _)
        · exact Or.inr ⟨_,hD,hD.2.1 _ _ hmem⟩
      · exact (hy j).apply _ (hR i j hij g)
    · intro T hT
      apply inv
      exact fun y hy i ↦ (hy i).apply T (hc T hT i)
  by_contra! hz
  have hle : P ≤ LinearMap.ker f := Submodule.span_le.mpr fun z h ↦ hz z h
  exact hf (LinearMap.ker_eq_top.mp (eq_top_iff.mpr (ht.symm.le.trans hle)))

end BUFM.Jacquet.Whittaker
end


end


-- RedIASelect
section


/-! # Simultaneous simplicity for the finitely many infinite places -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {A : Subalgebra F (Module.End F V)} {x : V} {M D E : Submodule F V}
    {r : H →* Module.End F V}


theorem Joint.supplement (j : Joint A) (e : ∃ M, Simple A M) (hd : Keeps A D) :
    ∃ N, Keeps A N ∧ IsCompl N D := by
  let P := {N : Submodule F V | Keeps A N ∧ Disjoint N D}
  have ex : ∃ Z, Maximal (· ∈ P) Z := by
    refine zorn_le_nonempty₀ P ?_ ⊥ ⟨?_,disjoint_bot_left⟩ |>.imp fun N h ↦ h.2
    · intro C hC hc a ha
      have hmem (y : V) := Submodule.mem_sSup_of_directed (z:=y) ⟨a,ha⟩ hc.directedOn
      refine ⟨sSup C, ⟨?_, ?_⟩, fun _ hm ↦ le_sSup hm⟩
      · intro T ht y hy
        obtain ⟨M,hm,hyM⟩ := (hmem _).mp hy
        exact le_sSup hm ((hC hm).1 T ht _ hyM)
      apply Submodule.disjoint_def.mpr
      intro y hy hD
      obtain ⟨N,hn,hN⟩ := (hmem _).mp hy
      exact Submodule.disjoint_def.mp (hC hn).2 _ hN hD
    intro T _ y hy
    rw [Submodule.mem_bot] at hy
    rw [hy,map_zero]
    exact zero_mem _
  obtain ⟨N,⟨hN,hn⟩,maxi⟩ := ex
  refine ⟨N,hN,hn,?_⟩
  obtain ⟨E,hE⟩ := e
  rw [codisjoint_iff]
  apply eq_top_iff.mpr
  rw [← j.span hE.2.1 hE.1]
  apply Submodule.span_le.mpr
  rintro _ ⟨T,ht,y,hy,rfl⟩
  rcases (show Line A y from Or.inr ⟨E,hE,hy⟩).apply ht with hz|⟨S,hs,hys⟩
  · rw [hz];exact zero_mem _
  by_cases he : S ≤ N ⊔ D
  · exact he hys
  have hz : S ⊓ (N ⊔ D) = ⊥ := by
    refine (hs.2.2 _ inf_le_left ?_).resolve_right (fun h ↦ he (h ▸ inf_le_right))
    rintro U hu z ⟨hz,hz'⟩
    obtain ⟨w,hw,u,hd',rfl⟩ := Submodule.mem_sup.mp hz'
    refine ⟨hs.2.1 _ hu _ hz,?_⟩
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hN _ hu _ hw,_,hd _ hu _ hd',rfl⟩
  have hsup : N ⊔ S ∈ P := by
    constructor
    · intro U hu z hz
      obtain ⟨w,hw,u,hu',rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_,hN _ hu _ hw,_,hs.2.1 _ hu _ hu',rfl⟩
    apply Submodule.disjoint_def.mpr
    intro z hz' hd'
    obtain ⟨w,hw,u,hu,rfl⟩ := Submodule.mem_sup.mp hz'
    have hu' : u ∈ S ⊓ (N ⊔ D) := ⟨hu,Submodule.mem_sup.mpr
      ⟨-w,N.neg_mem hw,w+u,hd',neg_add_cancel_left _ _⟩⟩
    rw [hz,Submodule.mem_bot] at hu'
    rw [hu',add_zero] at hd' ⊢
    exact Submodule.disjoint_def.mp hn _ hw hd'
  exact (show S ≤ N ⊔ D from le_sup_right.trans ((maxi hsup le_sup_left).trans le_sup_left)) hys

theorem Joint.select (j : Joint A) (e : ∃ M, Simple A M) (hd : Keeps A D) (hn : D ≠ ⊥) :
    ∃ x ∈ D, x ≠ 0 ∧ Line A x := by
  obtain ⟨N,hN,hc⟩ := j.supplement e hd
  let P := D.linearProjOfIsCompl N hc.symm
  let L := D.subtype.comp P
  have hD (y : V) (hy : y ∈ D) : L y = y :=
    congrArg D.subtype (Submodule.linearProjOfIsCompl_apply_left hc.symm ⟨y,hy⟩)
  have hN' (y : V) (hy : y ∈ N) : L y = 0 :=
    congrArg D.subtype (Submodule.linearProjOfIsCompl_apply_right hc.symm ⟨y,hy⟩)
  have hl : Commutes A L := by
    intro T ht y
    obtain ⟨d,h₁,n,h₂,rfl⟩ := Submodule.mem_sup.mp
      (show y ∈ D ⊔ N from by rw [hc.symm.sup_eq_top];trivial)
    rw [map_add,map_add,hD _ (hd _ ht _ h₁),hN' _ (hN _ ht _ h₂),map_add,hD d h₁,hN' n h₂,
      add_zero,add_zero]
  obtain ⟨E,hE⟩ := e
  apply Classical.byContradiction
  intro h
  obtain ⟨x,hx,hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  apply hx₀
  have hy : x ∈ LinearMap.ker L := by
    refine (show ⊤ ≤ LinearMap.ker L from ?_) (Submodule.mem_top)
    rw [← j.span hE.2.1 hE.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨T,ht,y,hy,rfl⟩
    have hh := ((show Line A y from Or.inr ⟨E,hE,hy⟩).apply ht).apply hl
    exact show L (T y) = 0 from Classical.byContradiction fun he ↦ h ⟨_,(P (T y)).prop,he,hh⟩
  exact (hD _ hx).symm.trans hy

theorem choose_many {I : Type u} {A : I → Subalgebra F (Module.End F V)}
    (joint : ∀ i, Joint (A i)) (simple : ∀ i, ∃ M, Simple (A i) M)
    (comm : ∀ i j, i ≠ j → ∀ T ∈ A i, Commutes (A j) T) (s : Finset I)
    {x : V} (hx : x ≠ 0) : ∃ y : V, y ≠ 0 ∧ ∀ i ∈ s, Line (A i) y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz,hu⟩ := ih
    have hb : orbit (A i) z ≠ ⊥ := by
      have := orbit_self (A i) z
      intro h
      rw [h,Submodule.mem_bot] at this
      exact hz this
    obtain ⟨y,⟨T,hT,rfl⟩,hy,hl⟩ := (joint i).select (simple i) (orbit_keeps _ _) hb
    refine ⟨_,hy,fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hl
    exact (hu j h).apply (comm i j (fun e ↦ hi (e.symm ▸ h)) T hT)

end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedICoinvariant
section


/-! # Irreducibility of finite-adelic Whittaker coinvariants

Annihilate all functionals transforming by the fixed character at every
finite place.  One locally pure vector gives the same scalar ratio for
every local functional under any one local translate.  Those relations
are stable under the archimedean operators, which then act irreducibly
on the resulting quotient.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker
open Module LinearMap UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 1800000
variable {F V I H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {G : I → Type u} [∀ i, Group (G i)]
    {r : H →* Module.End F V} {R : ∀ i, G i →* Module.End F V}
    {A : Set (Module.End F V)} {x : V}

variable {B : I → Set (V →ₗ[F] F)} {l : V →ₗ[F] F}

def Functorial (R : ∀ i, G i →* Module.End F V) (B : I → Set (V →ₗ[F] F)) : Prop :=
  ∀ i (T : Module.End F V), (∀ g z, T (R i g z) = R i g (T z)) →
    ∀ f ∈ B i, f.comp T ∈ B i

def UniqueOnSimple (R : ∀ i, G i →* Module.End F V) (B : I → Set (V →ₗ[F] F)) : Prop :=
  ∀ i (D : Submodule F V), SimplePart (R i) D →
    ∀ f ∈ B i, ∀ h ∈ B i, ∀ y ∈ D, ∀ z ∈ D, f z * h y = h z * f y

def kernel (B : I → Set (V →ₗ[F] F)) : Submodule F V where
  carrier := {x | ∀ f, (∀ i, f ∈ B i) → f x = 0}
  zero_mem' f _ := map_zero f
  add_mem' := fun {x y} hx hy f hf ↦ by rw [map_add,hx f hf,hy f hf,add_zero]
  smul_mem' := fun a _ hx f hf ↦ by rw [map_smul,hx f hf,smul_zero]

theorem kernel_stable (hc : Centralizes A R) (hb : Functorial R B) :
    Stable A (kernel B) :=
  fun T ht _ hx f hf ↦ hx (f.comp T) (fun i ↦ hb i T (hc _ ht i) f (hf i))

def radial (R : ∀ i, G i →* Module.End F V) (B : I → Set (V →ₗ[F] F))
    (l : V →ₗ[F] F) (x : V) : Submodule F V where
  carrier := {y | ∀ i g, ∀ f ∈ B i, f (R i g y) = (l (R i g x) / l x) * f y}
  zero_mem' := fun i g f _ ↦ by rw [map_zero,map_zero,mul_zero]
  add_mem' := fun {y z} hy hz i g f hf ↦ by
    rw [map_add,map_add,map_add,hy _ _ _ hf,hz _ _ _ hf,mul_add]
  smul_mem' := fun a _ hy i g f hf ↦ by
    rw [map_smul,map_smul,map_smul,hy _ _ _ hf,mul_smul_comm]

theorem radial_stable (hc : Centralizes A R) (hb : Functorial R B) :
    Stable A (radial R B l x) := by
  intro T ht y hy i g f hf
  rw [← hc _ ht]
  exact hy i g (f.comp T) (hb i T (hc _ ht i) f hf)

theorem radial_mem (hu : UniqueOnSimple R B) (hx : AllPure R x)
    (hl : ∀ i, l ∈ B i) (hne : l x ≠ 0) : x ∈ radial R B l x := by
  intro i g f hf
  rcases hx i with rfl | ⟨D,hD,hd⟩
  · exact (hne (map_zero _)).elim
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  exact hu i _ hD f hf l (hl i) _ hd _ (hD.2.1 _ _ hd)

theorem Motion.scalar (hR : Separate R) (hb : Functorial R B)
    {s : Set I} {y z : V} (h : Motion R y s z) (hy : y ∈ radial R B l x) :
    ∃ a : F, ∀ f, (∀ i ∈ s, f ∈ B i) → f z = a * f y := by
  induction h with
  | start => exact ⟨1,fun _ _ ↦ (one_mul _).symm⟩
  | @step t w i g hi h ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a * (l (R i g x) / l x),fun f hf ↦ ?_⟩
    have e := ha (f.comp (R i g)) (fun j hj ↦ hb j _ (hR i j (fun ez ↦ hi (ez.symm ▸ hj)) g)
      f (hf j (Set.mem_insert_of_mem _ hj)))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hy i g f (hf i (Set.mem_insert _ _)),
      ← mul_assoc] at e
    exact e

theorem Motion.mod_kernel (hR : Separate R) (hb : Functorial R B)
    {s : Set I} {y z : V} (h : Motion R y s z) (hy : y ∈ radial R B l x) :
    ∃ a : F, z - a • y ∈ kernel B := by
  obtain ⟨a,ha⟩ := h.scalar hR hb hy
  exact ⟨a,fun f hf ↦ by rw [map_sub,map_smul,ha _ (fun i _ ↦ hf i),smul_eq_mul,sub_self]⟩

/-- Simplicity of the quotient, expressed without choosing representatives. -/
def SimpleQuotient (A : Set (Module.End F V)) (D : Submodule F V) : Prop :=
  D ≠ ⊤ ∧ Stable A D ∧ ∀ U : Submodule F V, D ≤ U → Stable A U → U = D ∨ U = ⊤

theorem simple_kernel (hR : Separate R) (hc : Centralizes A R) (hj : Joint A R)
    (hb : Functorial R B) (hu : UniqueOnSimple R B) (hx : AllPure R x) (hx₀ : x ≠ 0)
    (hl : ∀ i, l ∈ B i) (hne : l ≠ 0) : SimpleQuotient A (kernel B) := by
  obtain ⟨y,hy,hy₀⟩ := detected_pure hR hc hj hx hx₀ hne
  have hyk : y ∉ kernel B := fun h ↦ hy₀ (h _ hl)
  have hy' : y ∈ radial R B l y := radial_mem hu hy hl hy₀
  have hm := radial_stable (l:=l) (x:=y) hc hb
  have hn : radial R B l y ≠ ⊥ := by
    intro h
    exact hyk (h.le.trans bot_le hy')
  have ht : radial R B l y ⊔ kernel B = ⊤ := by
    apply generate hR hc hj hm hn
    intro w hw s z hz
    obtain ⟨a,ha⟩ := hz.mod_kernel hR hb hw
    exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem _ a hw,_,ha,add_sub_cancel _ _⟩
  refine ⟨fun he ↦ hyk (by rw [he];trivial),kernel_stable hc hb,?_⟩
  intro U hu hU
  by_cases he : radial R B l y ⊓ U = ⊥
  · left
    refine le_antisymm ?_ hu
    intro z hz
    obtain ⟨w,hw,t,ht',rfl⟩ := Submodule.mem_sup.mp
      (show z ∈ radial R B l y ⊔ kernel B from by rw [ht];trivial)
    have hwU : w ∈ U := (Submodule.add_mem_iff_left _ (hu ht')).mp hz
    have hz' : w ∈ radial R B l y ⊓ U := ⟨hw,hwU⟩
    rw [he,Submodule.mem_bot] at hz'
    rwa [hz',zero_add]
  · right
    refine generate hR hc hj (M:=radial R B l y ⊓ U) (fun T hT _ hw ↦ ⟨hm T hT _ hw.1,hU T hT _ hw.2⟩) he U ?_
    intro w hw s z hz
    obtain ⟨a,ha⟩ := hz.mod_kernel hR hb hw.1
    exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem U a hw.2)).mp (hu ha)

end BUFM.Jacquet.Whittaker
end


end


-- RedIMinimize
section


/-! # A simultaneous pure vector in finite-dimensional fixed vectors -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker
open Module LinearMap UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 1800000
variable {F V I H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {G : I → Type u} [∀ i, Group (G i)]
    {r : H →* Module.End F V} {R : ∀ i, G i →* Module.End F V}
    {A : Set (Module.End F V)} {x : V}

/-- If one action does not preserve a candidate subspace, all its
vectors must already be pure for that action. -/
def Candidate (R : ∀ i, G i →* Module.End F V) (D M : Submodule F V) : Prop :=
  M ⊓ D ≠ ⊥ ∧ FiniteDimensional F ↥(M ⊓ D : Submodule F V) ∧
  ∀ i, Preserved (R i) M ∨ ∀ y ∈ M, Pure (R i) y

/-- Minimize the dimension at a fixed finite level. Cutting down by
the commutant orbit of a simple vector at one place preserves the
condition at every other place, even for an infinite family. -/
theorem simultaneous (hR : Separate R) (D : Submodule F V)
    (h₀ : ∃ M, Candidate R D M)
    (single : ∀ (i : I) (M : Submodule F V), Preserved (R i) M →
      M ⊓ D ≠ ⊥ → FiniteDimensional F ↥(M ⊓ D : Submodule F V) →
      ∃ y ∈ M ⊓ D, y ≠ 0 ∧ Pure (R i) y) :
    ∃ x ∈ D, x ≠ 0 ∧ AllPure R x := by
  let P (d : ℕ) := ∃ M : Submodule F V, Candidate R D M ∧
    finrank F ↥(M ⊓ D : Submodule F V) = d
  obtain ⟨M₀,hM₀⟩ := h₀
  have he : ∃ d, P d := ⟨_,M₀,hM₀,rfl⟩
  obtain ⟨M,⟨hn,hf,hM⟩,hd⟩ := Nat.find_spec he
  obtain ⟨x,hx,hx₀⟩ := (Submodule.ne_bot_iff _).mp hn
  refine ⟨x,hx.2,hx₀,fun i ↦ ?_⟩
  rcases hM i with hi | hi
  · obtain ⟨y,hy,hy₀,hp⟩ := single i M hi hn hf
    let T := M ⊓ copySpace (R i) y
    have hle : T ⊓ D ≤ M ⊓ D := inf_le_inf_right _ inf_le_left
    have ht : Candidate R D T := by
      refine ⟨(Submodule.ne_bot_iff _).mpr ⟨y,⟨⟨hy.1,copy_self _ _⟩,hy.2⟩,hy₀⟩,
        Submodule.finiteDimensional_of_le hle,fun j ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · exact Or.inr fun z hz ↦ hp.of_copy hz.2
      rcases hM j with hk | hk
      · exact Or.inl fun g z hz ↦ ⟨hk g z hz.1, copy_stable _ _ _ (hR j i hj g) hz.2⟩
      · exact Or.inr fun z hz ↦ hk z hz.1
    have hmin := Nat.find_min' he (m := finrank F ↥(T ⊓ D : Submodule F V)) ⟨T,ht,rfl⟩
    have heq : T ⊓ D = M ⊓ D := Submodule.eq_of_le_of_finrank_le hle (hd.le.trans hmin)
    have hxt : x ∈ T ⊓ D := heq.symm ▸ hx
    exact hp.of_copy hxt.1.2
  · exact hi x hx.1

end BUFM.Jacquet.Whittaker
end


end


-- RedIACompress
section


/-! # A compact coefficient separates every nonzero subrepresentation -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {A : Subalgebra F (Module.End F V)} {x : V} {M D E : Submodule F V}
    {r : H →* Module.End F V}


def part (h : Preserved r D) : H →* Module.End F D where
  toFun g := (r g).restrict (h g)
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun _ ↦ Subtype.ext (by simp)

theorem simple_part (h : SimplePart r D) (M : Submodule F D)
    (hm : Preserved (part h.2.1) M) : M = ⊥ ∨ M = ⊤ := by
  have hp : Preserved r (M.map D.subtype) := by
    rintro g _ ⟨y,hy,rfl⟩
    exact ⟨_,hm g y hy,rfl⟩
  rcases h.2.2 _ (Submodule.map_subtype_le ..) hp with h0|hD
  · left
    exact Submodule.map_injective_of_injective D.injective_subtype (by rw [h0,Submodule.map_bot])
  right
  exact Submodule.map_injective_of_injective D.injective_subtype
    (by rw [hD,Submodule.map_top,Submodule.range_subtype])

theorem lift_action [IsAlgClosed F] [FiniteDimensional F D] (h : SimplePart r D)
    (hr : ∀ k, r k ∈ A) (T : Module.End F D) :
    ∃ a ∈ A, ∀ z : D, a z.val = (T z).val := by
  have hT : T ∈ Submodule.span F (Set.range (part h.2.1)) := by
    rw [Reduction.Density.image_spanning (part h.2.1) (simple_part h)]
    trivial
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact ⟨_,hr g,fun _ ↦ rfl⟩
  | zero => exact ⟨0,A.zero_mem,fun _ ↦ rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    exact ⟨a+b,A.add_mem ha hb,fun z ↦ by rw [LinearMap.add_apply,ea,eb];rfl⟩
  | smul c _ _ hx =>
    obtain ⟨a,ha,ea⟩ := hx
    exact ⟨c • a,A.toSubmodule.smul_mem _ ha,fun z ↦ by rw [LinearMap.smul_apply,ea];rfl⟩

/-- Testing a compact type requires just one scalar-valued average. -/
def Compress (A : Subalgebra F (Module.End F V)) (D Z : Submodule F V) : Prop :=
  ∃ ℓ : Module.Dual F (D →ₗ[F] V), ℓ D.subtype ≠ 0 ∧
    ∀ (T : Module.End F V), Commutes A T → ∀ a ∈ A,
      ∀ M : Submodule F V, Keeps A M → (∀ z : D, a z.val ∈ M) →
        M ⊓ Z = ⊥ → ℓ (T.comp (a.comp D.subtype)) = 0

theorem simple_of_compress [IsAlgClosed F] [FiniteDimensional F D]
    (j : Joint A) (h : SimplePart r D) (hr : ∀ k, r k ∈ A)
    {Z : Submodule F V} (hf : FiniteDimensional F Z) (hc : Compress A D Z) :
    ∃ M, Simple A M := by
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
  refine simple_of_finite A x hx0 Z hf (fun M hM hk hn h0 ↦ ?_)
  obtain ⟨ℓ,hnℓ,hℓ⟩ := hc
  have rankOne (f : Module.Dual F D) (y : V) : ℓ (f.smulRight y) = 0 := by
    have hy : y ∈ Submodule.span F {z | ∃ T, Commutes A T ∧ ∃ z' ∈ M, T z' = z} := by
      rw [j.span hk hn]
      trivial
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨T,ht,y,hy,rfl⟩ := hz
      obtain ⟨U,hu,rfl⟩ := hM hy
      obtain ⟨P,hp,he⟩ := lift_action h hr (f.smulRight ⟨x,hx⟩)
      have hP (z : D) : (U*P) z.val = f z • U x := by
        rw [Module.End.mul_apply,he]
        change U (f z • x) = _
        rw [map_smul]
      have eq : f.smulRight (T (U x)) = T.comp ((U*P).comp D.subtype) := by
        ext z
        change f z • T (U x) = T ((U*P) z.val)
        rw [hP,map_smul]
      rw [eq]
      exact hℓ T ht _ (A.mul_mem hu hp) M hk (fun z ↦ by rw [hP];exact M.smul_mem _ hy) h0
    | zero => simp
    | add y z _ _ hy hz =>
      rw [show f.smulRight (y+z) = f.smulRight y + f.smulRight z from
        LinearMap.ext (fun t ↦ smul_add _ _ _),map_add,hy,hz,add_zero]
    | smul c y _ hy =>
      rw [show f.smulRight (c • y) = c • f.smulRight y from
        LinearMap.ext (fun t ↦ smul_comm _ _ _),map_smul,hy,smul_zero]
  let b := Module.finBasis F D
  have eq : D.subtype = ∑ i, (b.coord i).smulRight (b i).val := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.sum_apply]
    exact (congrArg D.subtype (b.sum_repr z) |>.symm).trans (by rw [map_sum];rfl)
  exact hnℓ (by rw [eq,map_sum];exact Finset.sum_eq_zero fun i _ ↦ rankOne _ _)


end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedIAMean
section







/-! # Averaging an algebraically compact orbit using its scalar coefficients -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
open MeasureTheory
abbrev C := ULift.{u} ℂ
variable {V H : Type u} [AddCommGroup V] [Module C.{u} V]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    {A : Subalgebra C.{u} (Module.End C.{u} V)} {x : V} {M D E : Submodule C.{u} V}
    {r c : H →* Module.End C.{u} V}

structure Test (f : H → V) : Prop where
  finite : ∃ D : Submodule C.{u} V, FiniteDimensional C.{u} D ∧ ∀ k, f k ∈ D
  cont : ∀ ℓ : Module.Dual C.{u} V, Continuous (fun k ↦ (ℓ (f k)).down)

variable {f g : H → V}

theorem Test.add (hf : Test f) (hg : Test g) : Test (fun k ↦ f k + g k) := by
  obtain ⟨D,hD,hd⟩ := hf.finite
  obtain ⟨E,hE,he⟩ := hg.finite
  refine ⟨⟨D ⊔ E,inferInstance,fun k ↦ Submodule.mem_sup.mpr ⟨_,hd k,_,he k,rfl⟩⟩,?_⟩
  intro ℓ
  simp only [map_add]
  exact (hf.cont ℓ).add (hg.cont ℓ)

theorem Test.smul (hf : Test f) {a : H → C.{u}} (ha : Continuous (fun k ↦ (a k).down)) :
    Test (fun k ↦ a k • f k) := by
  obtain ⟨D,hD,hd⟩ := hf.finite
  refine ⟨⟨D,hD,fun k ↦ D.smul_mem _ (hd k)⟩,?_⟩
  intro ℓ
  simp only [map_smul]
  exact ha.mul (hf.cont ℓ)

theorem Test.sum {I : Type*} {f : I → H → V} (s : Finset I) (h : ∀ i ∈ s, Test (f i)) :
    Test (fun k ↦ ∑ i ∈ s, f i k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨⊥,inferInstance,fun _ ↦ zero_mem _⟩,fun _ ↦ continuous_const⟩
  | @insert i s he ih =>
    simp only [Finset.sum_insert he]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem dual_eq {x y : V} (h : ∀ ℓ : Module.Dual C.{u} V, (ℓ x).down = (ℓ y).down) : x = y := by
  apply sub_eq_zero.mp
  exact (Module.forall_dual_apply_eq_zero_iff C.{u} _).mp fun ℓ ↦ by
    rw [map_sub]
    exact sub_eq_zero.mpr (ULift.ext _ _ (h ℓ))

variable [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]
theorem Test.integrable (hf : Test f) (ℓ : Module.Dual C.{u} V) :
    Integrable (fun k ↦ (ℓ (f k)).down) μ :=
  (hf.cont ℓ).integrable_of_hasCompactSupport (.of_compactSpace _)

def Mean (μ : Measure H) (f : H → V) (x : V) : Prop :=
  ∀ ℓ : Module.Dual C.{u} V, (ℓ x).down = ∫ k, (ℓ (f k)).down ∂μ

theorem Mean.unique {x y : V} (hx : Mean μ f x) (hy : Mean μ f y) : x = y :=
  dual_eq fun ℓ ↦ (hx ℓ).trans (hy ℓ).symm

theorem mean_exists (μ : Measure H) [IsProbabilityMeasure μ] (hf : Test f) :
    ∃ x ∈ Submodule.span C.{u} (Set.range f), Mean μ f x := by
  let D := Submodule.span C.{u} (Set.range f)
  haveI : FiniteDimensional C.{u} D := by
    obtain ⟨S,hs,ht⟩ := hf.finite
    have he : D ≤ S := Submodule.span_le.mpr (Set.range_subset_iff.mpr ht)
    exact Submodule.finiteDimensional_of_le he
  let b := Module.finBasis C.{u} D
  choose L hL using fun i ↦ (b.coord i).exists_extend
  have repr (k : H) : ∑ i, L i (f k) • (b i).val = f k := by
    let y : D := ⟨f k,Submodule.subset_span (Set.mem_range_self k)⟩
    have he (i) : L i (f k) = b.repr y i := DFunLike.congr_fun (hL i) y
    simp_rw [he]
    have hv := congrArg D.subtype (b.sum_repr y)
    rw [map_sum] at hv
    exact hv
  let a := fun i ↦ ULift.up.{u} (∫ k, (L i (f k)).down ∂μ)
  refine ⟨∑ i, a i • (b i).val,D.sum_mem (fun i _ ↦ D.smul_mem _ (b i).property),fun ℓ ↦ ?_⟩
  have e (k) : (ℓ (f k)).down = ∑ i, (L i (f k)).down * (ℓ (b i).val).down := by
    have hu := congrArg ℓ (repr k)
    simp only [map_sum,map_smul,smul_eq_mul] at hu
    rw [← hu]
    exact map_sum (ULift.ringEquiv.toRingHom : C.{u} →+* ℂ) _ _
  simp only [map_sum,map_smul,smul_eq_mul,e]
  rw [integral_finset_sum _ (fun i _ ↦ (hf.integrable (μ:=μ) (L i)).mul_const _)]
  simp only [integral_mul_const]
  exact map_sum (ULift.ringEquiv.toRingHom : C.{u} →+* ℂ) _ _

theorem Mean.mem (hf : Test f) (hm : Mean μ f x) (hs : ∀ k, f k ∈ M) : x ∈ M := by
  obtain ⟨z,hz,he⟩ := mean_exists μ hf
  rw [hm.unique he]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hs) hz


end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedIAHaar
section


/-! # Averaging conjugates of algebraic linear operators -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
open MeasureTheory
variable {V H : Type u} [AddCommGroup V] [Module C.{u} V]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    {A : Subalgebra C.{u} (Module.End C.{u} V)} {x : V} {M D E : Submodule C.{u} V}
    {r c : H →* Module.End C.{u} V}

variable [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]

def Bounded (r : H →* Module.End C.{u} V) : Prop :=
  ∀ x : V, Test (fun k ↦ r k x)

def adjoint (r : H →* Module.End C.{u} V) (a : Module.End C.{u} V) (k : H) :
    Module.End C.{u} V := r k * a * r k⁻¹

theorem Bounded.conjugate (h : Bounded r) (a : Module.End C.{u} V) (x : V) :
    Test (fun k ↦ adjoint r a k x) := by
  obtain ⟨D,hD,hd⟩ := (h x).finite
  let b := Module.finBasis C.{u} D
  choose L hL using fun i ↦ (b.coord i).exists_extend
  have repr (k : H) : ∑ i, L i (r k⁻¹ x) • (b i).val = r k⁻¹ x := by
    let z : D := ⟨r k⁻¹ x,hd _⟩
    have he (i) : L i (r k⁻¹ x) = b.repr z i := DFunLike.congr_fun (hL i) z
    simp_rw [he]
    have hv := congrArg D.subtype (b.sum_repr z)
    rw [map_sum] at hv
    exact hv
  have he : (fun k ↦ adjoint r a k x) =
      fun k ↦ ∑ i, L i (r k⁻¹ x) • r k (a (b i).val) := by
    funext k
    change r k (a (r k⁻¹ x)) = _
    conv => lhs;rw [← repr k]
    simp only [map_sum,map_smul]
  rw [he]
  exact Test.sum (f:=fun i k ↦ L i (r k⁻¹ x) • r k (a (b i).val)) _
    (fun i _ ↦ (h _).smul (((h x).cont (L i)).comp continuous_inv))

theorem average_exists (μ : Measure H) [IsProbabilityMeasure μ]
    (h : Bounded r) (a : Module.End C.{u} V) :
    ∃ T : Module.End C.{u} V, ∀ x, Mean μ (fun k ↦ adjoint r a k x) (T x) := by
  choose y hy' hy using fun x ↦ mean_exists μ (h.conjugate a x)
  refine ⟨⟨⟨y,?_⟩,?_⟩,hy⟩
  · intro x z
    apply dual_eq
    intro ℓ
    rw [hy,map_add]
    simp only [map_add]
    change (∫ k, (ℓ (adjoint r a k x)).down + (ℓ (adjoint r a k z)).down ∂μ) =
      (ℓ (y x)).down + (ℓ (y z)).down
    rw [integral_add ((h.conjugate a x).integrable ℓ) ((h.conjugate a z).integrable ℓ),hy,hy]
  intro d x
  change y (d • x) = d • y x
  apply dual_eq
  intro ℓ
  rw [hy,map_smul]
  simp only [map_smul]
  change (∫ k, d.down * (ℓ (adjoint r a k x)).down ∂μ) = d.down * (ℓ (y x)).down
  rw [integral_const_mul,hy]

variable {a T : Module.End C.{u} V}
    (h : ∀ x, Mean μ (fun k ↦ adjoint r a k x) (T x))

include h in
theorem average_commute [μ.IsMulLeftInvariant] (g : H) (x : V) :
    T (r g x) = r g (T x) := by
  apply dual_eq
  intro ℓ
  have he := h x (ℓ.comp (r g))
  rw [h,← integral_mul_left_eq_self _ g]
  simp only [LinearMap.comp_apply] at he
  rw [he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k ↦ by
    simp only [adjoint,Module.End.mul_apply,_root_.mul_inv_rev,map_mul]
    rw [← Module.End.mul_apply (r g⁻¹),← map_mul,inv_mul_cancel,map_one]
    rfl

include h in
theorem average_other {b : Module.End C.{u} V}
    (ha : ∀ z, a (b z) = b (a z)) (hr : ∀ g z, r g (b z) = b (r g z)) (x : V) :
    T (b x) = b (T x) := by
  apply dual_eq
  intro ℓ
  have he := h x (ℓ.comp b)
  simp only [LinearMap.comp_apply] at he
  rw [h,he]
  simp only [adjoint,Module.End.mul_apply,hr,ha]

def coefficient (μ : Measure H) [IsProbabilityMeasure μ] {D : Submodule C.{u} V}
    (hr : Preserved r D) (hb : Bounded r)
    (x : D) (ℓ : Module.Dual C.{u} V) : Module.Dual C.{u} (D →ₗ[C.{u}] V) := by
  let f (a : D →ₗ[C.{u}] V) (k : H) := (ℓ (r k (a (part hr k⁻¹ x)))).down
  have hf (a) : Integrable (f a) μ := by
    obtain ⟨t,ht⟩ := LinearMap.exists_extend a
    rw [← ht]
    exact (hb.conjugate t x.val).integrable ℓ
  refine { toFun := fun a ↦ ⟨∫ k, f a k ∂μ⟩, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply ULift.ext
    exact (show ∫ k, f (a+b) k ∂μ = ∫ k, f a k + f b k ∂μ from by
      simp only [f,LinearMap.add_apply,map_add];rfl).trans (integral_add (hf a) (hf b))
  intro d a
  apply ULift.ext
  exact (show ∫ k, f (d • a) k ∂μ = ∫ k, d.down * f a k ∂μ from by
    simp only [f,LinearMap.smul_apply,map_smul];rfl).trans (integral_const_mul _ _)

end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedIACriterion
section


/-! # Compact admissibility forces simple subrepresentations on each side -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
open MeasureTheory
variable {V H : Type u} [AddCommGroup V] [Module C.{u} V]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    {A : Subalgebra C.{u} (Module.End C.{u} V)} {x : V} {M D E : Submodule C.{u} V}
    {r c : H →* Module.End C.{u} V}

def Centralizes (r : H →* Module.End C.{u} V) (T : Module.End C.{u} V) : Prop :=
  ∀ k z, T (r k z) = r k (T z)

def Detected (A : Subalgebra C.{u} (Module.End C.{u} V)) (c : H →* Module.End C.{u} V)
    (E : Submodule C.{u} V) : Prop :=
  ∃ Z : Submodule C.{u} V, FiniteDimensional C.{u} Z ∧
    ∀ T : Module.End C.{u} V, Centralizes c T →
    (∀ b : Module.End C.{u} V, Commutes A b → Centralizes c b → ∀ z, T (b z) = b (T z)) →
    ∀ x ∈ E, T x ∈ Z

def Splits (A : Subalgebra C.{u} (Module.End C.{u} V))
    (c r : H →* Module.End C.{u} V) : Prop :=
  (∀ k, r k ∈ A) ∧
  ∀ k, ∃ b, Commutes A b ∧ ∀ z, c k z = r k (b z)

theorem compress_of_integral [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (h : SimplePart r D) (hd : D ≤ E)
    (hb : Bounded r) (hs : Splits A c r) (he : Detected A c E) :
    ∃ Z : Submodule C.{u} V, FiniteDimensional C.{u} Z ∧ Compress A D Z := by
  obtain ⟨x,hx,hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
  obtain ⟨ℓ,hℓ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff C.{u} x).mp hx₀)
  obtain ⟨Z,hZ,hz⟩ := he
  let w : D := ⟨x,hx⟩
  refine ⟨Z,hZ,coefficient μ h.2.1 hb w ℓ,?_,?_⟩
  · intro hh
    have heq : (∫ k, (ℓ (r k (r k⁻¹ x))).down ∂μ) = 0 := congrArg ULift.down hh
    simp only [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at heq
    simp [integral_const] at heq
    exact hℓ (ULift.ext _ _ heq)
  intro T ht a ha M hm ham hmZ
  obtain ⟨P,hP⟩ := average_exists μ hb a
  have hb' (b : Module.End C.{u} V) (hc : Commutes A b) (y : V) :
      P (b y) = b (P y) :=
    average_other hP (fun z ↦ (hc _ ha z).symm)
      (fun g z ↦ (hc _ (hs.1 g) z).symm) y
  have hi : Centralizes c P := by
    intro k z
    obtain ⟨b,hc,hk⟩ := hs.2 k
    rw [hk,hk,average_commute hP,hb' b hc]
  have hm' : P x ∈ M := by
    apply Mean.mem (hb.conjugate a x) (hP x)
    intro k
    exact hm _ (hs.1 k) _ (ham (part h.2.1 k⁻¹ w))
  have hz' : P x ∈ Z := hz P hi (fun b h _ ↦ hb' b h) _ (hd hx)
  have h0 : P x = 0 := by
    have hv : P x ∈ M ⊓ Z := ⟨hm',hz'⟩
    rwa [hmZ,Submodule.mem_bot] at hv
  apply ULift.ext
  change (∫ k, (ℓ (r k (T (a (r k⁻¹ x))))).down ∂μ) = 0
  have ht' (k : H) (z : V) : r k (T z) = T (r k z) := (ht _ (hs.1 k) _).symm
  simp_rw [ht']
  exact (hP x (ℓ.comp T)).symm.trans (by rw [h0,map_zero];rfl)

theorem one_factor [IsAlgClosed C.{u}]
    (joint : Joint A) (h : SimplePart r D) (hf : FiniteDimensional C.{u} D)
    (hd : D ≤ E) (hb : Bounded r) (hs : Splits A c r) (he : Detected A c E) :
    ∃ M, Simple A M := by
  letI := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let L : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Set.univ,isCompact_univ⟩,by rw [interior_univ];exact Set.univ_nonempty⟩
  let μ := Measure.haarMeasure L
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀:=L)⟩
  letI : μ.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _
  obtain ⟨Z,hZ,hc⟩ := compress_of_integral μ h hd hb hs he
  exact simple_of_compress joint h hs.1 hZ hc

end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedIAInside
section



/-! # Detecting an algebraic finite compact type by its coefficients -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {A : Subalgebra F (Module.End F V)} {x : V} {M D E : Submodule F V}
    {r : H →* Module.End F V}


theorem inside (r : H →* Module.End F V) (e : E ≠ ⊥) (f : FiniteDimensional F E)
    (p : Preserved r E) : ∃ D ≤ E, SimplePart r D ∧ FiniteDimensional F D := by
  let P (m : ℕ) := ∃ D ≤ E, D ≠ ⊥ ∧ Preserved r D ∧ finrank F D = m
  have hp : ∃ m, P m := ⟨_,E,le_rfl,e,p,rfl⟩
  obtain ⟨D,hD,hD0,hpD,hd⟩ := Nat.find_spec hp
  haveI : FiniteDimensional F D := Submodule.finiteDimensional_of_le hD
  refine ⟨D,hD,⟨hD0,hpD,?_⟩,inferInstance⟩
  intro S hSD hS
  by_cases hs : S = ⊥
  · exact Or.inl hs
  haveI : FiniteDimensional F S := Submodule.finiteDimensional_of_le hSD
  have hle := Nat.find_min' hp (m:=finrank F S) ⟨S,hSD.trans hD,hs,hS,rfl⟩
  exact Or.inr (Submodule.eq_of_le_of_finrank_le hSD (hd.le.trans hle))

theorem all_coefficients {W I : Type u} [AddCommGroup W] [Module C.{u} W]
    [FiniteDimensional C.{u} W] [TopologicalSpace H] (g : H → W)
    (eval : I → Module.Dual C.{u} W)
    (sep : ∀ x, (∀ i, eval i x = 0) → x = 0)
    (he : ∀ i, Continuous fun k ↦ (eval i (g k)).down)
    (ℓ : Module.Dual C.{u} W) : Continuous fun k ↦ (ℓ (g k)).down := by
  let L := Submodule.span C.{u} (Set.range eval)
  have h : L.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    exact sep f (fun i ↦ (Submodule.mem_dualCoannihilator f).mp hf (eval i)
      (Submodule.subset_span (Set.mem_range_self i)))
  have ht : L = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=L),h,Submodule.dualAnnihilator_bot]
  let T : Submodule C.{u} (Module.Dual C.{u} W) :=
    { carrier := {y | Continuous (fun k ↦ (y (g k)).down)}
      zero_mem' := continuous_const
      add_mem' := fun hx hy ↦ hx.add hy
      smul_mem' := fun c _ hy ↦ (continuous_const (y:=c.down)).mul hy }
  have hle : L ≤ T := Submodule.span_le.mpr (Set.range_subset_iff.mpr he)
  exact hle (show ℓ ∈ L from ht.symm ▸ Submodule.mem_top)

end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedIBInterpolate
section

/-! # Interpolation on a simple finite-dimensional compact type -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.AtInfinity
open Module LinearMap UnitaryForm Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {F V H W : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {A : Subalgebra F (Module.End F V)} {x : V} {M D E : Submodule F V}
    {r : H →* Module.End F V}

variable [AddCommGroup W] [Module F W] [FiniteDimensional F W] [IsAlgClosed F]
    {ρ : H →* Module.End F W}

theorem lift_on_type
    (hρ : ∀ E, Preserved ρ E → E = ⊥ ∨ E = ⊤)
    (i : W →ₗ[F] V)
    (hr : ∀ k, ∃ b ∈ A, ∀ w, b (i w) = i (ρ k w))
    (L : Module.End F W) :
    ∃ b ∈ A, ∀ w, b (i w) = i (L w) := by
  have hL : L ∈ Submodule.span F (Set.range ρ) := by
    rw [Reduction.Density.image_spanning ρ hρ]
    trivial
  induction hL using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    exact hr g
  | zero => exact ⟨0,A.zero_mem,fun w ↦ (i.map_zero).symm⟩
  | add y z _ _ h g =>
    obtain ⟨Y,hY,hy⟩ := h
    obtain ⟨Z,hZ,hz⟩ := g
    exact ⟨Y+Z,A.add_mem hY hZ,fun w ↦ by rw [LinearMap.add_apply,hy,hz,LinearMap.add_apply,map_add]⟩
  | smul a y _ h =>
    obtain ⟨Y,hY,hy⟩ := h
    exact ⟨a • Y,A.toSubmodule.smul_mem _ hY,fun w ↦ by
      rw [LinearMap.smul_apply,hy,LinearMap.smul_apply,map_smul]⟩

theorem interpolate_on_type
    (hD : Simple A D)
    (hρ : ∀ E, Preserved ρ E → E = ⊥ ∨ E = ⊤)
    (i : W →ₗ[F] V)
    (hr : ∀ k, ∃ b ∈ A, ∀ w, b (i w) = i (ρ k w))
    {x : W} (hx : i x ≠ 0) (hi : i x ∈ D)
    (f : W →ₗ[F] V) (hf : ∀ y, f y ∈ D) :
    ∃ b ∈ A, ∀ w, b (i w) = f w := by
  have h : orbit A (i x) = D := by
    apply (hD.2.2 _ (hD.2.1.orbit_le hi) (orbit_keeps _ _)).resolve_left
    intro e
    have hm := orbit_self A (i x)
    rw [e,Submodule.mem_bot] at hm
    exact hx hm
  let e := Module.finBasis F W
  choose T hT eq using fun j ↦ show ∃ a ∈ A, a (i x) = f (e j) from
    (show f (e j) ∈ orbit A (i x) by rw [h]; exact hf _)
  choose U hU eu using fun j ↦ lift_on_type hρ i hr ((e.coord j).smulRight x)
  refine ⟨∑ j, T j * U j,A.sum_mem (fun j _ ↦ A.mul_mem (hT j) (hU j)),fun w ↦ ?_⟩
  rw [LinearMap.sum_apply]
  simp only [Module.End.mul_apply,eu,LinearMap.smulRight_apply,map_smul,eq]
  have he := congrArg f (e.sum_repr w)
  simp only [map_sum,map_smul] at he
  exact he

end BUFM.Jacquet.Whittaker.AtInfinity
end


end


-- RedIInterpolation
section



/-! # From positive power sums to arbitrary local test functions -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace BUFM.PositiveBG.Rankin
universe u v w

variable {I : Type u} [Fintype I] {J : I → Type v} [∀ i, Fintype (J i)]

/-- Finite interpolation at the distinct roots. Multiplication by the variable
ensures that only positive power sums are used, even in the presence of zero roots. -/
theorem test_functions (a : ∀ i, J i → ℂ) (c : I → ℂ)
    (h : ∀ m : ℕ, 0 < m → ∑ i, c i * ∑ j, a i j ^ m = 0)
    (f : ℂ → ℂ) (hf : f 0 = 0) :
    ∑ i, c i * ∑ j, f (a i j) = 0 := by
  let t := Set.finite_range (fun j : Σ i, J i ↦ a j.1 j.2)
  let s := t.toFinset
  let p := Lagrange.interpolate s id (fun x ↦ f x / x)
  have he (i : I) (j : J i) :
      f (a i j) = ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * a i j ^ (m+1) := by
    have ha : a i j ∈ s := t.mem_toFinset.mpr ⟨⟨i,j⟩, rfl⟩
    have hp : p.eval (a i j) = f (a i j) / a i j :=
      Lagrange.eval_interpolate_at_node (fun x ↦ f x / x) (Set.injOn_id _) ha
    rw [show (∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * a i j ^ (m+1)) =
        p.eval (a i j) * a i j by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
          simp only [pow_succ, mul_assoc], hp]
    by_cases hz : a i j = 0
    · simp [hz, hf]
    · exact (div_mul_cancel₀ _ hz).symm
  have hi (i : I) :
      c i * ∑ j, f (a i j) =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * (c i * ∑ j, a i j ^ (m+1)) := by
    simp_rw [he]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum, mul_left_comm]
  simp_rw [hi]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [← Finset.mul_sum, h _ (Nat.succ_pos _), mul_zero]

end BUFM.PositiveBG.Rankin
end


end


-- RedIEuler
section


/-! # Local Rankin–Selberg factors and real logarithms of Euler products

Real logarithms of norms allow complex coefficients without any choice of
a logarithmic branch. Only the convergence of the original products is needed.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace BUFM.PositiveBG.Rankin
universe u v w

/-- Local unramified Rankin–Selberg factor against the contragredient. -/
def factor {T : Type u} {B : Type v} [Fintype T] [Fintype B]
    (a : T → ℂ) (b : B → ℂ) (x : ℂ) : ℂ :=
  ∏ j, ∏ k, (1 - a j / b k * x)⁻¹

def logNorm (z : ℂ) : ℂ := Real.log ‖z‖

theorem logNorm_prod {T : Type u} (s : Finset T) (a : T → ℂ)
    (hn : ∏ j ∈ s, a j ≠ 0) :
    logNorm (∏ j ∈ s, a j) = ∑ j ∈ s, logNorm (a j) := by
  unfold logNorm
  rw [norm_prod, Real.log_prod _ _ (fun i hi ↦ norm_ne_zero_iff.mpr
    (Finset.prod_ne_zero_iff.mp hn i hi)), Complex.ofReal_sum]

theorem logNorm_sum {V : Type w} (f : V → ℂ) (L : ℂ) (hp : HasProd f L)
    (hn : L ≠ 0) : HasSum (fun v ↦ logNorm (f v)) (logNorm L) := by
  have hf (v : V) : f v ≠ 0 := fun h ↦ hn (hp.unique
    (hasProd_zero_of_exists_eq_zero ⟨v,h⟩))
  have ht : Tendsto (fun s : Finset V ↦ ∏ v ∈ s, f v) atTop (𝓝 L) := hp
  have h := (ht.norm.log (norm_ne_zero_iff.mpr hn)).ofReal
  exact h.congr' (Eventually.of_forall fun s ↦ logNorm_prod s f
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf v))

variable {I : Type u} [Fintype I] {J : I → Type v} [∀ i, Fintype (J i)]
  {B : Type v} [Fintype B]

theorem logNorm_local (a : ∀ i, J i → ℂ) (b : B → ℂ) (x : ℂ) (c : I → ℂ)
    (h : ∀ m : ℕ, 0 < m → ∑ i, c i * ∑ j, a i j ^ m = 0)
    (hn : ∀ i, factor (a i) b x ≠ 0) :
    ∑ i, c i * logNorm (factor (a i) b x) = 0 := by
  let f (z : ℂ) := logNorm (∏ k, (1 - z / b k * x)⁻¹)
  have h0 : f 0 = 0 := by simp [f, logNorm]
  refine Eq.trans (Finset.sum_congr rfl ?_) (test_functions a c h f h0)
  intro i _
  exact congrArg (c i * ·) (logNorm_prod _ _ (hn i))

theorem logNorm_euler {V : Type w} (a : ∀ i, V → J i → ℂ)
    (b : V → B → ℂ) (x : V → ℂ) (L c : I → ℂ)
    (h : ∀ v, ∀ m : ℕ, 0 < m → ∑ i, c i * ∑ j, a i v j ^ m = 0)
    (hp : ∀ i, HasProd (fun v ↦ factor (a i v) (b v) (x v)) (L i))
    (hn : ∀ i, L i ≠ 0) : ∑ i, c i * logNorm (L i) = 0 := by
  have hs : HasSum (fun v ↦ ∑ i, c i * logNorm (factor (a i v) (b v) (x v)))
      (∑ i, c i * logNorm (L i)) :=
    hasSum_sum (f := fun i v ↦ c i * logNorm (factor (a i v) (b v) (x v)))
      (a := fun i ↦ c i * logNorm (L i))
      fun i _ ↦ (logNorm_sum _ _ (hp i) (hn i)).mul_left (c i)
  refine hs.unique (hasSum_zero.congr_fun fun v ↦ logNorm_local
    (fun i ↦ a i v) (b v) (x v) c (h v) ?_)
  exact fun i h0 ↦ hn i ((hp i).unique (hasProd_zero_of_exists_eq_zero ⟨v,h0⟩))

end BUFM.PositiveBG.Rankin
end


end


-- RedIIsolation
section


/-! # Isolating one coefficient at a simple pole -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace BUFM.PositiveBG.Rankin
universe u v w

/-- An incomplete Euler product near 1 from the right.  With the
normalizing factor 1 this expresses regularity with nonzero value.
With the normalizing factor s-1 it expresses a simple pole. -/
def ProductLimit {V : Type w} (F : ℝ → V → ℂ) (D : ℝ → ℂ) : Prop :=
  ∃ (L : ℝ → ℂ) (z : ℂ), z ≠ 0 ∧
    (∀ᶠ s in 𝓝[>] (1:ℝ), HasProd (F s) (L s)) ∧
    Tendsto (fun s ↦ D s * L s) (𝓝[>] (1:ℝ)) (𝓝 z)

def pole (s : ℝ) : ℂ := ↑s - 1

/-- A simple pole excludes a finite limit for the logarithm of the norm. -/
theorem pole_excludes_log_limit {L : ℝ → ℂ} {z b : ℂ} (hz : z ≠ 0)
    (h : Tendsto (fun s ↦ pole s * L s) (𝓝[>] (1:ℝ)) (𝓝 z))
    (k : Tendsto (fun s ↦ logNorm (L s)) (𝓝[>] (1:ℝ)) (𝓝 b)) : False := by
  have hn : Tendsto (fun s ↦ ‖L s‖) (𝓝[>] (1:ℝ)) (𝓝 (Real.exp b.re)) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp k)).congr' ?_
    filter_upwards [h.eventually_ne hz] with s hs
    have hl : L s ≠ 0 := right_ne_zero_of_mul hs
    exact Real.exp_log (norm_pos_iff.mpr hl)
  have hs : Tendsto pole (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have ht : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [pole, id, Complex.ofReal_one, sub_self] using ht.ofReal.sub_const 1
  have he : Tendsto (fun s ↦ ‖pole s * L s‖) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    simp_rw [norm_mul]
    simpa only [norm_zero, zero_mul] using hs.norm.mul hn
  exact (norm_ne_zero_iff.mpr hz) (tendsto_nhds_unique h.norm he)

variable {I : Type u} [Fintype I] {J : I → Type v} [∀ i, Fintype (J i)]
  {V : Type w}

/-- Test a relation by all Euler products against a chosen member. -/
theorem isolate (a : ∀ i, V → J i → ℂ) (x : ℝ → V → ℂ) (c : I → ℂ) (j : I)
    (h : ∀ v, ∀ m : ℕ, 0 < m → ∑ i, c i * ∑ k, a i v k ^ m = 0)
    (e : ∀ i, ProductLimit (fun s v ↦ factor (a i v) (a j v) (x s v))
       (if i = j then pole else 1)) : c j = 0 := by
  choose L z hn hp he using e
  have ht : Tendsto (fun s ↦ pole s * L j s) (𝓝[>] (1:ℝ)) (𝓝 (z j)) := by
    simpa only [if_true] using he j
  have hall : ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ i, L i s ≠ 0 :=
    eventually_all.mpr fun i ↦ ((he i).eventually_ne (hn i)).mono
      fun _ h0 ↦ right_ne_zero_of_mul h0
  have hz : ∀ᶠ s in 𝓝[>] (1:ℝ), ∑ i, c i * logNorm (L i s) = 0 := by
    filter_upwards [hall, eventually_all.mpr hp] with s hs hps
    exact logNorm_euler a (a j) (x s) _ c h hps hs
  let t := Finset.univ.erase j
  have ho : Tendsto (fun s ↦ ∑ i ∈ t, c i * logNorm (L i s)) (𝓝[>] (1:ℝ))
      (𝓝 (∑ i ∈ t, c i * logNorm (z i))) := by
    refine tendsto_finset_sum _ fun i hi ↦ ?_
    have hi' := (Finset.mem_erase.mp hi).1
    have hL : Tendsto (L i) (𝓝[>] (1:ℝ)) (𝓝 (z i)) := by
      simpa only [if_neg hi', Pi.one_apply, one_mul] using he i
    exact (hL.norm.log (norm_ne_zero_iff.mpr (hn i))).ofReal.const_mul _
  by_contra hc
  refine pole_excludes_log_limit (hn j) ht ((ho.neg.div_const (c j)).congr' ?_)
  filter_upwards [hz] with s hs
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hs
  exact (div_eq_iff hc).mpr (by rw [mul_comm]; exact neg_eq_of_add_eq_zero_right hs)

/-- Within the support of the putative linear dependence, choose a member
of maximal growth, so all required products have the permitted orientation. -/
theorem coefficients_zero (a : ∀ i, V → J i → ℂ) (x : ℝ → V → ℂ) (d : I → ℝ)
    (diag : ∀ j, ProductLimit (fun s v ↦ factor (a j v) (a j v) (x s v)) pole)
    (off : ∀ i j, i ≠ j → d i ≤ d j →
      ProductLimit (fun s v ↦ factor (a i v) (a j v) (x s v)) 1)
    (c : I → ℂ) (h : ∀ v, ∀ m : ℕ, 0 < m → ∑ i, c i * ∑ k, a i v k ^ m = 0) :
    ∀ i, c i = 0 := by
  intro j₀
  by_contra hj
  let T := {i // c i ≠ 0}
  have hn : (Finset.univ : Finset T).Nonempty := ⟨⟨j₀,hj⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image _ (fun i : T ↦ d i.val) hn
  apply j.property
  refine isolate (J := fun i : T ↦ J i.val) (fun i ↦ a i.val) x (fun i ↦ c i.val) j ?_ ?_
  · intro v m hm
    let f (i : I) := c i * ∑ k, a i v k ^ m
    let t := Finset.univ.filter fun i ↦ c i ≠ 0
    change ∑ i : {i // c i ≠ 0}, f i.val = 0
    rw [← Finset.sum_subtype t (by simp [t]) f, show ∑ i ∈ t, f i = ∑ i, f i from
      Finset.sum_filter_of_ne fun i _ h0 ↦ left_ne_zero_of_mul h0]
    exact h v m hm
  · intro i
    split
    · next he => subst i; exact diag _
    · next he => exact off _ _ (fun he' ↦ he (Subtype.ext he')) (hj i (Finset.mem_univ _))

end BUFM.PositiveBG.Rankin
end


end


-- RedIRJet
section





set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


structure PositiveJet (f : ℂ → ℂ) (x : ℂ) (m : ℕ) : Prop where
  regular : AnalyticAt ℂ f x
  good : ∀ n ≤ m, 0 ≤ iteratedDeriv n f x

namespace PositiveJet

variable {f g : ℂ → ℂ} {x : ℂ} {m : ℕ}

lemma value (h : PositiveJet f x m) : 0 ≤ f x := by
  simpa only [iteratedDeriv_zero] using h.good 0 (Nat.zero_le _)

lemma zero (hf : AnalyticAt ℂ f x) (h : 0 ≤ f x) : PositiveJet f x 0 :=
  ⟨hf,fun n hn => by rw [Nat.eq_zero_of_le_zero hn,iteratedDeriv_zero];exact h⟩

lemma shorten (h : PositiveJet f x (m+1)) : PositiveJet f x m :=
  ⟨h.regular,fun n hn => h.good n (Nat.le_succ_of_le hn)⟩

lemma derive (h : PositiveJet f x (m+1)) : PositiveJet (deriv f) x m := by
  refine ⟨h.regular.deriv,fun n hn => ?_⟩
  rw [← iteratedDeriv_succ']
  exact h.good _ (Nat.succ_le_succ hn)

lemma congr (h : PositiveJet f x m) (e : f =ᶠ[𝓝 x] g) : PositiveJet g x m :=
  ⟨h.regular.congr e,fun n hn => (e.iteratedDeriv_eq n) ▸ h.good n hn⟩

lemma step (hf : AnalyticAt ℂ f x) (h : 0 ≤ f x) (hd : PositiveJet (deriv f) x m) :
    PositiveJet f x (m+1) := by
  refine ⟨hf,fun n hn => ?_⟩
  cases n with
  | zero => rwa [iteratedDeriv_zero]
  | succ n => rw [iteratedDeriv_succ'];exact hd.good n (Nat.le_of_succ_le_succ hn)

lemma add (hf : PositiveJet f x m) (hg : PositiveJet g x m) : PositiveJet (f+g) x m :=
  ⟨hf.regular.add hg.regular, fun n hn => by
    rw [iteratedDeriv_add hf.regular.contDiffAt hg.regular.contDiffAt]
    exact add_nonneg (hf.good n hn) (hg.good n hn)⟩

lemma mul (hf : PositiveJet f x m) (hg : PositiveJet g x m) : PositiveJet (f*g) x m := by
  induction m generalizing f g with
  | zero => exact zero (hf.regular.mul hg.regular) (mul_nonneg hf.value hg.value)
  | succ m ih =>
    apply step (hf.regular.mul hg.regular) (mul_nonneg hf.value hg.value)
    apply ((ih hf.derive hg.shorten).add (ih hf.shorten hg.derive)).congr
    filter_upwards [hf.regular.eventually_analyticAt,hg.regular.eventually_analyticAt] with y h k
    exact (deriv_mul h.differentiableAt k.differentiableAt).symm

lemma exp_one_le (z : ℂ) (h : 0 ≤ z) : z + 1 ≤ Complex.exp z := by
  have e : z = (z.re:ℂ) := Complex.eq_re_of_ofReal_le h
  rw [e,← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_add]
  exact_mod_cast Real.add_one_le_exp z.re

lemma exp (hf : PositiveJet f x m) : PositiveJet (Complex.exp ∘ f) x m := by
  have h₀ : 0 ≤ (Complex.exp ∘ f) x :=
    (add_nonneg hf.value zero_le_one).trans (exp_one_le _ hf.value)
  induction m with
  | zero => exact zero hf.regular.cexp h₀
  | succ m ih =>
    apply step hf.regular.cexp h₀
    apply ((ih hf.shorten).mul hf.derive).congr
    filter_upwards [hf.regular.eventually_analyticAt] with y hy
    exact (deriv_cexp hy.differentiableAt).symm

lemma sub_const (hf : PositiveJet f x m) {c : ℂ} (h : c ≤ f x) :
    PositiveJet (fun y => f y - c) x m := by
  refine ⟨hf.regular.sub analyticAt_const,fun n hn => ?_⟩
  cases n with
  | zero => rw [iteratedDeriv_zero];exact sub_nonneg.mpr h
  | succ n =>
    rw [iteratedDeriv_succ',funext fun y => deriv_sub_const (f:=f) (x:=y) c,
      ← iteratedDeriv_succ']
    exact hf.good _ hn

lemma exp_sub (hf : PositiveJet f x m) : PositiveJet (Complex.exp ∘ f - f) x m := by
  have h₀ : 0 ≤ (Complex.exp ∘ f - f) x :=
    sub_nonneg.mpr ((le_add_of_nonneg_right zero_le_one).trans (exp_one_le _ hf.value))
  cases m with
  | zero => exact zero (hf.regular.cexp.sub hf.regular) h₀
  | succ m =>
    apply step (hf.regular.cexp.sub hf.regular) h₀
    have he : 1 ≤ (Complex.exp ∘ f) x :=
      (le_add_of_nonneg_left hf.value).trans (exp_one_le _ hf.value)
    apply ((hf.shorten.exp.sub_const he).mul hf.derive).congr
    filter_upwards [hf.regular.eventually_analyticAt] with y hy
    change (Complex.exp (f y) - 1) * deriv f y = deriv (fun z => Complex.exp (f z) - f z) y
    rw [deriv_sub (hy.differentiableAt.cexp) hy.differentiableAt,deriv_cexp hy.differentiableAt,
      sub_mul,one_mul]

end PositiveJet


end BUFM.PositiveBG.Rankin
end

end
