import CoreBatch00498
import BUFM.LocalAlphabet
import Mathlib.Topology.Algebra.Module.FiniteDimension


-- Positive.AFiniteFieldOfDefinitionForEachLocalCharacter
section




/-! # A finite coefficient field for a character of a finitely generated profinite group -/
noncomputable section
namespace BUFM.Periods.LocalComparison.PeriodEquation
open Matrix Module Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 420000
variable {k : Type w} [NontriviallyNormedField k] [CompleteSpace k]
    {F H Y : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [Algebra k F] [T2Space F] [Group H] [TopologicalSpace H]
    {l : Y → H} {χ : H →* Fˣ}

theorem intermediate_closed (i : Continuous (algebraMap k F))
    (U : IntermediateField k F) [FiniteDimensional k U] : IsClosed (U : Set F) := by
  letI := continuousSMul_of_algebraMap k F i
  letI : FiniteDimensional k U.toSubalgebra.toSubmodule := inferInstanceAs (FiniteDimensional k U)
  exact U.toSubalgebra.toSubmodule.closed_of_finiteDimensional

theorem finiteLine.generated [Finite Y] (d : Marked.Generates l)
    (i : Continuous (algebraMap k F)) (h : Continuous (values χ))
    (h₀ : ∀ x : F, IsIntegral k x) : finiteLine k χ := by
  let S := Set.range fun y ↦ (χ (l y)).val
  haveI : Finite S := Set.finite_range _
  let U := IntermediateField.adjoin k S
  letI : FiniteDimensional k U := IntermediateField.finiteDimensional_adjoin (fun x _ ↦ h₀ x)
  let G : Subgroup H :=
    { carrier := {g | (χ g).val ∈ U}
      one_mem' := by simp [U.one_mem]
      mul_mem' := fun {a b} ha hb ↦ by
        change (χ (a*b)).val ∈ U
        rw [map_mul,Units.val_mul]
        exact U.mul_mem ha hb
      inv_mem' := fun {a} ha ↦ by
        change (χ a⁻¹).val ∈ U
        rw [map_inv,Units.val_inv_eq_inv_val]
        exact U.inv_mem ha }
  have e : Subgroup.closure (Set.range l) ≤ G :=
    (Subgroup.closure_le G).mpr (by
      rintro _ ⟨y,rfl⟩
      exact IntermediateField.subset_adjoin k S ⟨y,rfl⟩)
  have hc : IsClosed (G : Set H) := (intermediate_closed i U).preimage h
  exact ⟨h,U,inferInstance,fun x ↦ closure_minimal (show (Subgroup.closure (Set.range l) : Set H) ⊆
    (G : Set H) from e) hc (d x)⟩

end BUFM.Periods.LocalComparison.PeriodEquation

end
end


-- Positive.FindingAPeriodDetectedByEachRowOfTheInverse
section


/-! # Finding a homogeneous period detected by a specified row of the inverse matrix -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}


namespace Completed
variable {D : Completed.{u,0} H F} {s : H →* Matrix (Fin n) (Fin n) F}


theorem hit_row {C : Type v} [Field C] (X : GL (Fin n) C) (i : Fin n)
    {U : Type w} (A : ℕ → Set U) (f : ℕ → U → Fin n → C)
    (hf : Submodule.span C (⋃ j, f j '' A j) = ⊤) :
    ∃ j, ∃ x ∈ A j, (X.inv *ᵥ f j x) i ≠ 0 := by
  by_contra! h
  let L := (LinearMap.proj i).comp X.inv.mulVecLin
  have hl : L = 0 := by
    apply LinearMap.ext_on hf
    intro y hy
    obtain ⟨j,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    exact h j x hx
  let v : Fin n → C := fun _ ↦ 1
  have he := LinearMap.congr_fun hl (X.val *ᵥ v)
  change (X.inv *ᵥ X.val *ᵥ v) i = 0 at he
  rw [mulVec_mulVec,X.inv_val,one_mulVec] at he
  exact one_ne_zero he

def homogeneous (D : Completed.{u,0} H F) (s : H →* Matrix (Fin n) (Fin n) F)
    (j : ℤ) (x : Fin n → D.C) :=
  ∀ᶠ g in 𝓝 (1 : H), D.i.mapMatrix (s g) *ᵥ (D.action g ∘ x) = D.factor g j • x

end Completed
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.EveryPrescribedWeightOccursInASpanningFamily
section


/-! # Occurrence of every prescribed weight in a spanning family of homogeneous periods -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}


namespace Completed
variable {D : Completed.{u,0} H F} {s : H →* Matrix (Fin n) (Fin n) F}


theorem occurs (hv : D.separates)
    {w : ℤ → ℕ} (ht : D.onSpace s w)
    {U : Type v} (A : ℕ → Set U) (f : ℕ → U → Fin n → D.C)
    (hf : Submodule.span D.C (⋃ j, f j '' A j) = ⊤)
    (he : ∀ j, ∀ x ∈ A j, D.homogeneous s j (f j x))
    {j : ℕ} (hj : w j ≠ 0) : ∃ x ∈ A j, f j x ≠ 0 := by
  obtain ⟨a,rfl,X,hX⟩ := ht
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have hij : a i = j := by
    by_contra hn
    exact hi (if_neg hn)
  obtain ⟨k,x,hx,hk⟩ := hit_row X i A f hf
  have hik : a i = (k : ℤ) := by
    apply hv _ _ _ hk
    filter_upwards [hX,he k x hx] with g hg h
    exact one_column X (D.i.mapMatrix (s g)) (D.action g)
      (fun j ↦ D.factor g (a j)) (D.factor g k) (f k x) hg h i
  have hkj : k = j := Int.ofNat_inj.mp (hik.symm.trans hij)
  subst k
  refine ⟨x,hx,fun hz ↦ hk ?_⟩
  rw [hz,mulVec_zero,Pi.zero_apply]

end Completed
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.NoHomogeneousPeriodOutsideThePrescribedWeights
section


/-! # Homogeneous vectors can occur only at the specified weights -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}


namespace Completed
variable (D : Completed.{u,0} H F)


variable {D} {s : H →* Matrix (Fin n) (Fin n) F}

theorem absence (hv : D.separates)
    {w : ℤ → ℕ} (ht : D.onSpace s w) {j : ℤ} (hj : w j = 0)
    {x : Fin n → D.C} (hx : D.homogeneous s j x) : x = 0 := by
  obtain ⟨a,rfl,X,hX⟩ := ht
  have hz : X.inv *ᵥ x = 0 := by
    funext i
    change (X.inv *ᵥ x) i = 0
    by_contra hi
    have hij : a i = j := by
      apply hv _ _ _ hi
      filter_upwards [hX,hx] with g hg he
      exact one_column X (D.i.mapMatrix (s g)) (D.action g)
        (fun k ↦ D.factor g (a k)) (D.factor g j) x hg he i
    have ht : (if a i = j then 1 else 0 : ℕ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hj i (Finset.mem_univ _)
    simp [hij] at ht
  have he := congrArg (X.val.mulVec) hz
  rwa [mulVec_mulVec,X.val_inv,one_mulVec,mulVec_zero] at he

end Completed
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.SimultaneousTransportOfSemistablePeriodEquations
section


/-! # Simultaneous transport of all three semistable period equations -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}


namespace Semistable
variable {H G I H' G' I' : Type u}
    [Group H] [Group G] [Group I] [Group H'] [Group G'] [Group I']
    [TopologicalSpace H] [TopologicalSpace H']
    {l : I →* H} {j : I →* G} {g : G}
    {l' : I' →* H'} {j' : I' →* G'} {g' : G'}
    {D : Semistable.{u,v} H G F} {D' : Semistable.{u,w} H' G' F}
    {s : H →* Matrix (Fin n) (Fin n) F} {ρ : G →* Matrix (Fin n) (Fin n) F}

theorem onSpace.pull (e : D.onSpace l j g s ρ) (f : D.R →+* D'.R)
    (h : f.comp D.i = D'.i)
    (a : H' →* H) (b : G' →* G) (c : I' → I)
    (ha : Continuous a) (hl : ∀ t, a (l' t) = l (c t))
    (hj : ∀ t, b (j' t) = j (c t))
    (hg : b g' = g) (hd : a (D'.lift g') = D.lift g)
    (hc : ∀ x, f.comp (D.action (a x)) = (D'.action x).comp f)
    (hf : f.comp (D.frobenius g) = (D'.frobenius g').comp f) :
    D'.onSpace l' j' g' (s.comp a) (ρ.comp b) := by
  obtain ⟨X,ho,hi,hp⟩ := e
  refine ⟨GeneralLinearGroup.map f X, ?_, fun t ↦ ?_, ?_⟩
  · have ht : Tendsto a (𝓝 (1 : H')) (𝓝 (1 : H)) := by
      simpa only [map_one] using ha.tendsto (1 : H')
    filter_upwards [ht.eventually ho] with x hx
    exact hx.transport_one h (hc x)
  · have k := hc (l' t)
    rw [hl] at k
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hl, hj]
    exact comparison.transport_action _ (hi (c t)) h k
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hg, hd]
  exact comparison.transport_action _ hp h hf

end Semistable
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.ComposingTwoSimultaneousPeriodMatrixEquations
section


/-! # Composition of period equations over the same coefficient field -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}



theorem comparison.product {i : F →+* R} {U T : R →+* R}
    {P Q A B : Matrix (Fin n) (Fin n) F} {X : GL (Fin n) R}
    (h : comparison i T P (i.mapMatrix A) X)
    (k : comparison i U Q (i.mapMatrix B) X) (c : T.comp i = i) :
    comparison i (T.comp U) (P*Q) (i.mapMatrix (A*B)) X := by
  have ht (M : Matrix (Fin n) (Fin n) F) : T.mapMatrix (i.mapMatrix M) = i.mapMatrix M := by
    rw [← RingHom.comp_apply,RingHom.mapMatrix_comp,c]
  have hk := congrArg T.mapMatrix k
  rw [map_mul,map_mul,ht,ht] at hk
  unfold comparison at *
  rw [map_mul,← RingHom.mapMatrix_comp,RingHom.comp_apply,mul_assoc,hk,
    ← mul_assoc,h,mul_assoc,map_mul]

end PeriodEquation
end BUFM.Periods.LocalComparison

end
end
