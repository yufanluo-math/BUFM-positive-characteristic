module

public import BUFM.Statements
public import BUFM.FreeOrder
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Tactic.Convert

@[expose] public section
/-! # Congruence subgroups and passage to complete local quotients -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace BUFM.Proof
open IsLocalRing Matrix Filter Topology
universe u v w

abbrev GLn (n : ℕ) (A : Type v) [CommRing A] := Matrix.GeneralLinearGroup (Fin n) A

variable {G : Type u} [Group G] {A : Type v} [CommRing A]
    {B : Type w} [CommRing B] {n p : ℕ} {ρ : G →* GLn n A}

/-- The inverse images of the congruence neighbourhoods at the identity are open. -/
def AdicContinuous [IsLocalRing A] [TopologicalSpace G] (ρ : G →* GLn n A) : Prop :=
  ∀ a : ℕ, IsOpen {g | ∀ i j : Fin n,
    (ρ g).val i j - (1 : Matrix (Fin n) (Fin n) A) i j ∈ maximalIdeal A ^ a}

def change (f : A →+* B) (ρ : G →* GLn n A) : G →* GLn n B :=
  (GeneralLinearGroup.map f).comp ρ

theorem change_entry (f : A →+* B) (g : G) (i j : Fin n) :
    (change f ρ g).val i j = f ((ρ g).val i j) := rfl

theorem change_one (f : A →+* B) (g : G) :
    change f ρ g = 1 ↔ ∀ i j, f ((ρ g).val i j) = f ((1 : Matrix (Fin n) (Fin n) A) i j) := by
  have he : (GeneralLinearGroup.map (n := Fin n) f) 1 = 1 := map_one _
  rw [← he]
  exact ⟨fun h i j ↦ congrArg (fun x ↦ x.val i j) h,
    fun h ↦ Units.ext (Matrix.ext h)⟩

def congruence (ρ : G →* GLn n A) (I : Ideal A) := (change (Ideal.Quotient.mk I) ρ).ker

theorem mem_congruence {I : Ideal A} {g : G} :
    g ∈ congruence ρ I ↔ ∀ i j, (ρ g).val i j - (1 : Matrix (Fin n) (Fin n) A) i j ∈ I := by
  rw [congruence,MonoidHom.mem_ker,change_one]
  simp only [Ideal.Quotient.eq]

theorem congruence_mono {I J : Ideal A} (h : I ≤ J) : congruence ρ I ≤ congruence ρ J :=
  fun _ hg ↦ mem_congruence.mpr fun i j ↦ h (mem_congruence.mp hg i j)

variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing A] [IsLocalRing B]

omit [IsTopologicalGroup G] in
theorem open_level (hρ : AdicContinuous ρ) (a : ℕ) :
    IsOpen (congruence ρ (maximalIdeal A ^ a) : Set G) := by
  convert hρ a using 1
  ext g
  exact mem_congruence

theorem change_continuous (hρ : AdicContinuous ρ) {f : A →+* B}
    (hf : Ideal.map f (maximalIdeal A) ≤ maximalIdeal B) : AdicContinuous (change f ρ) := by
  intro a
  have h : congruence ρ (maximalIdeal A ^ a) ≤ congruence (change f ρ) (maximalIdeal B ^ a) := by
    intro g hg
    refine mem_congruence.mpr fun i j ↦ ?_
    have ha : Ideal.map f (maximalIdeal A ^ a) ≤ maximalIdeal B ^ a := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf _
    have hs := ha (Ideal.mem_map_of_mem f (mem_congruence.mp hg i j))
    rw [map_sub,← change_entry] at hs
    have he : f ((1 : Matrix (Fin n) (Fin n) A) i j) = (1 : Matrix (Fin n) (Fin n) B) i j :=
      congrArg (fun x ↦ x.val i j) (map_one (GeneralLinearGroup.map f (n := Fin n)))
    rwa [he] at hs
  have ho := Subgroup.isOpen_mono h (open_level hρ a)
  convert ho using 1
  ext g
  exact mem_congruence.symm

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The analytic and congruence formulations agree, including when the
coefficient ring has zero divisors. -/
theorem adic_iff (r : H →* GLn n A) :
    letI := (maximalIdeal A).adicTopology
    Continuous r ↔ AdicContinuous r := by
  let := (maximalIdeal A).adicTopology
  have := (maximalIdeal A).nonarchimedean
  constructor
  · intro hr a
    have he := (isAdic_iff.mp (show IsAdic (maximalIdeal A) from rfl)).1 a
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    exact he.preimage (((Units.continuous_val.comp hr).matrix_elem i j).sub
      (continuous_const (y:=(1 : Matrix (Fin n) (Fin n) A) i j)))
  intro hr
  let f := (Units.coeHom (Matrix (Fin n) (Fin n) A)).comp r
  have hf : Continuous f := by
    apply continuous_of_continuousAt_one
    change Tendsto (fun x ↦ (r x).val) (𝓝 1) (𝓝 (r 1).val)
    rw [map_one,Units.val_one]
    refine tendsto_pi_nhds.mpr (fun i ↦ tendsto_pi_nhds.mpr (fun j ↦ ?_))
    apply ((maximalIdeal A).hasBasis_nhds_adic _).tendsto_right_iff.mpr
    intro a _
    have he : (1 : H) ∈ {x | ∀ i j, (r x).val i j -
        (1 : Matrix (Fin n) (Fin n) A) i j ∈ maximalIdeal A ^ a} := by
      simp
    apply mem_of_superset ((hr a).mem_nhds he)
    intro x hx
    exact ⟨_,hx i j,add_sub_cancel _ _⟩
  refine Units.continuous_iff.mpr ⟨hf,?_⟩
  simpa only [f,Function.comp_def,MonoidHom.comp_apply,Units.coeHom_apply,map_inv]
    using (hf.comp (continuous_inv : Continuous (fun x : H ↦ x⁻¹)))

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

theorem surj_residue (q : R →+* S) [IsLocalHom q] (hq : Function.Surjective q) :
    Function.Surjective (ResidueField.map q) := by
  intro a
  obtain ⟨b,rfl⟩ := residue_surjective a
  obtain ⟨c,rfl⟩ := hq b
  exact ⟨residue _ c,ResidueField.map_residue q c⟩

/-- Completeness descends along a surjection of Noetherian local rings. -/
theorem quot_complete [IsNoetherianRing R] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal R) R] (q : R →+* S) (hq : Function.Surjective q) :
    IsAdicComplete (maximalIdeal S) S := by
  let := q.toAlgebra
  have hi : maximalIdeal S = (maximalIdeal R).map (algebraMap R S) :=
    (IsLocalRing.map_maximalIdeal_of_surjective q hq).symm
  have : IsPrecomplete (maximalIdeal R) S := by
    apply (AdicCompletion.of_surjective_iff ..).mp
    intro y
    let f := (Algebra.ofId R S).toLinearMap
    obtain ⟨z,rfl⟩ := AdicCompletion.map_surjective (maximalIdeal R)
      (f := f) (show Function.Surjective f from hq) y
    obtain ⟨x,rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R z
    exact ⟨f x, (AdicCompletion.map_of _ _ _).symm⟩
  have : IsPrecomplete (maximalIdeal S) S := by
    rw [hi, IsPrecomplete.map_algebraMap_iff]
    infer_instance
  exact ⟨⟩

end BUFM.Proof
end
