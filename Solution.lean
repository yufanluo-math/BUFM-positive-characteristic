module

public import BUFM

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace BUFM
open IsLocalRing Matrix Proof
universe u v

/-- For a fixed ring, reduction modulo a single power of p detects the
kernel of every representation of every rank. No compactness condition
on the topological group is needed. -/
theorem uniform_kernel {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hQ : RationalTest G p) (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [CharP (ResidueField A) p] :
    letI := (maximalIdeal A).adicTopology
    ∃ a : ℕ, 2 ≤ a ∧ ∀ (n : ℕ) (ρ : G →* GL (Fin n) A), Continuous ρ →
      ((GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(p:A)^a}))).comp ρ).ker = ρ.ker := by
  obtain ⟨a, ha, h⟩ := Proof.uniform_kernel hQ A
  exact ⟨a, ha, fun n r hr ↦ h n r ((Proof.adic_iff r).mp hr)⟩

/-- Assuming the positive-characteristic result and the rational p-adic
case, Boston's conjecture follows in every characteristic. -/
theorem of_tests (hP : PositiveCase.{u,v}) (hQ : RationalCase.{u}) : Boston.{u,v} := by
  intro K _ _ p _ S hS ha A _ _ _ _ _ _ n hn r hr
  have h := (Proof.adic_iff r).mp hr
  obtain ⟨e,he,hk⟩ := Proof.uniform_kernel (hQ K p S hS ha) A
  let I := Ideal.span {(p:A)^e}
  have hp : (p:A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hi : I ≠ ⊤ := by
    apply ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.pow_mem_of_mem _ hp _ (by omega)
  let B := A ⧸ I
  let q := Ideal.Quotient.mk I
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hi
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective' q hq
  have := IsLocalHom.of_surjective q hq
  have := quot_complete q hq
  have := Finite.of_surjective _ (surj_residue q hq)
  have := charP_of_injective_ringHom (ResidueField.map q).injective p
  have hc : ringChar B ≠ 0 := by
    have hd : ringChar B ∣ p^e := by
      apply ringChar.dvd
      rw [← map_natCast q,Nat.cast_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hd
  have ht := change_continuous h (IsLocalRing.map_maximalIdeal_le q)
  have hf := hP K p S hS ha B hc n hn (change q r) ((Proof.adic_iff _).mpr ht)
  exact finite_map (GeneralLinearGroup.map q) r (hk n r h) hf

end BUFM
end
