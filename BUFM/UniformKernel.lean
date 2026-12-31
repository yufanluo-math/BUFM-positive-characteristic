module

public import BUFM.RationalTest
public import BUFM.SmallTorsion
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Uniform detection of kernels modulo a single power of p

No compactness, residual irreducibility, finite generation or arithmetic
hypothesis is placed on the group other than the rational p-adic test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace BUFM.Proof
open IsLocalRing Matrix
universe u v
variable {p n : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [CharP (ResidueField A) p]

omit [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem entries_close {B : Type v} [CommRing B] {s : G →* GLn n B} {g : G}
    (hc : ∀ i j, (p:B)^2 ∣ (s g).val i j - (1 : Matrix (Fin n) (Fin n) B) i j) :
    ∃ Y, (s g).val - 1 = (p:B)^2 • Y := by
  choose Y h using hc
  exact ⟨Matrix.of Y, Matrix.ext (fun i j ↦ h i j)⟩

theorem uniform_kernel (hQ : RationalTest G p) (A : Type v)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [CharP (ResidueField A) p] :
    ∃ e : ℕ, 2 ≤ e ∧ ∀ (n : ℕ) (r : G →* GLn n A), AdicContinuous r →
      congruence r (Ideal.span {(p:A)^e}) = r.ker := by
  obtain ⟨e,he,ht⟩ := free_tail (p:A)
  refine ⟨e,he,?_⟩
  intro n r hr
  refine le_antisymm ?_ ?_
  · intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [Units.val_one]
    apply Matrix.ext
    intro i j
    let d := (r g).val i j - (1 : Matrix (Fin n) (Fin n) A) i j
    have hall (k l : Fin n) : (p:A)^e ∣ ((r g).val k l - (1 : Matrix (Fin n) (Fin n) A) k l) :=
      Ideal.mem_span_singleton.mp (mem_congruence.mp hg k l)
    apply sub_eq_zero.mp
    by_contra hn
    obtain ⟨I,hI,hd⟩ := separating_quotient (ht d (hall i j) hn)
    let B := A ⧸ I
    let q := Ideal.Quotient.mk I
    have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hI
    have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    have := IsLocalRing.of_surjective' q hq
    have := IsLocalHom.of_surjective q hq
    have := quot_complete q hq
    have := Finite.of_surjective _ (surj_residue q hq)
    have := charP_of_injective_ringHom (ResidueField.map q).injective p
    change Detects (q p) (q d) at hd
    rw [map_natCast] at hd
    let s := change q r
    have hs : AdicContinuous s := change_continuous hr (IsLocalRing.map_maximalIdeal_le q)
    obtain ⟨m,f,hf⟩ := padic_matrices hd
    have hfin := finite_via_blocks f hQ hf (hd.radical (p_mem B)) s hs
    have : Finite s.range := hfin.to_subtype
    have hord : IsOfFinOrder (s g).val := by
      obtain ⟨a,ha,hpow⟩ := (isOfFinOrder_of_finite (s.rangeRestrict g)).exists_pow_eq_one
      apply isOfFinOrder_iff_pow_eq_one.mpr
      refine ⟨a,ha,?_⟩
      have heq : (s g)^a = 1 := congrArg Subtype.val hpow
      exact congrArg Units.val heq
    have heq : (s g).val = 1 := by
      apply torsion_free hd.regular (entries_close ?_) hord
      intro k l
      have hclose := map_dvd q ((pow_dvd_pow (p:A) he).trans (hall k l))
      rw [map_pow,map_natCast,map_sub] at hclose
      have ho : q ((1 : Matrix (Fin n) (Fin n) A) k l) =
          (1 : Matrix (Fin n) (Fin n) B) k l :=
        congrArg (fun X : GLn n B ↦ X.val k l)
          (map_one (GeneralLinearGroup.map q (n:=Fin n)))
      rw [ho] at hclose
      exact hclose
    have hone : s g = 1 := Units.ext heq
    exact hd.ne (by unfold d; rw [map_sub, sub_eq_zero]; exact (change_one (ρ:=r) q g).mp hone i j)
  · intro g hg
    apply mem_congruence.mpr
    rw [MonoidHom.mem_ker] at hg
    simp [hg]

theorem finite_map {G H L : Type*} [Group G] [Group H] [Group L]
    (f : H →* L) (r : G →* H)
    (hk : (f.comp r).ker = r.ker) (hf : (Set.range (f.comp r)).Finite) :
    (Set.range r).Finite := by
  change (Set.range (f ∘ r)).Finite at hf
  rw [Set.range_comp] at hf
  apply hf.of_finite_image
  rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩ he
  have hi : g⁻¹*h ∈ (f.comp r).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
    exact he
  rw [hk,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hi
  exact hi

end BUFM.Proof
end
