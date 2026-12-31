import CoreBatch00497
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Matrix.Composition

/-! # Restriction of scalars on a possibly nonreduced finite free order -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace BUFM.Full
open IsLocalRing Matrix Topology Filter
universe u v
variable {p n m : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    {R : Type v} [CommRing R]

/-- The rational p-adic test. Only representations with values in Q_p are needed. -/
def RationalTest (G : Type u) [Group G] [TopologicalSpace G] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r : G →* GL ι ℚ_[p]),
    Continuous r → (Set.range r).Finite

variable (f : R →+* Matrix (Fin m) (Fin m) ℤ_[p])
abbrev Grid (n m : ℕ) := Fin n × Fin m

def blocks (n : ℕ) :
    Matrix (Fin n) (Fin n) R →+* Matrix (Grid n m) (Grid n m) ℚ_[p] :=
  PadicInt.Coe.ringHom.mapMatrix.comp
    ((Matrix.compRingEquiv (Fin n) (Fin m) ℤ_[p]).toRingHom.comp f.mapMatrix)

theorem blocks_entry (X : Matrix (Fin n) (Fin n) R) (i j : Grid n m) :
    blocks f n X i j = (f (X i.1 j.1) i.2 j.2 : ℚ_[p]) := rfl

theorem blocks_injective (hf : Function.Injective f) :
    Function.Injective (blocks f n) := by
  intro X Y e
  ext i j
  apply hf
  ext k l
  exact Subtype.ext (congrArg (fun Z : Matrix (Grid n m) (Grid n m) ℚ_[p] ↦ Z (i,k) (j,l)) e)

theorem bound {x : R} {k : ℕ} (hx : (p:R)^k ∣ x) (i j : Fin m) :
    ‖(f x i j : ℚ_[p])‖ ≤ ((p:ℝ)⁻¹)^k := by
  rw [← PadicInt.norm_def, inv_pow, ← zpow_natCast, ← zpow_neg,
    PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  obtain ⟨y,rfl⟩ := hx
  rw [map_mul,map_pow,map_natCast,
    show (p:Matrix (Fin m) (Fin m) ℤ_[p])^k = ↑(p^k : ℕ) from (Nat.cast_pow p k).symm,
    ← nsmul_eq_mul,
    Matrix.smul_apply,← Nat.cast_smul_eq_nsmul ℤ_[p],Nat.cast_pow,smul_eq_mul]
  exact dvd_mul_right _ _

variable [IsTopologicalGroup G] [IsLocalRing R] [IsNoetherianRing R]
theorem finite_via_blocks (hQ : RationalTest G p)
    (hf : Function.Injective f) (h : maximalIdeal R ≤ (Ideal.span {(p:R)}).radical)
    (r : G →* GLn n R) (hr : AdicContinuous r) : (Set.range r).Finite := by
  obtain ⟨a,ha⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  let F := Units.map (blocks f n).toMonoidHom
  let s := F.comp r
  have hs : Continuous ((Units.coeHom _).comp s) := by
    apply continuous_of_continuousAt_one
    change Tendsto (fun x ↦ (s x).val) (𝓝 1) (𝓝 (s 1).val)
    rw [map_one,Units.val_one]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hlt : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε hlt
    have e : (1:G) ∈ {g | ∀ i j, (r g).val i j -
        (1 : Matrix (Fin n) (Fin n) R) i j ∈ maximalIdeal R ^ (a*k)} := by simp
    filter_upwards [(hr _).mem_nhds e] with g hg
    have hd : (p:R)^k ∣ ((r g).val i.1 j.1 - (1 : Matrix (Fin n) (Fin n) R) i.1 j.1) := by
      apply Ideal.mem_span_singleton.mp
      rw [← Ideal.span_singleton_pow]
      apply Ideal.pow_right_mono ha k
      rw [← pow_mul]
      exact hg _ _
    rw [dist_eq_norm]
    change ‖blocks f n (r g).val i j - (1 : Matrix (Grid n m) (Grid n m) ℚ_[p]) i j‖ < ε
    rw [← map_one (blocks f n), ← Matrix.sub_apply, ← map_sub, blocks_entry, Matrix.sub_apply]
    exact lt_of_le_of_lt (bound f hd _ _) hk
  have hs' : Continuous s := by
    refine Units.continuous_iff.mpr ⟨hs, ?_⟩
    simpa only [Function.comp_def,MonoidHom.comp_apply,Units.coeHom_apply,map_inv]
      using (hs.comp (continuous_inv : Continuous (fun x : G ↦ x⁻¹)))
  have hfin : (Set.range (F ∘ r)).Finite := hQ _ s hs'
  rw [Set.range_comp] at hfin
  have hi : Function.Injective F := Units.map_injective (blocks_injective f hf)
  exact hfin.of_finite_image hi.injOn

end BUFM.Full
end

