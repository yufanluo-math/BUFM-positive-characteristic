import TameReduction
import ResidueGenerator




/-! # Inertia, one Frobenius and integral values -/
noncomputable section
namespace BUFM.PositiveBG.TameTower
open IsLocalRing Primes Tame Topology
open PlaceRing.DirectArtin.AlgebraicUnits TameGeometry.MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
open scoped Classical
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]

abbrev inertia (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] : Subgroup (LocalGroup R) := (rho (R:=R)).ker

theorem compact_inertia : CompactSpace (inertia R) := by
  apply isCompact_iff_compactSpace.mp
  show IsCompact (rho (R:=R) ⁻¹' {1})
  exact (isClosed_singleton.preimage (continuous_rho (R:=R))).isCompact

/-- Inertia and one arithmetic Frobenius detect base elements. -/
theorem fixed_by_two {φ : LocalGroup R} (hφ : ResiduePower R φ (Nat.card (ResidueField R)))
    (z : ValRing R) (hi : ∀ g : inertia R, integralAction g.val z = z)
    (hp : integralAction φ z = z) : ∃ a : R, algebraMap R (ValRing R) a = z := by
  let S : Subgroup (LocalGroup R) :=
    { carrier := {g | integralAction g z = z}
      one_mem' := rfl
      mul_mem' := by
        intro g h hg hh
        change integralAction g (integralAction h z) = _
        rw [show integralAction h z = z from hh];exact hg
      inv_mem' := by
        intro g hg
        apply Subtype.ext
        change g.symm (z.val) = z.val
        exact (g.symm_apply_eq).mpr (congrArg Subtype.val (show integralAction g z = z from hg)).symm }
  have hs : IsClosed (S : Set (LocalGroup R)) := ((localAction R).lc z).isClosed_fiber z
  have hc : IsClosed (S.map rho : Set (kGal R)) := (hs.isCompact.image continuous_rho).isClosed
  have hd := frobenius_dense ((residue_test _ _).mp hφ)
  have ht : Subgroup.zpowers (rho φ) ≤ S.map rho :=
    Subgroup.zpowers_le.mpr ⟨φ,hp,rfl⟩
  apply local_fixed
  intro g
  obtain ⟨t,hS,he⟩ := (show rho g ∈ S.map rho from closure_minimal ht hc (hd (rho g)))
  have hk : t⁻¹ * g ∈ inertia R := by
    change rho _ = 1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  have hm := S.mul_mem hS (show t⁻¹ * g ∈ S from hi ⟨_,hk⟩)
  rw [mul_inv_cancel_left] at hm
  exact hm

/-- The elementary prime-to-residue root law, instantiated by
    LocalCrystal.local_power_on_roots in the joint entry. -/
def RootLaw (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] (ℓ : ℕ) : Prop :=
  ∀ {τ : LocalGroup R} {q n : ℕ}, ResiduePower R τ q → 0 < n → ¬ ℓ ∣ n →
    ∀ {x : Coefficient.Closure R}, x ^ n = 1 → τ x = x ^ q

abbrev base (R : Type u) [CommRing R] [IsDomain R] := algebraMap R (Coefficient.Closure R)

variable {n : ℕ} {x : Coefficient.Closure R} {a : R}

section
omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] [CharZero R] [Finite (ResidueField R)]
theorem base_fixed (g : LocalGroup R) (a : R) : g (base R a) = base R a :=
  (g.restrictScalars R).commutes a

theorem root_nonzero (ha : a ≠ 0) (hn : 0 < n) (hx : x^n = base R a) : x ≠ 0 := by
  intro h
  rw [h,zero_pow hn.ne'] at hx
  exact ha (Coefficient.closure_injective R (hx.symm.trans (map_zero _).symm))

theorem ratio_root (ha : a ≠ 0) (_hn : 0 < n) (hx : x^n = base R a) (g : LocalGroup R) :
    (g x / x)^n = 1 := by
  rw [div_pow,← map_pow,hx,base_fixed,div_self]
  exact fun he ↦ ha (Coefficient.closure_injective R (he.trans (map_zero _).symm))

end

omit [IsAdicComplete (maximalIdeal R) R] [CharZero R] in
theorem qdata (ℓ : ℕ) [Fact ℓ.Prime] [CharP (ResidueField R) ℓ] :
    1 < Nat.card (ResidueField R) ∧ ℓ ∣ Nat.card (ResidueField R) ∧
    ¬ ℓ ∣ Nat.card (ResidueField R) - 1 := by
  letI := Fintype.ofFinite (ResidueField R)
  rw [Nat.card_eq_fintype_card]
  obtain ⟨d,hp,he⟩ := FiniteField.card (ResidueField R) ℓ
  have hd : ℓ ∣ Fintype.card (ResidueField R) := he.symm ▸ dvd_pow_self ℓ d.prop.ne'
  refine ⟨Fintype.one_lt_card,hd,?_⟩
  intro h
  have hx := Nat.dvd_sub hd h
  rw [Nat.sub_sub_self Fintype.card_pos] at hx
  exact hp.not_dvd_one hx

open IsDiscreteValuationRing
omit [CharZero R] [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R] in
theorem power_dvd (hp : Irreducible a) {b : R} {t d : ℕ} (ht : 0 < t)
    (h : b ^ (n*t) = a ^ (d*t)) : n ∣ d := by
  have h₀ : b ≠ 0 ∨ n = 0 := by
    by_cases hn : n = 0
    · exact .inr hn
    refine .inl fun e ↦ ?_
    rw [e,zero_pow (mul_ne_zero hn ht.ne')] at h
    exact pow_ne_zero _ hp.ne_zero h.symm
  rcases h₀ with hb|rfl
  · obtain ⟨r,u,hu⟩ := eq_unit_mul_pow_irreducible hb hp
    have he := congrArg (addVal R) h
    rw [addVal_pow,addVal_pow,addVal_def b u hp r hu,addVal_uniformizer hp,
      nsmul_eq_mul,nsmul_eq_mul,mul_one,← Nat.cast_mul] at he
    have hj : n * t * r = d * t := by exact_mod_cast he
    rw [mul_right_comm] at hj
    exact ⟨r,(Nat.eq_of_mul_eq_mul_right ht hj).symm⟩
  · rw [zero_mul,pow_zero] at h
    have he := congrArg (addVal R) h
    rw [addVal_one,addVal_pow,addVal_uniformizer hp,nsmul_eq_mul,mul_one] at he
    have hz : d*t = 0 := by exact_mod_cast he.symm
    rw [(Nat.mul_eq_zero.mp hz).resolve_right ht.ne']

end BUFM.PositiveBG.TameTower
end
