import PanelMagnitudeTopology
import CoreBatch10004
import CoreBatch00744


-- FixedUniformizer
section


/-! # An invariant uniformizer from two traces, including residue characteristic two -/

noncomputable section
namespace BUFM.Control.Panel.Place.Valuation
open Matrix Filter Topology
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 460000
set_option linter.unusedSectionVars false
variable {P : Place.{u}} (d : P.Valuation)

/-- The automorphism preserves integral elements and acts nontrivially on the residue field. -/
structure ResidueAction (P : Place.{u}) where
  τ : P.F ≃+* P.F
  twice : Function.Involutive τ
  stable : ∀ x, x ∈ P.O → τ x ∈ P.O
  moves : ∃ a ∈ P.O, ∃ y ∈ P.O, (a - τ a)*y = 1

namespace ResidueAction
variable (T : ResidueAction P)

theorem preserves (x : P.F) : T.τ x ∈ P.O ↔ x ∈ P.O :=
  ⟨fun h ↦ (T.twice x) ▸ T.stable _ h,T.stable x⟩

theorem unit (x : P.F) : d.gauge x < 1 ↔ x = 0 ∨ x⁻¹ ∉ P.O := by
  by_cases hx : x = 0
  · simp [hx,d.gauge_eq_zero]
  rw [or_iff_right hx,← d.unit_ball,d.gauge_inv,not_le,one_lt_inv₀ (d.gauge_pos hx)]

theorem pi_bound : d.gauge (T.τ P.π) ≤ (size P)⁻¹ := by
  have hn : T.τ P.π ≠ 0 := (map_ne_zero_iff T.τ T.τ.injective).mpr P.nonzero
  have h : d.gauge (T.τ P.π) < 1 := by
    rw [unit,← map_inv₀,T.preserves]
    exact .inr (((unit d _).mp d.contracts_pi).resolve_left P.nonzero)
  obtain ⟨m,hm⟩ := d.discrete _ hn
  rw [hm,zpow_lt_one_iff_right₀ (large P)] at h
  rw [hm,← zpow_neg_one]
  exact zpow_le_zpow_right₀ (large P).le (by omega)

theorem gauge_of_unit {x y : P.F} (hx : x ∈ P.O) (hy : y ∈ P.O) (e : x*y = 1) :
    d.gauge x = 1 := by
  apply le_antisymm ((d.unit_ball _).mpr hx)
  have he : d.gauge x * d.gauge y = 1 := by
    rw [← d.gauge_mul,e]
    exact map_one d.absolute
  exact he.symm.le.trans (mul_le_of_le_one_right (d.gauge_nonneg _) ((d.unit_ball _).mpr hy))

def trace (x : P.F) : P.F := x + T.τ x

theorem fixed (x : P.F) : T.τ (T.trace x) = T.trace x := by
  rw [trace,map_add,T.twice,add_comm]

theorem trace_bound (a : P.F) (ha : a ∈ P.O) :
    d.gauge (T.trace (a*P.π)) ≤ (size P)⁻¹ := by
  unfold trace
  apply (d.nonarch _ _).trans
  rw [map_mul,d.gauge_mul,d.gauge_mul,d.gauge_pi]
  exact max_le (mul_le_of_le_one_left (inv_nonneg.mpr (positive P).le) ((d.unit_ball _).mpr ha))
    ((mul_le_of_le_one_left (d.gauge_nonneg _) ((d.unit_ball _).mpr (T.stable a ha))).trans
      (T.pi_bound d))

theorem uniformizer : ∃ x : P.F, T.τ x = x ∧ d.gauge x = (size P)⁻¹ := by
  obtain ⟨a,ha,y,hy,he⟩ := T.moves
  have hu := gauge_of_unit d (P.O.sub_mem ha (T.stable a ha)) hy he
  have hb := T.trace_bound d 1 P.O.one_mem
  rw [one_mul] at hb
  have hc := T.trace_bound d a ha
  rcases hb.eq_or_lt with e|b
  · exact ⟨_,T.fixed P.π,e⟩
  rcases hc.eq_or_lt with e|c
  · exact ⟨_,T.fixed (a*P.π),e⟩
  have h : T.trace (a*P.π) - T.τ a * T.trace P.π = (a - T.τ a)*P.π := by
    rw [trace,trace,map_mul,mul_add,sub_mul]
    abel
  have ht : d.gauge (T.τ a*T.trace P.π) < (size P)⁻¹ := by
    rw [d.gauge_mul]
    exact (mul_le_of_le_one_left (d.gauge_nonneg _) ((d.unit_ball _).mpr (T.stable a ha))).trans_lt b
  have neg (z : P.F) : d.gauge (-z) = d.gauge z := by
    letI := d.absolute.toNormedField
    exact norm_neg z
  have hn : d.gauge ((a - T.τ a)*P.π) < (size P)⁻¹ := by
    rw [← h,sub_eq_add_neg]
    exact (d.nonarch _ _).trans_lt (max_lt c ((neg _).trans_lt ht))
  rw [d.gauge_mul,hu,one_mul,d.gauge_pi] at hn
  exact False.elim (lt_irrefl _ hn)

theorem isometry_le (x : P.F) : d.gauge (T.τ x) ≤ d.gauge x := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  obtain ⟨z,hz,hπ⟩ := T.uniformizer d
  have hn : z ≠ 0 := by
    rw [Ne,← d.gauge_zero,hπ]
    exact (inv_pos.mpr (positive P)).ne'
  obtain ⟨m,hm⟩ := d.discrete _ hx
  have eu : d.gauge (z^(-m)) = d.gauge x := by
    letI := d.absolute.toNormedField
    change ‖z^(-m)‖ = _
    rw [norm_zpow]
    change (d.gauge z)^(-m) = _
    rw [hπ,_root_.zpow_neg,inv_zpow,inv_inv,hm]
  have hn' := zpow_ne_zero (-m) hn
  have hi := T.stable _ ((d.compare _ _ hn').mp eu.symm.le)
  rw [map_mul,map_inv₀,map_zpow₀,hz] at hi
  exact ((d.compare _ _ hn').mpr hi).trans eu.le

theorem isometry (x : P.F) : d.gauge (T.τ x) = d.gauge x :=
  le_antisymm (T.isometry_le d _) (by simpa only [T.twice x] using T.isometry_le d (T.τ x))

end ResidueAction

end BUFM.Control.Panel.Place.Valuation
end

end


-- InertMagnitude
section




/-! # The fixed uniformizer at the actual nonsplit branch -/

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

open PlaceRing Hermitian
namespace Branch
variable (b : Branch J v)


open Control.Panel.Place.Valuation

theorem moves_unit : ∃ a : O b.place, IsUnit (a-b.star a) := by
  obtain ⟨x,hx⟩ := b.moves
  refine ⟨incl b.place.val x,(residue_ne_zero_iff_isUnit _).mp ?_⟩
  rw [map_sub,sub_ne_zero]
  have he := action_residue b.stable b.invol (incl b.place.val x)
  exact he.trans_ne (action_moves b.stable x hx) |>.symm

def residueAction : ResidueAction (panel b.place) where
  τ := b.conjugation
  twice := b.star_fraction
  stable := by
    rintro _ ⟨x,rfl⟩
    exact ⟨b.star x,(b.conjugation_int _).symm⟩
  moves := by
    obtain ⟨a,h⟩ := b.moves_unit
    obtain ⟨r,hr⟩ := h.exists_right_inv
    refine ⟨into (O b.place) a,⟨a,rfl⟩,into (O b.place) r,⟨r,rfl⟩,?_⟩
    change (into (O b.place) a - b.conjugation (into (O b.place) a)) * into (O b.place) r = 1
    rw [b.conjugation_int,← map_sub,← map_mul,hr,map_one]

theorem fixed_prime : ∃ π : FractionRing (O b.place), b.conjugation π = π ∧
    (panelVal b.place).gauge π = (Control.Panel.Place.Valuation.size (panel b.place))⁻¹ :=
  b.residueAction.uniformizer (panelVal b.place)

theorem isometry (x : FractionRing (O b.place)) :
    (panelVal b.place).gauge (b.conjugation x) = (panelVal b.place).gauge x :=
  b.residueAction.isometry (panelVal b.place) x

end Branch
end Nonsplit

end BUFM.PositiveBG
end

end
