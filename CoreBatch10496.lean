import OrbitValues
import DeepInertia
import Mathlib.FieldTheory.PrimitiveElement


-- LeadingValue
section



/-! # Trivial action on all nonzero leading terms -/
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
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (ResidueField R) ℓ]

open Coefficient
variable {π : R} (hπ : Irreducible π)
include hπ

/-- Clearing the residue-characteristic denominator of a value leaves
only a unit and a power of one tame radical. -/
theorem leading_unit {x : ValRing R} (hx : x ≠ 0) :
    ∃ (b : ℕ) (i : Level ℓ) (r : ℕ) (u : ValRing R), IsUnit u ∧
      x.val^(ℓ^b) = u.val * (radical π i)^r := by
  obtain ⟨d,a,v,hd,ha,hx'⟩ := integral_orbit hx
  obtain ⟨r,w,hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  obtain ⟨b,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' ℓ (Fact.out : ℓ.Prime).ne_one
  let i : Level ℓ := ⟨m,Nat.pos_of_ne_zero (fun h ↦ hm (h ▸ dvd_zero _)),hm⟩
  let z := radical π i ^ r
  have hz : z ≠ 0 := pow_ne_zero _ (root_nonzero hπ.ne_zero i.pos (radical_pow π i))
  let t := x.val^(ℓ^b) / z
  let s := algebraMap R (ValRing R) w.val * v.val
  have hs : IsUnit s := (w.isUnit.map _).mul v.isUnit
  have ht : t^i.n = s.val := by
    have h₁ : z ^ i.n = base R (π^r) := by
      rw [show z = radical π i ^ r from rfl,← pow_mul,mul_comm,pow_mul,radical_pow,map_pow]
    change (x.val^(ℓ^b) / z)^m = base R w.val * v.val.val
    rw [div_pow,← pow_mul,← he,hx',hw,map_mul,div_eq_iff (pow_ne_zero _ hz),mul_right_comm]
    rw [show z^m = _ from h₁]
  let u : ValRing R := ⟨t,IsIntegral.of_pow (R:=R) i.pos (by rw [ht];exact s.property)⟩
  have hu : u^i.n = s := Subtype.ext ht
  refine ⟨b,i,r,u,(isUnit_pow_iff i.pos.ne').mp (hu.symm ▸ hs),?_⟩
  exact (div_mul_cancel₀ _ hz).symm

theorem reduced_ratio {g : LocalGroup R} (hg : g ∈ deep π ℓ) {x : ValRing R} (hx : x ≠ 0)
    {t : ValRing R} (ht : t.val = g x.val / x.val) : reduce R t = 1 := by
  obtain ⟨b,i,r,u,hu,he⟩ := leading_unit (ℓ:=ℓ) hπ hx
  have hx₀ : x.val ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hf : t^(ℓ^b) * u = integralAction g u := by
    apply Subtype.ext
    change t.val^(ℓ^b) * u.val = g u.val
    rw [ht,div_pow,← map_pow]
    have hz := pow_ne_zero (ℓ^b) hx₀
    rw [he] at hz
    rw [he,map_mul,map_pow,hg.2 i _ (radical_pow π i),div_mul_eq_mul_div,div_eq_iff hz]
    rw [mul_right_comm,mul_assoc]
  have hred : reduce R (integralAction g u) = reduce R u := by
    rw [← reduction,hg.1];rfl
  rw [← hf,map_mul,map_pow] at hred
  have hr : (reduce R t)^(ℓ^b) = 1 := by
    apply mul_right_cancel₀ (hu.map (reduce R)).ne_zero
    rw [hred,one_mul]
  apply (iterateFrobenius (kBar R) ℓ b).injective
  rw [iterateFrobenius_def,hr,map_one]

end BUFM.PositiveBG.TameTower
end

end


-- WildPrimary
section



/-! # A prime-to-residue-period telescope and the pro-ℓ kernel -/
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
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (ResidueField R) ℓ]

open Coefficient
variable {π : R} (hπ : Irreducible π) {g : LocalGroup R} (hg : g ∈ deep π ℓ)
include hπ hg

/-- Divide the telescoping sum by its first nonzero difference. Every
summand then reduces to one. -/
theorem tame_period {x : ValRing R} {m : ℕ}
    (hm : ¬ ℓ ∣ m) (he : (g ^ m) x.val = x.val) : g x.val = x.val := by
  by_contra h
  let y := integralAction g x - x
  have hy : y.val ≠ 0 := sub_ne_zero.mpr h
  have hy' : y ≠ 0 := fun e ↦ hy (congrArg Subtype.val e)
  choose t ht using fun j : ℕ ↦ unit_ratio (g^j) hy
  have hr (j : ℕ) : reduce R (t j).val = 1 :=
    reduced_ratio hπ ((deep π ℓ).pow_mem hg j) hy' (ht j)
  have hv (j : ℕ) : (t j).val.val * y.val = (g^(j+1)) x.val - (g^j) x.val := by
    rw [ht,div_mul_cancel₀ _ hy]
    change (g^j) (g x.val - x.val) = _
    rw [map_sub,pow_succ,AlgEquiv.mul_apply]
  let s := ∑ j ∈ Finset.range m, (t j).val
  have hs : s = 0 := by
    apply Subtype.ext
    change (ValRing R).val (∑ j ∈ Finset.range m, (t j).val) = 0
    rw [map_sum]
    apply mul_right_cancel₀ hy
    rw [zero_mul,Finset.sum_mul]
    change ∑ j ∈ Finset.range m, (t j).val.val * y.val = 0
    simp only [hv]
    rw [Finset.sum_range_sub (fun j ↦ (g^j) x.val),he,pow_zero,AlgEquiv.one_apply,sub_self]
  have hd := congrArg (reduce R) hs
  simp only [s,map_sum,hr,Finset.sum_const,Finset.card_range,nsmul_one,map_zero] at hd
  exact hm ((CharP.cast_eq_zero_iff (kBar R) ℓ m).mp hd)

theorem primary_integral (x : ValRing R) : ∃ r : ℕ, (g ^ (ℓ^r)) x.val = x.val := by
  obtain ⟨n,hn⟩ := cyclic_orbit g x.val
  obtain ⟨r,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.succ_ne_zero ℓ
    (Fact.out : ℓ.Prime).ne_one
  change n+1 = ℓ^r*m at he
  rw [he,pow_mul] at hn
  exact ⟨r,tame_period hπ ((deep π ℓ).pow_mem hg _) hm hn⟩

theorem primary_algebraic (x : Closure R) : ∃ r : ℕ, (g ^ (ℓ^r)) x = x := by
  rcases closure_total R x with h|h
  · exact primary_integral hπ hg ⟨_,h⟩
  obtain ⟨r,hr⟩ := primary_integral hπ hg ⟨x⁻¹,h⟩
  change (g ^ (ℓ^r)) x⁻¹ = x⁻¹ at hr
  rw [map_inv₀,inv_inj] at hr
  exact ⟨r,hr⟩

omit hg in
theorem deep_pro : ProResidue ℓ (deep π ℓ) := by
  intro N _ ho y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨T,hT,he⟩ := isOpen_induced_iff.mp ho
  have ht : (1 : LocalGroup R) ∈ T := by
    change (1 : deep π ℓ) ∈ Subtype.val ⁻¹' T
    rw [he]
    exact N.one_mem
  obtain ⟨E,hE,hf⟩ :=
    (krullTopology_mem_nhds_one_iff (FractionRing R) (Closure R) T).mp (hT.mem_nhds ht)
  obtain ⟨a,ha⟩ := Field.exists_primitive_element (FractionRing R) E
  obtain ⟨r,hr⟩ := primary_algebraic hπ g.property a.val
  refine ⟨r,?_⟩
  change QuotientGroup.mk' N g ^ (ℓ ^ r) = 1
  rw [← map_pow,← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  change g ^ (ℓ^r) ∈ (N : Set (deep π ℓ))
  rw [← he]
  apply hf
  apply (E.mem_fixingSubgroup_iff _).mpr
  let A := (⊤ : IntermediateField (FractionRing R) E)
  have hev : ((g.val ^ (ℓ^r)).toAlgHom.comp E.val).comp A.val = E.val.comp A.val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin (FractionRing R) ha.symm
    rintro _ rfl
    exact hr
  intro x hx
  exact DFunLike.congr_fun hev (⟨⟨x,hx⟩,IntermediateField.mem_top⟩ : A)

end BUFM.PositiveBG.TameTower
end

end
