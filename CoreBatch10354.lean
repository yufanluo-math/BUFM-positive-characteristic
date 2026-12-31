import CoreBatch10309
import CoreBatch10348


-- Positive.TotalCompletionDegree
section



/-! # The sum of local degrees over a rational prime without a reality hypothesis -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

theorem total_degree (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ∑ i : ↥(aboveEll K p), degree i.val = finrank ℚ K := by
  haveI := rational_max p
  rw [← Ideal.sum_ramification_inertia (𝓞 K) (rational p) ℚ K (rational_ne p)]
  refine Finset.sum_bij (fun i _ ↦ (show Ideal (𝓞 K) from i.val.val)) ?_ ?_ ?_ ?_
  · intro i _
    have hb : Primes.below i.val = p := (above_iff _).mp i.property
    have hmem := (not_iff_not.mp (Primes.below_ne (v:=i.val) (p:=p))).mp hb
    exact Multiset.mem_toFinset.mpr ((fibre_factor _).mpr
      ⟨i.val.property.1,i.val.property.2,hmem⟩)
  · exact fun _ _ _ _ he ↦ Subtype.ext (Subtype.ext he)
  · intro Q hQ
    obtain ⟨hq,hn,hp⟩ := (fibre_factor _).mp (Multiset.mem_toFinset.mp hQ)
    let v : Place K := ⟨Q,hq,hn⟩
    have hv : Primes.below v = p :=
      (not_iff_not.mp (Primes.below_ne (v := v) (p := p))).mpr hp
    exact ⟨⟨v,(above_iff _).mpr hv⟩,Finset.mem_univ _,rfl⟩
  intro i _
  have hb : Primes.below i.val = p := (above_iff _).mp i.property
  simp only [degree,hb]

def atPlace {p : ℕ} (v : ↥(aboveEll K p)) : PointAt K p :=
  ⟨v.val,(prime_above v.val).choose,(above_iff _).mp v.property,(prime_above v.val).choose_spec⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.SeparatedIntegralClosure
section


/-! # Separation in the integral closure of the adic integers -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] (P : AdicPlace p C)

include P in
theorem separated [Algebra.IsAlgebraic ℤ_[p] C] {x : integralClosure ℤ_[p] C}
    (h : ∀ n : ℕ, (p : integralClosure ℤ_[p] C)^n ∣ x) : x = 0 := by
  by_contra hn
  have hx : x.val ≠ 0 := fun e ↦ hn (Subtype.ext e)
  obtain ⟨d,hd,hi⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℤ_[p]) x.val⁻¹).exists_integral_multiple
  rw [Algebra.smul_def] at hi
  let R := integralClosure ℤ_[p] C
  let i := algebraMap ℤ_[p] R
  let y : R := ⟨_,hi⟩
  have hy : x*y = i d := by
    apply Subtype.ext
    change x.val * (algebraMap ℤ_[p] C d * x.val⁻¹) = algebraMap ℤ_[p] C d
    rw [mul_comm x.val, mul_assoc,inv_mul_cancel₀ hx,mul_one]
  obtain ⟨n,he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (mt (Ideal.span_singleton_eq_bot (x:=d)).mp hd) PadicInt.irreducible_p
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp
    (show (p : ℤ_[p])^n ∈ Ideal.span {d} by rw [he]; exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨z,hz⟩ := h (n+1)
  have hp : (p : R)^n = (p : R)^n * (p * (z*y*i c)) := by
    calc
      _ = i ((p : ℤ_[p])^n) := by rw [map_pow,map_natCast]
      _ = x*y*i c := by rw [hc,map_mul,hy]
      _ = _ := by rw [hz,pow_succ]; ac_rfl
  have hu : (1 : R) = p * (z*y*i c) :=
    mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne p))) ((mul_one _).trans hp)
  exact P.prime.ne_top (P.P.eq_top_iff_one.mpr (hu.symm ▸ P.P.mul_mem_right _ P.above))

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end
