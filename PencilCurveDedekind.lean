import PencilCurveAffine
import CoreBatch10607

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open BUFM.PositiveBG.Specialization.Approx.RR.Geometric IsLocalRing

theorem simple [IsLocalRing S] (v : k[X] →+* S) (f g : k[X]) (hf : v f = 0)
    (hd : IsUnit (v (derivative f))) (hg : ¬IsUnit (v g)) : v g = 0 := by
  let d := EuclideanDomain.gcd f g
  obtain ⟨z,hz⟩ := EuclideanDomain.gcd_dvd_left f g
  have hn : ¬IsUnit (v d) := by
    rw [show d = _ from EuclideanDomain.gcd_eq_gcd_ab f g,map_add,map_mul,map_mul,hf,zero_mul,zero_add]
    exact fun h => hg (IsUnit.mul_iff.mp h).1
  have hz' : f = d * z := hz
  rw [hz',derivative_mul,map_add,map_mul,map_mul] at hd
  have hu : IsUnit (v z) := by
    rcases isUnit_or_isUnit_of_isUnit_add hd with h | h
    · exact (IsUnit.mul_iff.mp h).2
    exact False.elim (hn (IsUnit.mul_iff.mp h).1)
  rw [hz',map_mul] at hf
  have h₀ : v d = 0 := hu.mul_right_cancel (hf.trans (zero_mul _).symm)
  obtain ⟨u,e⟩ := EuclideanDomain.gcd_dvd_right f g
  rw [show g = d * u from e,map_mul,h₀,zero_mul]


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open BUFM.PositiveBG.Specialization.Approx.RR.Geometric IsLocalRing

variable (k m) [NeZero m] [NeZero (m:k)]

theorem regular_chart (e : RingAt k m ≃+* RingAt k m)
    {P : Ideal (RingAt k m)} [P.IsPrime] (hp : P ≠ ⊥)
    (hu : e (y k m) ∉ P) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  let A := RingAt k m
  let f := e.toRingHom.comp (AdjoinRoot.of (equation k m))
  apply local_dvr f hp
  intro T _ _ v units zero a ha
  obtain ⟨F,hF,j,u,h⟩ := via_residue (P:=P.comap f) (v.comp f) (fun z => units (f z)) zero
  let w := v.comp e.toRingHom
  let b := w (y k m)
  let D := eval₂RingHom u b
  have hD (g : k[X][X]) :
      D (g.map j) = w (AdjoinRoot.mk (equation k m) g) := by
    have je : u.comp j = w.comp (AdjoinRoot.of (equation k m)) := RingHom.ext h
    change eval₂ u b (g.map j) = _
    rw [eval₂_map,je,compose]
    rfl
  obtain ⟨a',rfl⟩ := e.surjective a
  induction a' using AdjoinRoot.induction_on with
  | _ g =>
    change w (AdjoinRoot.mk _ g) = 0
    rw [←hD]
    apply simple D ((equation k m).map j)
    · rw [hD,mk_self,map_zero]
    · have hb : IsUnit b := (units _).mpr hu
      have hn : IsUnit (m:T) := by
        have hk := (isUnit_iff_ne_zero.mpr (NeZero.ne (m:k))).map (w.comp (base k m))
        rwa [map_natCast] at hk
      rw [Polynomial.derivative_map,equation,derivative_sub,derivative_C,sub_zero,derivative_X_pow,
        Polynomial.map_mul,Polynomial.map_pow,map_X,map_C]
      change IsUnit (eval₂ u b _)
      rw [eval₂_mul,eval₂_C,eval₂_X_pow,map_natCast,map_natCast]
      exact hn.mul (hb.pow _)
    rw [hD]
    exact fun he => (units _).mp he ha


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open BUFM.PositiveBG.Specialization.Approx.RR.Geometric IsLocalRing

instance (k : Type u) [Field k] (m : ℕ) [NeZero m] [NeZero (m:k)] :
    IsDedekindDomain (RingAt k m) := by
  haveI : IsDedekindDomainDvr (RingAt k m) := by
    refine {is_dvr_at_nonzero_prime := ?_}
    intro P hp h
    by_cases hy : y k m ∈ P
    · apply regular_chart k m (swap k m) hp
      rw [swap_y]
      intro hx
      have h₁ := P.add_mem (P.pow_mem_of_mem hx m (NeZero.pos m))
        (P.pow_mem_of_mem hy m (NeZero.pos m))
      rw [curve] at h₁
      exact h.ne_top ((Ideal.eq_top_iff_one P).mpr h₁)
    exact regular_chart k m (RingEquiv.refl _) hp hy
  exact IsDedekindDomainDvr.isDedekindDomain _


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.regular_chart
