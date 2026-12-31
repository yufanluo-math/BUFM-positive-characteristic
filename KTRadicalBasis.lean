import KTRadical
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx.Quadratic
universe u v
open scoped Classical NumberField
open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints Approximation
open Module Function Filter Topology
variable {K : Type u} [Field K] [NumberField K] {v : Place K}

open Polynomial IntermediateField
variable {R : Type u} [Field R] [Algebra K R] {d : K}

namespace Radical
variable (z : Radical d R)

def pair (a b : K) : R := algebraMap K R a + algebraMap K R b * z.val

theorem base (a : K) : z.pair a 0 = algebraMap K R a := by simp [pair]

theorem sub (a b c e : K) :
    z.pair a b - z.pair c e = z.pair (a-c) (b-e) := by
  simp only [pair,map_sub]; ring

theorem mul (a b c e : K) :
    z.pair a b * z.pair c e = z.pair (a*c+d*b*e) (a*e+b*c) := by
  simp only [pair,map_add,map_mul,← z.sq]; ring

theorem square (a b : K) : (z.pair a b)^2 = z.pair (a^2+d*b^2) (2*a*b) := by
  rw [pow_two,mul]
  congr 1 <;> ring

theorem pair_zero (a b : K) : z.pair a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro he
    by_cases hb : b = 0
    · rw [hb,base] at he
      exact ⟨(map_eq_zero _).mp he,hb⟩
    have hn := (map_ne_zero (algebraMap K R)).mpr hb
    exact (z.nonbase (-a / b) (by rw [map_div₀,map_neg,div_eq_iff hn,mul_comm,neg_eq_iff_add_eq_zero]; exact he)).elim
  rintro ⟨rfl,rfl⟩; rw [base,map_zero]

theorem pair_base (a b c : K) :
    z.pair a b = algebraMap K R c ↔ a = c ∧ b = 0 := by
  rw [← base z c,← sub_eq_zero,sub,pair_zero,sub_zero,sub_eq_zero]

theorem emb [Algebra.IsQuadraticExtension K R] {S : Type u} [Field S] [Algebra K S]
    {f g : R →ₐ[K] S} (h : f z.val = g z.val) : f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,b,rfl⟩ := z.expand x
  rw [map_add,map_mul,map_add,map_mul,h,f.commutes,f.commutes,g.commutes,g.commutes]

theorem acts [Algebra.IsQuadraticExtension K R] {s : R ≃ₐ[K] R} (hs : s ≠ 1) :
    s z.val = - z.val := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp (show s z.val ^ 2 = z.val ^ 2 from
    by rw [← map_pow,z.sq,s.commutes])).resolve_left ?_
  intro he
  have e := z.emb (f:=s.toAlgHom) (g:=(1 : R ≃ₐ[K] R).toAlgHom) he
  exact hs (AlgEquiv.ext (fun y ↦ DFunLike.congr_fun e y))

#print axioms acts
end Radical
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
