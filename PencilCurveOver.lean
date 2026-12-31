import PencilCurveNormalize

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
variable [Nontrivial R] [NeZero m]
open Finset
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (χ : Fˣ → R)
    (hχ : ∀ u, χ u ^ m = 1)

theorem word_mul (n q : ℕ) (f f' g g' : RingAt R m) :
    jacobiWord χ hχ n q (f*f') (g*g') =
      jacobiWord χ hχ n q f g * jacobiWord χ hχ n q f' g' := by
  simp only [jacobiWord,mul_pow,map_mul,prod_mul_distrib]
  ac_rfl

theorem word_pow (n q l : ℕ) (f g : RingAt R m) :
    jacobiWord χ hχ n q (f^l) (g^l) =
      (jacobiWord χ hχ n q f g)^l := by
  induction l with
  | zero => simp [jacobiWord]
  | succ i ih => rw [pow_succ,pow_succ,word_mul,ih,←pow_succ]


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
variable [Nontrivial R] [NeZero m]
open Finset
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (χ : Fˣ → k)
    (hχ : ∀ u, χ u ^ m = 1)
variable [IsAlgClosed k]

theorem word_unscale (n q : ℕ) (hn : n ≠ 0) (f g : RingAt k m)
    {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) {t : RingAt k m}
    (ht : t^n = jacobiWord χ hχ n q (base k m a*f) (base k m b*g)) :
    ∃ w : RingAt k m, w^n = jacobiWord χ hχ n q f g := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (Nat.pos_of_ne_zero hn)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq b⁻¹ (Nat.pos_of_ne_zero hn)
  exact ⟨jacobiWord χ hχ n q (base k m u) (base k m v) * t,by
    rw [mul_pow,←word_pow,ht,←word_mul,←map_pow,←map_pow,hu,hv,fact' _ ha,fact' _ hb]⟩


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
variable [Nontrivial R] [NeZero m]
open Finset
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (χ : Fˣ → R)
    (hχ : ∀ u, χ u ^ m = 1)
variable {r s : ℕ} [NeZero s] [NeZero (s:k)] [NeZero (m:k)] (hd : r*m=s)
    (j : F →+* k) (hc : Fintype.card Fˣ=s)
    (ν : R →+* k) (hν : Surjective ν) (hχ₀ : ∀ u, ν (χ u) = (j u)^r)
    (τ : R →+* R) (σ : k →+* k) (hσ : ∀ c, σ c ^ (s+1) = c) (he : ∀ c, ν (τ c) = σ (ν c))
variable [IsDomain R] [IsNoetherianRing R] [IsDedekindDomain (RingAt k m)]
    [IsIntegrallyClosed (RingAt k s)] [IsDedekindDomain (RingAt (Fld k s) s)]
    {π : R} (hπ : ∀ t, ν t = 0 ↔ π ∣ t) (hp : π ≠ 0) (hζ : ζ^m = -1)
    (hn : (n:k) ≠ 0)
    {K : Type v} [Field K] [IsAlgClosed K] [Algebra R K] [NeZero (m:K)]
    [NoZeroSMulDivisors R K] [Algebra.IsAlgebraic R K]
variable {D : Type u} [Field D] [NeZero (m:D)] [Algebra R D] [IsLocalization.Away π D]
    (ρ : D →+* K) (hρ : ∀ c, ρ (algebraMap R D c) = algebraMap R K c)
    (τ' : K →+* K) (hτ' : ∀ c, τ' (algebraMap R K c) = algebraMap R K (τ c))
    (χ' : Fˣ → K) (hχ' : ∀ u, χ' u ^ m = 1) (hχ₁ : ∀ u, algebraMap R K (χ u) = χ' u)

include χ hχ hχ₀ he hd j hc hν hπ hp hζ hn hσ hρ hτ' hχ₁ in
theorem beta_over (ht : τ ζ = ζ) {f : RingAt D m}
    (hf : f ≠ 0) (hw : Window (algebraMap R D ζ) n f) :
    ∃ t : RingAt K m, t^n = jacobiWord χ' hχ' n (s+1)
      (coeffMap ρ m f) (coeffMap τ' m (coeffMap ρ m f)) := by
  have hn' : n ≠ 0 := fun e => hn (by rw [e,Nat.cast_zero])
  obtain ⟨c,a,hc',ha,ha',h₀⟩ := normalize_power ν hν hπ hp hζ hf hn' hw
  obtain ⟨t,ht⟩ := vertical_beta (K:=K) χ hχ hd j hc ν hν hχ₀ τ σ hσ he hπ hp hζ hn ht ha' h₀
  have e : ρ.comp (algebraMap R D) = algebraMap R K := RingHom.ext hρ
  have e' : (algebraMap R K).comp τ = τ'.comp (algebraMap R K) :=
    RingHom.ext (fun c => (hτ' c).symm)
  have eu : coeffMap (algebraMap R K) m a = base K m (ρ c)*coeffMap ρ m f := by
    rw [←e,←cmap_comp,ha,map_mul,coeffMap_base]
  rw [map_word χ hχ _ χ' hχ' hχ₁,cmap_comp,e',←cmap_comp,eu,map_mul,coeffMap_base] at ht
  have hx : ρ c ≠ 0 := (map_ne_zero_iff _ ρ.injective).mpr hc'
  exact word_unscale χ' hχ' _ _ hn' _ _ hx ((map_ne_zero_iff _ τ'.injective).mpr hx) ht


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.beta_over
