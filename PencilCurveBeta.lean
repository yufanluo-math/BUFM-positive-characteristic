import PencilCurveWindow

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

def turn (u v : Fˣ) : RingAt R m →+* RingAt R m :=
  rot (hχ u) (hχ v)

def jacobiWord (n q : ℕ) (f h : RingAt R m) : RingAt R m :=
  (h^q * ∏ u ∈ (univ : Finset Fˣ).erase 1, turn χ hχ u (δ u) f) *
    (∏ u : Fˣ, turn χ hχ u (-u) f)^(n-1)

theorem Window.word (hf : Window ζ n f) (hg : Window ζ n g) (q : ℕ) :
    Window ζ n (jacobiWord χ hχ n q f g) :=
  ((hg.pow q).mul (Window.prod (fun _ _ => hf.rotated _ _))).mul
    ((Window.prod (fun _ _ => hf.rotated _ _)).pow _)

variable [Nontrivial S]
theorem map_turn (ν : R →+* S) (χ' : Fˣ → S) (hχ' : ∀ u, χ' u ^ m = 1)
    (he : ∀ u, ν (χ u) = χ' u) (u v : Fˣ) (a : RingAt R m) :
    coeffMap ν m (turn χ hχ u v a) = turn χ' hχ' u v (coeffMap ν m a) := by
  have h : (coeffMap ν m).comp (turn χ hχ u v) = (turn χ' hχ' u v).comp (coeffMap ν m) :=
    plane_ext (by intro; simp [turn]) (by simp [turn,he]) (by simp [turn,he])
  exact DFunLike.congr_fun h a

theorem map_word (ν : R →+* S) (χ' : Fˣ → S) (hχ' : ∀ u, χ' u ^ m = 1)
    (he : ∀ u, ν (χ u) = χ' u) (n q : ℕ) (f h : RingAt R m) :
    coeffMap ν m (jacobiWord χ hχ n q f h) =
      jacobiWord χ' hχ' n q (coeffMap ν m f) (coeffMap ν m h) := by
  simp only [jacobiWord,map_mul,map_prod,map_pow,map_turn χ hχ ν χ' hχ' he]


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

include hχ₀ he in
theorem word_reduction (n : ℕ) (f : RingAt R m) :
    coeffMap ν m (jacobiWord χ hχ n (s+1) f (coeffMap τ m f)) =
    numerator hd j hc σ (coeffMap ν m f) * (denominator hd j hc (coeffMap ν m f))^(n-1) := by
  let ψ := fun u : Fˣ => j u ^ r
  have hψ (u : Fˣ) : ψ u ^ m = 1 := by rw [show ψ u = j u ^r from rfl,←pow_mul,hd,unit_exp j hc _ (Units.ne_zero _)]
  have h₀ : ν.comp τ = σ.comp ν := RingHom.ext he
  rw [map_word χ hχ ν ψ hψ hχ₀,cmap_comp,h₀,←cmap_comp]
  rfl

theorem num_nz (σ : k →+* k) {f : RingAt k m} (hf : f ≠ 0) : numerator hd j hc σ f ≠ 0 := by
  have hσ' : coeffAct σ m f ≠ 0 := (map_ne_zero_iff (coeffMap σ m) (cmap_inj σ m σ.injective)).mpr hf
  exact mul_ne_zero (pow_ne_zero _ hσ') (Finset.prod_ne_zero_iff.mpr
    (fun u _ => (map_ne_zero_iff _ (torus_inj hd j hc u (δ u))).mpr hf))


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

include hχ₀ he hd hc hν hπ hp hζ hn hσ in
theorem vertical_beta (ht : τ ζ = ζ) (hf : Window ζ n f) (hf' : coeffMap ν m f ≠ 0) :
    ∃ t : RingAt K m, t ^ n = coeffMap (algebraMap R K) m
      (jacobiWord χ hχ n (s+1) f (coeffMap τ m f)) := by
  have hw := Window.word χ hχ hf (hf.coeff τ ht) (s+1)
  have hv := word_reduction χ hχ hd j hc ν hχ₀ τ σ he n f
  obtain ⟨z,hz⟩ := jacobi_relation hd j hc hn σ hσ (hf.1.map (coeffMap ν m)) hf'
  apply Window.transfer ν hν hπ hp hζ hn hw _ (hv.trans hz)
  rw [hv]
  exact mul_ne_zero (num_nz hd j hc σ hf') (pow_ne_zero _ (den_nz hd j hc hf'))


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.vertical_beta
