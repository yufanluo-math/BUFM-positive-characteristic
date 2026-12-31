import CoreBatch18159
import CoreBatch00285




set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

variable {E : Type v} [Field E] [CharZero E] {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m)
  (τ : K →ₐ[ℚ] E)

variable (hs : ∑ i,s i = 0)

variable [IsAlgClosed E] {R : Type*} [CommRing R] {n : ℕ} [CharP R n]
    (π : 𝓞 E →+* R) (hm : 2 < m) (hc : Indices.conductor m)

open PositiveBG.SinglePlace Reduction Primes

open BUFM.Dwork.Fermat

theorem locally_joint {X Y I : Type*} [TopologicalSpace X] [Finite I]
    (r : I → X → Y) (hr : ∀ i, IsLocallyConstant (r i)) :
    IsLocallyConstant (fun x i => r i x) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [show (fun x i => r i x) ⁻¹' {y} = ⋂ i, {x | r i x = y i} by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq,funext_iff]]
  exact isOpen_iInter_of_finite (fun i => (hr i).isOpen_fiber _)

theorem locally_follows {X Y Z : Type*} [TopologicalSpace X] {f : X → Y}
    (hf : IsLocallyConstant f) (g : X → Z) (h : ∀ x y, f x = f y → g x = g y) :
    IsLocallyConstant g := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro z
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨{y | f y = f x},fun y hy => ?_,hf.isOpen_fiber _,rfl⟩
  exact (h _ _ hy).trans hx

include hz hm hc in
theorem interpolate_all (J : Type u) [Fintype J] (Q : RayAvatar.Quotient K (m^2*n)) :
    ∃ χ : GK K →* (Characters J m → Rˣ), IsLocallyConstant χ ∧
      ∀ z : Frobenius K, ∀ hv : z.v ∉ atPrime K m, z.v ∉ atPrime K n →
      ∀ s : Characters J m, (χ z.φ⁻¹ s).val * (Primes.norm z.v:R) =
          π (extInt τ ((regular_point z.v hv hz).N s.val)) := by
  choose f hf he using fun s : Characters J m => interpolate hz τ s.prop.2 π hm hc Q
  let χ : GK K →* (Characters J m → Rˣ) :=
    ⟨⟨fun g s => f s g,funext fun s => map_one (f s)⟩,fun a b => funext fun s => map_mul (f s) a b⟩
  exact ⟨χ,locally_joint (fun i => (f i : GK K → Rˣ)) hf,fun z hv hn s => he s z hv hn⟩

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type w} [Fintype J] {s : J → ZMod m}

open Fourier Matrix
variable {E : Type u} [Field E] [CharZero E] {R : Type*} [CommRing R]
   {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
   {G : Type w} [CommGroup G] [Fintype G] {A : G → Matrix W W ℤ} {c : I → G →* E}
   (B : Table (act E A) c)

variable {n : ℕ} [CharP R n] (π : 𝓞 E →+* R)

open Primes

include B in
theorem spectral_action (hG : IsUnit (Fintype.card G:R))
    (C : Chebotarev K) {S : Set (Place K)} (hS : S.Finite)
    (χ : GK K →* (I → Rˣ)) (hχ : IsLocallyConstant χ)
    (samples : ∀ z : Frobenius K, z.v ∉ S →
      ∃ X : Matrix W W (ZMod n), Spectral A c π X (χ z.φ⁻¹)) :
    ∃ r : GK K →* Matrix W W (ZMod n), IsLocallyConstant r ∧ ∀ g, Spectral A c π (r g) (χ g) := by
  have hh (g : GK K) : ∃ X : Matrix W W (ZMod n), Spectral A c π X (χ g) := by
    obtain ⟨z,hz,he⟩ := C.geometric hS (hχ.isOpen_fiber (χ g)) ⟨g,rfl⟩
    change χ z.φ⁻¹ = χ g at he
    rw [←he]
    exact samples z hz
  choose r hr using hh
  have h₁ : r 1 = 1 := spectral_unique B π hG (hr 1) (by rw [map_one];exact spectral_one π)
  have h₂ (x y : GK K) : r (x*y) = r x * r y := spectral_unique B π hG (hr _)
    (by rw [map_mul];exact Spectral.mul π (hr x) (hr y))
  let t : GK K →* Matrix W W (ZMod n) := ⟨⟨r,h₁⟩,h₂⟩
  refine ⟨t,locally_follows hχ r ?_,hr⟩
  intro x y he
  exact spectral_unique B π hG (hr x) (by rw [he];exact hr y)

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

theorem compatible_matching {ζ : 𝓞 K} {ξ : M} {b : B} (hz : IsPrimitiveRoot ζ m)
    (hx : IsPrimitiveRoot ξ m) (hb : IsPrimitiveRoot b m) (hr : b = f (red v ζ))
    (hn : (m:kappa v) ≠ 0) (hj : j ξ = τ ζ) :
    Compatible v f j (matchRoots hb (anchor_primitive hx)).symm τ := by
  intro x hu z he
  have ha : ζ^(Orientation.index hb z) = x := by
    apply roots_inj (red v) hn _ hu
    · apply f.injective
      rw [map_pow,map_pow,←hr,Orientation.eval,he]
    · rw [←pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  change j (ξ^(Orientation.index hb z)) = τ x
  rw [map_pow,hj,← ha]
  change _ = τ (inc K _)
  rw [map_pow,map_pow]

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

open ProjectiveBetti Primes Reduction PositiveBG.SinglePlace
variable {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {ξ : M} (hx : IsPrimitiveRoot ξ m)
   (Y : Lattice M J m) (hj : Fintype.card J = m)
   (θ : K →ₐ[ℚ] Cplx.{u})
   (he : (std.symm.toRingHom.comp Y.j) ξ = θ ζ)
   {n : ℕ} [NeZero n] (hG : IsUnit (Fintype.card (J → rootsOfUnity m M):ZMod n))

include hx hz he hj in
theorem origin_over (hm : 2 < m) (hc : Indices.conductor m)
    (C : Chebotarev K) (Q : RayAvatar.Quotient K (m^2*n)) :
    ∃ r : GK K →* Matrix Y.W Y.W (ZMod n), IsLocallyConstant r ∧
    ∀ z : Frobenius K, z.v ∉ atPrime K m → z.v ∉ atPrime K n →
    ∀ {B : Type u} [Field B] [IsAlgClosed B]
      (f : kappa (point z.v) →+* B) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B),
      Compatible (point z.v) f (std.symm.toRingHom.comp Y.j) ρ θ →
      r z.φ⁻¹ = fermatEnd Y hG ρ (Primes.norm z.v) := by
  let π := coeffMap Cplx.{u} n
  let j := std.symm.toRingHom.comp Y.j
  let c := fun s : Characters J m => Diamond.value (label j s.val)
  obtain ⟨T⟩ := table Y hx
  obtain ⟨χ,hχ,hd⟩ := interpolate_all hz θ π hm hc J Q
  have hu : IsUnit (Fintype.card (J → rootsOfUnity m M):coeffRing Cplx.{u} n) := by
    simpa only [map_natCast] using hG.map (ZMod.castHom (dvd_refl n) (coeffRing Cplx.{u} n))
  have ht (z : Frobenius K) (hv : z.v ∉ atPrime K m) (hn : z.v ∉ atPrime K n)
      {B : Type u} [Field B] [IsAlgClosed B]
      (f : kappa (point z.v) →+* B) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
      (ha : Compatible (point z.v) f j ρ θ) :
      Spectral (pull Y.action) c π (fermatEnd Y hG ρ (Primes.norm z.v)) (χ z.φ⁻¹) := by
    let h := regular_point z.v hv hz
    have hq : Primes.norm z.v = Fintype.card (kappa (point z.v)) := prime_norm (point z.v)
    rw [hq]
    refine spectral_reconstruct T π hG _ _ (Q_unit _ (not_mem _ hn))
      (fun s => extInt θ (h.N s.val)) (gauss_number _ f j ρ θ h ha hc.1 hj)
      _ (fun s => ?_)
    rw [←hq]
    exact hd z hv hn s
  let S := atPrime K m ∪ atPrime K n
  have hS : S.Finite := (finite_modulus (NeZero.ne m) K).union (finite_modulus (NeZero.ne n) K)
  have samples (z : Frobenius K) (hv : z.v ∉ S) :
      ∃ X : Matrix Y.W Y.W (ZMod n), Spectral (pull Y.action) c π X (χ z.φ⁻¹) := by
    have h₁ : z.v ∉ atPrime K m := fun h => hv (.inl h)
    have h₂ : z.v ∉ atPrime K n := fun h => hv (.inr h)
    let f := algebraMap (kappa (point z.v)) (AlgebraicClosure (kappa (point z.v)))
    have hb := (prime_root (red (point z.v)) (not_mem z.v h₁) hz).map_of_injective f.injective
    exact ⟨_,ht z h₁ h₂ f _ (compatible_matching _ f j θ hz hx hb rfl (not_mem _ h₁) he)⟩
  obtain ⟨r,hr,hv⟩ := spectral_action T π hu C hS χ hχ samples
  exact ⟨r,hr,fun z h₁ h₂ _ _ _ f ρ ha => spectral_unique T π hu (hv _) (ht z h₁ h₂ f ρ ha)⟩

end General
end Jacobi
end BUFM.PoleProof
end


