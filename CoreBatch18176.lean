import PencilJOrigin
import CoreBatch18162
import CoreBatch18166


-- PencilJRealMatrix
section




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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

section
variable {X : Type u} [TopologicalSpace X] {W : Type v} [Fintype W] [DecidableEq W]
    {d : ℕ} (D : (W → ℤ) ≃+ H X d) (P : Poincare X d)

theorem cohomology_comp (f h : C(X,X)) :
    cohomologyMatrix D P (h.comp f) = cohomologyMatrix D P f * cohomologyMatrix D P h := by
  have hl (x : Integral.Coh X d) : Integral.pullCoh d (h.comp f) x =
      Integral.pullCoh d f (Integral.pullCoh d h x) := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (Integral.coboundary (X:=X) d).range x
    apply congrArg (Integral.cls d)
    apply Subtype.ext
    apply AddMonoidHom.ext
    exact fun y => congrArg c.val (chains_comp f h y)
  apply Matrix.ext_of_mulVec_single
  intro i
  apply (integralFrame D P).injective
  rw [← matrix_on_basis,hl,←Matrix.mulVec_mulVec,←matrix_on_basis,←matrix_on_basis]

theorem cohomology_id : cohomologyMatrix D P (ContinuousMap.id X) = 1 := by
  have hl (x : Integral.Coh X d) : Integral.pullCoh d (ContinuousMap.id X) x = x := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (Integral.coboundary (X:=X) d).range x
    apply congrArg (Integral.cls d)
    apply Subtype.ext
    apply AddMonoidHom.ext
    exact fun y => congrArg c.val (chains_id y)
  apply Matrix.ext_of_mulVec_single
  intro i
  apply (integralFrame D P).injective
  rw [← matrix_on_basis,hl,Matrix.one_mulVec]
end

def conjBetti : Matrix A.W A.W ℤ := cohomologyMatrix A.U.basis O.P (conjugation m I)

theorem conjBetti_sq : conjBetti O A * conjBetti O A = 1 := by
  have e : (conjugation m I).comp (conjugation m I) = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    induction x using Quot.inductionOn with
    | _ x =>
      change conjugation m I (conjugation m I (Singular.Fermat.line x)) = Singular.Fermat.line x
      rw [conj_line,conj_line]
      apply congrArg Singular.Fermat.line
      exact Subtype.ext (funext fun i => star_star _)
  rw [conjBetti,←cohomology_comp,e,cohomology_id]

theorem conjBetti_diag (g : J → rootsOfUnity m M) :
    conjBetti O A * ProjectiveBetti.pull A.projective.action g =
      ProjectiveBetti.pull A.projective.action g⁻¹ * conjBetti O A := by
  have key (g : J → rootsOfUnity m M) :
      ProjectiveBetti.pull A.projective.action g =
        cohomologyMatrix A.U.basis O.P (BettiLevel.diagonalMap e A.j g) := by
    rw [BettiLevel.diagonalMap,O.pull_matrix]
    exact projectiveAction_apply A.U.basis A.j e g
  rw [conjBetti,key,key,←cohomology_comp,←cohomology_comp]
  apply congrArg (cohomologyMatrix A.U.basis O.P)
  apply conjugate_transform
  intro i
  change A.j (g (e i)).val.val = star (A.j (g (e i)).val⁻¹.val)
  rw [Units.val_inv_eq_inv_val,map_inv₀]
  have hc : star (A.j (g (e i)).val.val) = (A.j (g (e i)).val.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact RealLift.circle (NeZero.ne m) _ ((Pencil.Lattice.coefficients A.j g).prop (e i))
  rw [←hc,star_star]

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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

def conjBettiMod (n : ℕ) : Matrix A.W A.W (ZMod n) :=
  (Int.castRingHom (ZMod n)).mapMatrix (conjBetti O A)

theorem conjBettiMod_sq (n : ℕ) : conjBettiMod O A n * conjBettiMod O A n = 1 := by
  rw [conjBettiMod,←map_mul,conjBetti_sq,map_one]

theorem conjBetti_fermat (ρ' : rootsOfUnity m M ≃* rootsOfUnity m B)
    (hρ : ∀ z, ρ' z⁻¹ = ρ z) (q : ℕ) :
    conjBettiMod O A n * fermatEnd A.projective hG ρ q =
      fermatEnd A.projective hG ρ' q * conjBettiMod O A n := by
  have eq : conjBetti O A * Fourier.recover (ProjectiveBetti.pull A.projective.action)
        (fun g => middle q (change J ρ g)) =
      Fourier.recover (ProjectiveBetti.pull A.projective.action)
        (fun g => middle q (change J ρ' g)) * conjBetti O A := by
    rw [Fourier.recover,Fourier.recover,Matrix.mul_sum,Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ ?_
    intro g
    have ee : change J ρ' g⁻¹ = change J ρ g := funext fun i => hρ (g i)
    change conjBetti O A * (middle q (change J ρ g) • _) =
      (middle q (change J ρ' g⁻¹) • _) * _
    rw [ee,Matrix.smul_mul,Matrix.mul_smul,conjBetti_diag]
    rfl
  unfold fermatEnd Fourier.reconstruct conjBettiMod
  rw [Matrix.mul_smul,Matrix.smul_mul,←map_mul,←map_mul,eq]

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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

theorem transport_away {w : Place K} (hv : w ∉ atPrime K n) :
    transport c.toRingEquiv w ∉ atPrime K n := by
  intro h
  change (onIntegers c.toRingEquiv).symm (n:𝓞 K) ∈ w.val at h
  rw [map_natCast] at h
  exact hv h

variable (w : Place K) (π : kappa (point w) →+* B)
def transport_red (c : K ≃ₐ[ℚ] K) :
    kappa (point (transport c.toRingEquiv w)) →+* B :=
  Ideal.Quotient.lift _
    (π.comp ((red (point w)).comp (onIntegers c.toRingEquiv).symm.toRingHom)) (by
      intro x hx
      change π (red (point w) ((onIntegers c.toRingEquiv).symm x)) = 0
      rw [show red (point w) ((onIntegers c.toRingEquiv).symm x) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero])

include hc in
theorem compatible_transport (h : Compatible (point w) π j ρ τ) :
    Compatible (point (transport c.toRingEquiv w)) (transport_red w π c) j
      ((MulEquiv.inv _).trans ρ) τ := by
  intro x hu z he
  let y := (onIntegers c.toRingEquiv).symm x
  have hy : y^m = 1 := by unfold y; rw [←map_pow,hu,map_one]
  have hx : (x:K) = (y:K)⁻¹ := by
    let i := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
    apply i.injective
    have hy' : c y = (x:K) := c.apply_symm_apply x.val
    rw [←hy',hc,map_inv₀]
    apply eq_inv_of_mul_eq_one_left
    apply RealLift.circle (NeZero.ne m)
    change i (inc K y) ^ m = 1
    rw [←map_pow,←map_pow,hy,map_one,map_one]
  change j (↑((ρ.symm z).val⁻¹)) = τ x
  rw [Units.val_inv_eq_inv_val,map_inv₀,h y hy z he,hx,map_inv₀]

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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

def Prescribed (r : GK K →* Matrix Y.W Y.W (ZMod n)) : Prop :=
    ∀ z : Frobenius K, z.v ∉ atPrime K m → z.v ∉ atPrime K n →
    ∀ {B : Type u} [Field B] [IsAlgClosed B]
      (f : kappa (point z.v) →+* B) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B),
      Compatible (point z.v) f (std.symm.toRingHom.comp Y.j) ρ θ →
      r z.φ⁻¹ = fermatEnd Y hG ρ (Primes.norm z.v)

variable {d : AlgebraicClosure K ≃+* AlgebraicClosure K}
    (hd : ∀ a, d (algebraMap K _ a) = algebraMap K _ (c a))
    (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)
    (r : GK K →* Matrix A.W A.W (ZMod n))

include hz hx hc ha hG in
theorem Prescribed.covariant (hr : IsLocallyConstant r) (C : Chebotarev K)
    (h : Prescribed A.projective θ hG r) (g : GK K) :
    conjBettiMod O A n * r g = r (ConjugateArtin.onGroup hd g) * conjBettiMod O A n := by
  let σ := ConjugateArtin.onGroup hd
  have hσ := hr.comp_continuous (ConjugateArtin.continuous_group hd)
  have hv := hr.prodMk hσ
  let S := atPrime K m ∪ atPrime K n
  have hS : S.Finite := (finite_modulus (NeZero.ne m) K).union (finite_modulus (NeZero.ne n) K)
  obtain ⟨z,hz',he⟩ := C.geometric hS (hv.isOpen_fiber (r g,r (σ g))) ⟨g,rfl⟩
  change (r z.φ⁻¹,r (σ z.φ⁻¹)) = (r g,r (ConjugateArtin.onGroup hd g)) at he
  have h₁ : z.v ∉ atPrime K m := fun h => hz' (.inl h)
  have h₂ : z.v ∉ atPrime K n := fun h => hz' (.inr h)
  let f := algebraMap (kappa (point z.v)) (AlgebraicClosure (kappa (point z.v)))
  have hb := (prime_root (red (point z.v)) (not_mem z.v h₁) hz).map_of_injective f.injective
  have ht := compatible_matching _ f (std.symm.toRingHom.comp A.j) θ hz hx hb rfl (not_mem _ h₁) ha
  let y : Frobenius K := ⟨_,_,_,ConjugateArtin.frobenius hd hc z⟩
  have hm : σ z.φ⁻¹ = y.φ⁻¹ := map_inv σ z.φ
  have hm' : Primes.norm y.v = Primes.norm z.v := BaseChange.Conjugation.norm_eq _ _
  rw [←(Prod.mk.inj he).1,←(Prod.mk.inj he).2,hm,h z h₁ h₂ _ _ ht,
    h y (transport_away h₁) (transport_away h₂) _ _ (compatible_transport _ _ _ hc z.v f ht),hm']
  exact conjBetti_fermat _ _ _ _ _ (fun z => by simp) _

end General
end Jacobi
end BUFM.PoleProof
end


end


-- PencilJReal
section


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

theorem extend_quadratic {G H R : Type*} [Group G] [Group H] [Monoid R]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    (i : H →* G) (hi : Topology.IsOpenEmbedding i) (hd : i.range.index = 2)
    (c : G) (hc : c ∉ i.range) (hcc : c*c = 1)
    (σ : H →* H) (hs : ∀ a, c * i a = i (σ a) * c)
    (r : H →* R) (hr : IsLocallyConstant r) (C : R) (hC : C*C = 1)
    (h : ∀ a, C * r a = r (σ a) * C) :
    ∃ t : G →* R, IsLocallyConstant t ∧ t c = C ∧ ∀ a, t (i a) = r a := by
  let a : G → H := Function.invFun i
  have ha : Function.LeftInverse a i := Function.leftInverse_invFun hi.injective
  have ig (x : H) : i x ∈ i.range := ⟨x,rfl⟩
  have ne (x : H) : i x * c ∉ i.range := by
    rw [Subgroup.mul_mem_iff_of_index_two hd]
    exact fun h => hc (h.mp (ig x))
  have split (x : G) : (∃ y, i y = x) ∨ (∃ y, i y * c = x) := by
    by_cases hx : x ∈ i.range
    · exact .inl hx
    have hh : x * c ∈ i.range := (Subgroup.mul_mem_iff_of_index_two hd).mpr (iff_of_false hx hc)
    obtain ⟨y,hy⟩ := hh
    exact .inr ⟨y,by rw [hy,mul_assoc,hcc,mul_one]⟩
  let f := fun x : G => if x ∈ i.range then r (a x) else r (a (x*c))*C
  have f₁ (x : H) : f (i x) = r x := by simp only [f,if_pos (ig x),ha x]
  have f₂ (x : H) : f (i x*c) = r x*C := by
    simp only [f,if_neg (ne x),mul_assoc,hcc,mul_one,ha x]
  have hf (u v : G) : f (u*v) = f u * f v := by
    rcases split u with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases split v with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [f₁,f₁,←map_mul,f₁,map_mul]
    · rw [f₁,f₂,←mul_assoc,←map_mul,f₂,map_mul,mul_assoc]
    · rw [f₂,f₁,mul_assoc,hs,←mul_assoc,←map_mul,f₂,map_mul,mul_assoc,mul_assoc,h]
    · rw [f₂,f₂,←mul_assoc,mul_assoc (i x),hs,←mul_assoc,←map_mul,
        mul_assoc,hcc,mul_one,f₁,map_mul]
      rw [←mul_assoc,mul_assoc (r x),h,←mul_assoc,mul_assoc,hC,mul_one]
  let t : G →* R := ⟨⟨f,by rw [←map_one i,f₁,map_one]⟩,hf⟩
  refine ⟨t,?_,?_,f₁⟩
  · apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
    intro x
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    have ho := hi.isOpenMap _ (hr.isOpen_fiber 1)
    refine ⟨_,?_,ho.preimage (show Continuous (fun z : G => z * y⁻¹) from
      continuous_id.mul continuous_const),⟨1,map_one r,by simp⟩⟩
    rintro z ⟨w,hw,he⟩
    change i w = z * y⁻¹ at he
    change r w = 1 at hw
    change t z = t x
    have hit : t (i w) = r w := f₁ _
    rw [←eq_mul_inv_iff_mul_eq.mp he,map_mul,hit,hw,one_mul]
    exact hy
  · change f c = C
    simpa only [map_one,one_mul] using f₂ 1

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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

include hz hx hj ha hr hn hD in
theorem origin_real (hm : 2 < m) (hcond : Indices.conductor m)
    (C : Chebotarev K) (Rq : RayAvatar.Quotient K (m^2*n)) :
    ∃ r : GK L →* Matrix A.W A.W (ZMod n), IsLocallyConstant r ∧
      (∀ t : GK L, realOn β t → r t = conjBettiMod O A n) ∧
      Prescribed A.projective θ hG (r.comp Q.emb) := by
  obtain ⟨r,h₁,h₂⟩ := origin_over hz hx A.projective hj θ ha hG hm hcond C Rq
  obtain ⟨c,hc⟩ := cm_involution hr hn hD
  obtain ⟨t,ht⟩ := real_origin β _ (hr _) rfl
  have htt : t*t = 1 := by
    apply AlgEquiv.ext
    intro a
    apply β.injective
    change β (actOn t (actOn t a)) = β a
    rw [ht,ht,star_star]
  have hne : t ∉ Q.emb.range := by
    intro he
    obtain ⟨x,hx⟩ := hn (β.comp Q.subfield.toRingHom)
    apply hx
    change star (β (Q.subfield x)) = β (Q.subfield x)
    rw [←ht,(Q.mem_range _).mp he]
  let d := ((Q.e.symm.trans (actOn t)).trans Q.e).toRingEquiv
  have hd' (a) : d (Q.e a) = Q.e (actOn t a) := by
    change Q.e (actOn t (Q.e.symm (Q.e a))) = _
    rw [AlgEquiv.symm_apply_apply]
  have hd (a : K) : d (algebraMap K _ a) = algebraMap K _ (c a) := by
    rw [←Q.over,hd',←Q.over]
    apply congrArg Q.e
    apply β.injective
    rw [ht]
    exact (hc (β.comp Q.subfield.toRingHom) a).symm
  let σ := ConjugateArtin.onGroup hd
  have hs (a : GK K) : t * Q.emb a = Q.emb (σ a) * t := by
    have hσ : t * Q.emb (σ a) = Q.emb a * t := by
      apply AlgEquiv.ext
      intro x
      apply Q.e.injective
      change Q.e (actOn t (actOn (Q.emb (σ a)) x)) = Q.e (actOn (Q.emb a) (actOn t x))
      rw [←hd',Q.compat,Q.compat,←hd']
      exact ConjugateArtin.commutes hd _ _
    calc t * Q.emb a = t * ((Q.emb a * t) * t) := by rw [mul_assoc (Q.emb a),htt,mul_one]
         _ = _ := by rw [←hσ,←mul_assoc,←mul_assoc,htt,one_mul]
  haveI := top_group (K:=L)
  obtain ⟨u,hu,he,hf⟩ := extend_quadratic Q.emb Q.open_embedding (Q.index.trans hD)
    t hne htt σ hs r h₁ (conjBettiMod O A n) (conjBettiMod_sq _ _ _)
    (Prescribed.covariant hz hx θ hG O A hc hd ha r h₁ C h₂)
  refine ⟨u,hu,?_,?_⟩
  · intro s hs
    have hh : s = t := by
      apply AlgEquiv.ext
      intro x
      exact β.injective ((hs x).trans (ht x).symm)
    exact hh.symm ▸ he
  · rwa [show u.comp Q.emb = r from MonoidHom.ext hf]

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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

theorem conductor_numbers (D : Numbers) : Indices.conductor D.m := by
  refine ⟨D.odd, Or.inr ⟨D.q,D.t,D.q_prime,D.t_prime,
    (Nat.coprime_primes D.q_prime D.t_prime).mpr ?_,D.q_prime.odd_of_ne_two ?_,
    D.t_prime.odd_of_ne_two ?_,rfl⟩⟩
  · intro he
    have h := D.first
    rw [he,D.second] at h
    have := D.degree
    omega
  · have := D.q_large
    omega
  · have := D.t_large
    omega

theorem away_pow {w : Place K} (hw : w ∉ atPrime K p) (a : ℕ) :
    w ∉ atPrime K (p^a) := by
  intro h
  apply pow_ne_zero a (not_mem w hw)
  rw [←Nat.cast_pow,←map_natCast (red (point w))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

attribute [local instance] PositiveBG.CharacterPair.atResidue

variable {z : K} (h : IsPrimitiveRoot z m) (U : Central.Marking K m e) (hp : ¬p ∣ m) (a : ℕ)

set_option maxHeartbeats 2900000
include hr hn hD in
theorem origin_numbers (hm : 2 < m) (hcond : Indices.conductor m)
    (C : Chebotarev K) (Rq : RayAvatar.Quotient K (m^2*p^a)) :
    ∃ r : GK L →* Matrix U.W U.W (ZMod (p^a)), IsLocallyConstant r ∧
      (∀ t : GK L, realOn β t → r t = conjBettiMod O U (p^a)) ∧
      ∀ z : Frobenius K, z.v ∉ atPrime K p → ∀ hv : z.v ∉ atPrime K m,
        haveI := res_max z.v
        r (Q.emb z.φ⁻¹) = fermatEnd U.projective (reduced_unit h J hp a)
          (matchRoots (Orientation.tag_primitive h hv) (anchor_primitive h)).symm (Primes.norm z.v) := by
  let θ : K →ₐ[ℚ] Cplx.{u} := (std.symm.toRingHom.comp U.j).toRatAlgHom
  let hu := Orientation.unit_primitive h
  let hG := reduced_unit h J hp a
  obtain ⟨r,hl,hc,he⟩ := origin_real hu h ((Fintype.card_congr e).symm.trans U.U.card)
    θ hG O U Q β hr hn hD rfl hm hcond C Rq
  refine ⟨r,hl,hc,?_⟩
  intro f hw hv
  haveI := res_max f.v
  let π := algebraMap (residueAt f.v) (AlgebraicClosure (residueAt f.v))
  exact he f hv (away_pow hw a) π _
    (compatible_matching (point f.v) π (std.symm.toRingHom.comp U.j) θ hu h (Orientation.tag_primitive h hv) rfl (not_mem _ hv) rfl)

end General
end Jacobi
end BUFM.PoleProof
end



end


-- PencilJEven
section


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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

theorem primitive_nonreal (hm : 2 < m) {u : K} (h : IsPrimitiveRoot u m) : Nonreal K := by
  intro φ
  refine ⟨u,?_⟩
  intro he
  have hx := h.map_of_injective φ.injective
  have h₂ : (φ u)^2 = 1 := by
    have hy := RealLift.circle (NeZero.ne m) _ hx.pow_eq_one
    rw [he] at hy
    exact (sq _).trans hy
  exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) (hx.dvd_of_pow_eq_one 2 h₂))

open IntermediateField Polynomial

include hr in
theorem root_extension (hm : 2 < m) (ht : RootTrace m L) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra L K),
      Nonreal K ∧ finrank L K = 2 ∧ ∃ ξ : K, IsPrimitiveRoot ξ m := by
  obtain ⟨z,hz,a,ha⟩ := ht
  let K := L⟮z⟯
  have hi := Algebra.IsIntegral.isIntegral (R:=L) z
  letI : FiniteDimensional L K := IntermediateField.adjoin.finiteDimensional hi
  letI : NumberField K := NumberField.of_module_finite L K
  let y : K := ⟨z,mem_adjoin_simple_self L z⟩
  have hy := IsPrimitiveRoot.of_map_of_injective (ζ:=y) (f:=K.val) hz K.val.injective
  refine ⟨K,inferInstance,inferInstance,inferInstance,primitive_nonreal hm hy,?_,y,hy⟩
  have h₁ : finrank L K ≠ 1 := by
    intro h
    have hz' : z ∈ (⊥ : IntermediateField L (AlgebraicClosure L)) :=
      (IntermediateField.finrank_eq_one_iff.mp h) ▸ (show z ∈ K from mem_adjoin_simple_self L z)
    obtain ⟨t,ht⟩ := IntermediateField.mem_bot.mp hz'
    have hq := IsPrimitiveRoot.of_map_of_injective (ζ:=t) (f:=algebraMap L (AlgebraicClosure L))
      (ht.symm ▸ hz) (algebraMap L _).injective
    let i := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨b,hb⟩ := primitive_nonreal hm hq i
    exact hb (hr i b)
  have h₂ : finrank L K ≤ 2 := by
    let P : Polynomial L := X^2 - C a * X + 1
    have hp : P ≠ 0 := by
      intro he
      have eq : P.eval 0 = 1 := by simp [P]
      rw [he,eval_zero] at eq
      exact zero_ne_one eq
    have hc : aeval z P = 0 := by
      simp only [P,map_add,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C,ha]
      rw [add_mul,inv_mul_cancel₀ (hz.ne_zero (NeZero.ne _)),sq]
      ring
    have hu : P.natDegree ≤ 2 := by
      apply natDegree_add_le_of_degree_le
      · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (natDegree_mul_le.trans (by simp))
      · simp
    rw [show finrank L K = _ from IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero L z hp hc)).trans hu
  have := Module.finrank_pos (R:=L) (M:=K)
  omega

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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

def lifted_red (hw : w.w = Q.transfer z.w) :
    kappa (point w.v) →+* Mirror.geometric z :=
  Ideal.Quotient.lift _ ((Fermat.reduce z).comp (extInt (Q.subfield.toRingHom.toRatAlgHom))) (by
    intro x hx
    obtain ⟨b,hb,he⟩ := (w.frob.1.2 x).mp hx
    rw [hw,Q.transfer_mem] at hb
    have eq : Q.integers.symm b = extInt Q.subfield.toRingHom.toRatAlgHom x := by
      apply Subtype.ext
      change Q.e.symm b.val = Q.e.symm (algebraMap K _ x.val)
      exact congrArg Q.e.symm he
    rw [eq] at hb
    change Mirror.up z (Ideal.Quotient.mk _ _) = 0
    exact (congrArg (Mirror.up z) (Ideal.Quotient.eq_zero_iff_mem.mpr hb)).trans (map_zero _))

variable {ω : AlgebraicClosure L} (hω : IsPrimitiveRoot ω m)
    (j₀ : AlgebraicClosure L →+* Cplx.{u})

theorem compatible_above (hv : z.v ∉ atPrime L m) :
    Compatible (point w.v) (lifted_red Q hw) j₀
      (MulEquiv.ofBijective (redHom z (RingHom.id _)) (red_bijective z _ hω hv))
      (j₀.comp Q.subfield.toRingHom).toRatAlgHom := by
  intro x hx t ht
  have hu : Q.subfield x ^ m = 1 := by
    change Q.subfield (inc K x) ^ m = 1
    rw [←map_pow,←map_pow,hx,map_one,map_one]
  have hn : Q.subfield x ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne m)] at hu
    exact zero_ne_one hu
  let y : rootsOfUnity m (AlgebraicClosure L) :=
    ⟨Units.mk0 _ hn,Units.ext hu⟩
  let ρ := MulEquiv.ofBijective (redHom z (RingHom.id _)) (red_bijective z _ hω hv)
  have he : t = ρ y := Subtype.ext (Units.ext ht)
  change j₀ (ρ.symm t).val.val = _
  rw [he,MulEquiv.symm_apply_apply]
  rfl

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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

variable {ξ₀ : K} (hξ : IsPrimitiveRoot ξ₀ m)
include hr hn hD hξ in
theorem fix_lift (hm : 2 < m) (z : Frobenius L) (hf : fixesRoots m z.φ⁻¹) :
    ∃ w : Frobenius K, w.w = Q.transfer z.w ∧ Reduction.below L w.v = z.v ∧
      Primes.norm w.v = Primes.norm z.v ∧ Q.emb w.φ⁻¹ = z.φ⁻¹ := by
  have he : z.φ⁻¹ ∈ Q.emb.range := by
    rw [← quadraticSign_ker Q hD]
    by_contra h
    let t : rootsOfUnity m K :=
      ⟨Units.mk0 ξ₀ (hξ.ne_zero (NeZero.ne _)),Units.ext hξ.pow_eq_one⟩
    have hy := invert_root Q hr hn hD (g:=z.φ⁻¹) h t
    change actOn z.φ⁻¹ (Q.subfield ξ₀) = Q.subfield (t.val⁻¹).val at hy
    rw [hf (Q.subfield ξ₀) (hξ.map_of_injective Q.subfield.injective).pow_eq_one] at hy
    have hi : ξ₀ = ξ₀⁻¹ := (Q.subfield.injective hy).trans (Units.val_inv_eq_inv_val t.val)
    have h₂ : ξ₀^2 = 1 := by
      rw [sq]
      exact (congrArg (ξ₀ * ·) hi).trans (mul_inv_cancel₀ (hξ.ne_zero (NeZero.ne _)))
    exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) (hξ.dvd_of_pow_eq_one 2 h₂))
  obtain ⟨a,ha⟩ := he
  obtain ⟨f,hf,hv,hq,hφ⟩ := RelativeFrobenius.lift Q z ha
  exact ⟨f,hf,hv,hq,by rw [hφ,ha]⟩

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

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

variable (U : Central.Marking (AlgebraicClosure L) m e)
    (hp : ¬ p ∣ m) (a : ℕ)
set_option maxHeartbeats 3600000
include hr in
theorem origin_trace (ht : RootTrace m L) (hm : 2 < m) (hcond : Indices.conductor m)
    (C : ∀ K : Type u, ∀ [Field K] [NumberField K], Chebotarev K)
    (R : RayAvatar.Reciprocity.{u}) :
    ∃ r : GK L →* Matrix U.W U.W (ZMod (p^a)), IsLocallyConstant r ∧
      (∀ t : GK L, realOn β t → r t = conjBettiMod O U (p^a)) ∧
      ∀ z : Frobenius L, z.v ∉ atPrime L p → ∀ hv : z.v ∉ atPrime L m, fixesRoots m z.φ⁻¹ →
        let φ := RingHom.id (AlgebraicClosure L)
        let ρ := MulEquiv.ofBijective (redHom z φ) (red_bijective z φ ht.choose_spec.1 hv)
        r z.φ⁻¹ = fermatEnd U.projective (reduced_unit ht.choose_spec.1 J hp a)
          ρ (Primes.norm z.v) := by
  obtain ⟨K,hK,hK',halg,hn,hD,ξ,hξ⟩ := root_extension hr hm ht
  let Q := FieldView.choose L K
  let j₀ : AlgebraicClosure L →+* Cplx.{u} := std.symm.toRingHom.comp U.j
  let θ := (j₀.comp Q.subfield.toRingHom).toRatAlgHom
  let hG := reduced_unit ht.choose_spec.1 J hp a
  obtain ⟨Rq⟩ := R K (m^2*p^a) (mul_ne_zero (pow_ne_zero _ (NeZero.ne m)) (pow_ne_zero _ (NeZero.ne p)))
  obtain ⟨r,hl,hc,he⟩ := origin_real (Orientation.unit_primitive hξ) (hξ.map_of_injective Q.subfield.injective)
    ((Fintype.card_congr e).symm.trans U.U.card) θ hG O U Q β hr hn hD rfl hm hcond (C K) Rq
  refine ⟨r,hl,hc,?_⟩
  intro z hz hv hf
  obtain ⟨w,hw,hb,hq,hφ⟩ := fix_lift Q hr hn hD hξ hm z hf
  have hm' := he w (awayAbove hb hv) (away_pow (awayAbove hb hz) a)
    (lifted_red Q hw) _ (compatible_above Q hw ht.choose_spec.1 j₀ hv)
  rw [MonoidHom.comp_apply,hφ,hq] at hm'
  exact hm'

end General
end Jacobi
end BUFM.PoleProof
end


end


-- PencilRHRestrict
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Restriction
open Polynomial
variable {K : Type u} [Field K] [Algebra L K] [FiniteDimensional L K]
    (R : Base L m) (T : Base K m)

def extend : R.R →+* T.R := Coords.change m R.R T.R (algebraMap L K)

theorem extendConstant (a : L) :
    extend R T (algebraMap L R.R a) = algebraMap K T.R (algebraMap L K a) := by
  rw [IsScalarTower.algebraMap_apply L L[X] R.R,IsScalarTower.algebraMap_apply K K[X] T.R]
  change Coords.change m R.R T.R (algebraMap L K) (algebraMap L[X] R.R (Polynomial.C a)) = _
  rw [Coords.change_poly,Polynomial.map_C]
  rfl

theorem extendVar :
    extend R T (ComplexPoints.parameter R) = ComplexPoints.parameter T := by
  rw [extend,ComplexPoints.parameter,ComplexPoints.parameter,Coords.change_poly,Polynomial.map_X]

def incl : K →+* (R.R ⊗[L] K) := Algebra.TensorProduct.includeRight.toRingHom

def back : T.R →+* (R.R ⊗[L] K) :=
  IsLocalization.Away.lift ((Polynomial.X:K[X])^m-1)
    (g:=Polynomial.eval₂RingHom (incl R) (algebraMap R.R _ (ComplexPoints.parameter R))) (by
      rw [map_sub,map_pow,map_one,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
      simpa only [map_sub,map_pow,map_one,ComplexPoints.parameter] using
        (IsLocalization.Away.algebraMap_isUnit (S:=R.R) ((Polynomial.X:L[X])^m-1)).map
          (algebraMap R.R (R.R ⊗[L] K)))

theorem backPoly (p : K[X]) : back R T (algebraMap K[X] T.R p) =
    p.eval₂ (incl R) (algebraMap R.R _ (ComplexPoints.parameter R)) :=
  IsLocalization.Away.lift_eq _ _ _

theorem backConstant (a : K) : back R T (algebraMap K T.R a) = incl R a := by
  rw [IsScalarTower.algebraMap_apply K K[X] T.R]
  change back R T (algebraMap K[X] T.R (Polynomial.C a)) = _
  rw [backPoly,Polynomial.eval₂_C]

theorem backVar :
    back R T (ComplexPoints.parameter T) = algebraMap R.R _ (ComplexPoints.parameter R) := by
  rw [ComplexPoints.parameter,backPoly,Polynomial.eval₂_X]

theorem backOver : (back R T).comp (extend R T) = algebraMap R.R _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((Polynomial.X:L[X])^m-1))
  apply Polynomial.ringHom_ext
  · intro a
    have hc : algebraMap L[X] R.R (Polynomial.C a) = algebraMap L R.R a :=
      (IsScalarTower.algebraMap_apply L L[X] R.R a).symm
    rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,hc,extendConstant,backConstant]
    exact (Algebra.TensorProduct.includeRight.commutes a).trans
      (IsScalarTower.algebraMap_apply L R.R (R.R ⊗[L] K) a)
  · exact (congrArg (back R T) (extendVar R T)).trans (backVar R T)

end Restriction

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Restriction
open Polynomial
variable {K : Type u} [Field K] [Algebra L K] [FiniteDimensional L K]
    (R : Base L m) (T : Base K m)

local instance extendAlg : Algebra R.R T.R := (extend R T).toAlgebra

local instance baseAlg : Algebra L T.R := Algebra.compHom T.R (algebraMap L K)

local instance baseTower : IsScalarTower L K T.R := IsScalarTower.of_algebraMap_eq' rfl

local instance extendTower : IsScalarTower L R.R T.R :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => (extendConstant R T a).symm)

def forward : R.R ⊗[L] K →ₐ[R.R] T.R :=
  Algebra.TensorProduct.lift (Algebra.ofId R.R T.R) (IsScalarTower.toAlgHom L K T.R)
    (fun _ _ => Commute.all _ _)

theorem forwardConstant (a : K) : forward R T (incl R a) = algebraMap K T.R a :=
  DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight
    (Algebra.ofId R.R T.R) (IsScalarTower.toAlgHom L K T.R) (fun _ _ => Commute.all _ _)) a

def backward : T.R →ₐ[R.R] R.R ⊗[L] K :=
  { back R T with commutes' := fun a => DFunLike.congr_fun (backOver R T) a }

theorem left : (backward R T).comp (forward R T) = AlgHom.id _ _ := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro x
    change backward R T (forward R T (algebraMap R.R _ x)) = algebraMap R.R _ x
    rw [AlgHom.commutes,AlgHom.commutes]
  · apply AlgHom.ext
    intro x
    change back R T (forward R T (incl R x)) = incl R x
    rw [forwardConstant,backConstant]

theorem right : (forward R T).comp (backward R T) = AlgHom.id _ _ := by
  suffices he : ((forward R T).comp (backward R T)).toRingHom =
      (AlgHom.id R.R T.R).toRingHom from AlgHom.ext fun x => DFunLike.congr_fun he x
  apply IsLocalization.ringHom_ext (Submonoid.powers ((Polynomial.X:K[X])^m-1))
  apply Polynomial.ringHom_ext
  · intro x
    change forward R T (back R T (algebraMap K[X] T.R (Polynomial.C x))) =
      algebraMap K[X] T.R (Polynomial.C x)
    rw [backPoly,Polynomial.eval₂_C,forwardConstant]
    exact IsScalarTower.algebraMap_apply K K[X] T.R x
  · change forward R T (back R T (ComplexPoints.parameter T)) = ComplexPoints.parameter T
    rw [backVar,AlgHom.commutes]
    exact extendVar R T

def equivalence : R.R ⊗[L] K ≃ₐ[R.R] T.R :=
  AlgEquiv.ofAlgHom (forward R T) (backward R T) (right R T) (left R T)

theorem constantFinite : Module.Finite R.R T.R ∧ Module.Flat R.R T.R ∧ Algebra.Etale R.R T.R := by
  haveI : Algebra.Etale L K :=
    ⟨Algebra.FormallyEtale.of_isSeparable L K,
      (Algebra.FinitePresentation.of_finiteType).mp inferInstance⟩
  let e := equivalence R T
  exact ⟨Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.surjective,
    Module.Flat.of_linearEquiv e.symm.toLinearEquiv,Algebra.Etale.of_equiv e⟩

end Restriction

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Restriction
open Polynomial
variable {K : Type u} [Field K] [Algebra L K] [FiniteDimensional L K]
    (R : Base L m) (T : Base K m)

attribute [local instance] extendAlg baseAlg baseTower extendTower

variable {T} (A : CoverOn T)

def forget {K : Type u} [Field K] [Algebra L K] [FiniteDimensional L K]
    {T : Base K m} (A : CoverOn T) : CoverOn R := by
  letI := (constantFinite R T).1
  letI := (constantFinite R T).2.1
  letI := (constantFinite R T).2.2
  letI := Algebra.compHom A.A (extend R T)
  letI : IsScalarTower R.R T.R A.A := IsScalarTower.of_algebraMap_eq' rfl
  letI : Module.Finite R.R A.A := Module.Finite.trans T.R A.A
  letI := Module.Flat.trans R.R T.R A.A
  letI := Algebra.Etale.comp R.R T.R A.A
  exact ⟨A.A⟩

theorem constants (a : L) :
    algebraMap L (forget R A).A a = algebraMap K A.A (algebraMap L K a) := by
  change algebraMap T.R A.A (extend R T (algebraMap L R.R a)) = _
  rw [extendConstant]
  rfl

theorem variable_eq :
    algebraMap R.R (forget R A).A (ComplexPoints.parameter R) =
      algebraMap T.R A.A (ComplexPoints.parameter T) :=
  congrArg (algebraMap T.R A.A) (extendVar R T)

variable {a : L →+* ℂ} {b : K →+* ℂ} (h : b.comp (algebraMap L K) = a)

def into (h : b.comp (algebraMap L K) = a) (y : Point b A) : Point a (forget R A) where
  value := y.value
  over t := by
    rw [constants]
    exact (y.over _).trans (DFunLike.congr_fun h t)

theorem into_inj : Injective (into R A h) :=
  fun _ _ e => Point.ext fun r => congrArg (fun z => z.value r) e

theorem into_cont : Continuous (into R A h) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun w => Point.at_element (B:=A) (b:=b) w

theorem into_coord (y : Point b A) : (into R A h y).coord = y.coord :=
  congrArg y.value (variable_eq R A)


abbrev atComplex (a : L →+* ℂ) (B : CoverOn R) :=
  Cuts.Fibre (Point.project (B:=B) (b:=a) (Compass.roots m)) 0

def zeroEmbed (h : b.comp (algebraMap L K) = a) :
    atComplex T b A ↪ atComplex R a (forget R A) where
  toFun z := ⟨into R A h z.val, (into_coord R A h z.val).trans z.prop⟩
  inj' _ _ e := Subtype.ext (into_inj R A h (congrArg Subtype.val e))

theorem zeroEmbed_turn [NumberField K] (i : RootIndex.{u} m) (z : atComplex T b A) :
    (partition.{u} m).meridian (Compass.analytic_on a (forget R A)).1 (Equiv.refl _) i
      (zeroEmbed R A h z) = zeroEmbed R A h
      ((partition.{u} m).meridian (Compass.analytic_on b A).1 (Equiv.refl _) i z) :=
  (partition.{u} m).transport (Compass.analytic_on b A).1 (Compass.analytic_on a (forget R A)).1
    (Equiv.refl _) (Equiv.refl _) (into R A h) (into_cont R A h)
    (fun y => Subtype.ext (into_coord R A h y)) (zeroEmbed R A h) (fun _ => rfl) i z

end Restriction

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end


end


-- PencilRHFree
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Action
variable {G : Type u} [Group G] [TopologicalSpace G]
    {I : Type v} {c : I → G} {Y : Type u} (ρ : G →* Equiv.Perm Y)

theorem represent (hρ : ∀ y, IsLocallyConstant (fun g => ρ g y))
    (hd : DenseRange (Subgroup.closure (Set.range c)).subtype)
    (i : X → Y) (τ : I → Equiv.Perm X)
    (he : ∀ j x, ρ (c j) (i x) = i (τ j x)) :
    ∀ g : G, ∃ s : Equiv.Perm X, ∀ x, ρ g (i x) = i (s x) := by
  let H : Subgroup G := {
    carrier := {g | ∃ s : Equiv.Perm X, ∀ x, ρ g (i x) = i (s x)}
    one_mem' := ⟨1,fun x => by rw [map_one];rfl⟩
    mul_mem' := by
      rintro g h ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨s*t,fun x => by rw [map_mul,Equiv.Perm.mul_apply,ht,hs];rfl⟩
    inv_mem' := by
      rintro g ⟨s,hs⟩
      refine ⟨s⁻¹,fun x => (ρ g).injective ?_⟩
      rw [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,hs]
      exact congrArg i (s.apply_symm_apply x).symm }
  have hh : Subgroup.closure (Set.range c) ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨τ j,he j⟩
  intro g
  have hs : ∀ᶠ g' in 𝓝 g, ∀ x, ρ g' (i x) = ρ g (i x) :=
    eventually_all.mpr fun x => (hρ _).eventually_eq _
  obtain ⟨U,hU,hg,hU'⟩ := mem_nhds_iff.mp hs
  obtain ⟨g',hg'⟩ := hd.exists_mem_open hg ⟨_,hU'⟩
  obtain ⟨s,hs⟩ := hh g'.prop
  exact ⟨s,fun x => ((hU hg') x).symm.trans (hs x)⟩

theorem restrict (hρ : ∀ y, IsLocallyConstant (fun g => ρ g y))
    (hd : DenseRange (Subgroup.closure (Set.range c)).subtype)
    (i : X → Y) (hi : Injective i) (τ : I → Equiv.Perm X)
    (he : ∀ j x, ρ (c j) (i x) = i (τ j x)) :
    ∃ σ : G →* Equiv.Perm X, (∀ x, IsLocallyConstant (fun g => σ g x)) ∧ ∀ j, σ (c j) = τ j := by
  choose s hs using represent ρ hρ hd i τ he
  let σ : G →* Equiv.Perm X := {
    toFun := s
    map_one' := by
      ext x
      apply hi
      rw [←hs,map_one]
      rfl
    map_mul' := by
      intro g h
      ext x
      apply hi
      rw [←hs,Equiv.Perm.mul_apply,←hs,←hs,map_mul]
      rfl }
  refine ⟨σ,fun x => (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_,?_⟩
  · filter_upwards [(hρ (i x)).eventually_eq g] with h hh
    exact hi ((hs h x).symm.trans (hh.trans (hs g x)))
  · intro j
    exact Equiv.ext fun x => hi ((hs _ x).symm.trans (he j x))

end Action

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open PurityModel Restriction
variable (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (A : CoverOn (chosen L m))

theorem onto {b c : L →+* ℂ} (e : b = c) {Y : Type (u+1)}
    (l : Y ≃ atComplex (chosen L m) b A)
    (j : Y → atComplex (chosen L m) c A)
    (hj : ∀ x a, (l x).val.value a = (j x).val.value a) : Surjective j := by
  subst c
  intro z
  obtain ⟨y,rfl⟩ := l.surjective z
  exact ⟨y,Subtype.ext (Point.ext fun t => (hj y t).symm)⟩

include P hm in
theorem bijection : Bijective (PencilCheck.complexZero β (A:=A)) := by
  let H := analyticView P β hm
  have hs := onto A (Compass.position P (Compass.analytic β m) hm).ground_eq
    (H.origin A) (fun x => PencilCheck.complexZero β (P.paths.zero.atPoint A x))
    (Compass.positioned P (Compass.analytic β m) hm A)
  exact ⟨zero_inj β A,fun z => by
    obtain ⟨x,hx⟩ := hs z
    exact ⟨_,hx⟩⟩

abbrev gen : RootIndex.{u} m → P.pr.ker :=
  (analyticView P β hm).realize.global P

def onZero : P.Γ →* Equiv.Perm A.atZero :=
  pullback (fibre (chosen L m)) P.identify (P.paths.fromZero A)

theorem gen_action (i : RootIndex.{u} m) (x : A.atZero) :
    (partition.{u} m).meridian ((Compass.analytic_on (Compass.baseMap β) A).1)
      (Equiv.refl _) i (PencilCheck.complexZero β x) =
    PencilCheck.complexZero β (onZero P A (gen P β hm i) x) := by
  have h := turn_at_zero P β hm i (P.paths.fromZero A x)
  have he : P.paths.zero.atPoint A (P.paths.fromZero A x) = x :=
    (P.paths.zero.atPoint A).apply_symm_apply x
  rw [he] at h
  refine h.trans (congrArg (PencilCheck.complexZero β) ?_)
  let H := (analyticView P β hm).realize
  change P.paths.zero.atPoint A (H.act i A (P.paths.fromZero A x)) =
    (P.paths.fromZero A).symm (P.identify (P.identify.symm (H.loop i)) • P.paths.fromZero A x)
  rw [P.identify.apply_symm_apply]
  rfl

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open PurityModel Restriction
variable (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (A : CoverOn (chosen L m))

theorem geometric (τ : RootIndex.{u} m → Equiv.Perm X) :
    ∃ ρ : P.pr.ker →* Equiv.Perm X, (∀ x, IsLocallyConstant (fun g => ρ g x)) ∧
      ∀ i, ρ (gen P β hm i) = τ i := by
  obtain ⟨K,_,_,e,B,j,he,-,hb⟩ := meridians β τ
  have hc : (Compass.baseMap e).comp (algebraMap L K) = Compass.baseMap β := by
    rw [he]
    exact RingHom.ext fun x => congrArg β (K.val.commutes x)
  let A := Restriction.forget (chosen L m) B
  let J := Equiv.ofBijective _ (bijection P β hm A)
  let u := zeroEmbed (chosen L m) B hc
  let t := fun x => PencilCheck.complexZero e (j x)
  let v := fun x => J.symm (u (t x))
  have hi : Injective v := J.symm.injective.comp
    (u.injective.comp ((zero_inj e B).comp j.injective))
  let σ := (onZero P A).comp P.pr.ker.subtype
  have hσ (a : A.atZero) : IsLocallyConstant (fun g => σ g a) :=
    (locallyConstant (fibre (chosen L m)) P.identify (P.paths.fromZero A) a).comp_continuous
      continuous_subtype_val
  refine Action.restrict σ hσ (Connects.dense (P:=P) (c:=gen P β hm) ((analyticView P β hm).realize.connects P)) v hi τ ?_
  intro i x
  apply J.injective
  change PencilCheck.complexZero β (onZero P A (gen P β hm i) (v x)) = J (v (τ i x))
  rw [←gen_action]
  have hv (a) : J (v a) = u (t a) := J.apply_symm_apply _
  rw [show PencilCheck.complexZero β (v x) = u (t x) from hv _,hv]
  exact (zeroEmbed_turn (chosen L m) B hc i (t x)).trans (congrArg u (hb i x))

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open PurityModel Restriction
variable (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (A : CoverOn (chosen L m))

theorem dense_gen : DenseRange (Subgroup.closure (Set.range (gen P β hm))).subtype :=
  Connects.dense (P:=P) (c:=gen P β hm) ((analyticView P β hm).realize.connects P)

theorem unique {M : Type v} [Group M] {ρ η : P.pr.ker →* M}
    (hr : IsLocallyConstant ρ) (hs : IsLocallyConstant η)
    (h : ∀ i, ρ (gen P β hm i) = η (gen P β hm i)) :
    ρ = η := by
  have he : Set.EqOn ρ η (Set.range (gen P β hm)) := by
    rintro _ ⟨i,rfl⟩
    exact h i
  apply MonoidHom.ext
  intro g
  have hcl : IsClosed {g | ρ g = η g} := by
    convert (hr.comp₂ hs (· * ·⁻¹)).isClosed_fiber 1 using 1
    ext
    exact mul_inv_eq_one.symm
  exact (dense_gen P β hm).induction_on g hcl (fun a => MonoidHom.eqOn_closure he a.prop)

theorem local_of_each {G : Type u} [TopologicalSpace G] {f : G → Equiv.Perm X}
    (h : ∀ x, IsLocallyConstant (fun g => f g x)) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [eventually_all.mpr (fun x => (h x).eventually_eq g)] with y hy
  exact Equiv.ext hy

theorem free_permutations (τ : RootIndex.{u} m → Equiv.Perm X) :
    ∃! ρ : P.pr.ker →* Equiv.Perm X, IsLocallyConstant ρ ∧ ∀ i, ρ (gen P β hm i) = τ i := by
  obtain ⟨ρ,hρ,he⟩ := geometric P β hm τ
  exact ⟨ρ,⟨local_of_each hρ,he⟩,fun η h => unique P β hm h.1 (local_of_each hρ)
    (fun i => (h.2 i).trans (he i).symm)⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end


end
