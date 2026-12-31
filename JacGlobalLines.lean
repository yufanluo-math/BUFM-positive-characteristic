import CoreBatch19351



/-! # Fermat eigenspaces after extension of the field of definition

Only the symmetry subgroup needs to commute with the change of path.
All unramified factors are restricted using the actual residue degree. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
variable {N : Type u} [Field N] [NumberField N] [Algebra N K]
    (D : FieldView N K) (z : Primes.Frobenius K) (hz : Primes.below z.v = p)
    (μ : GK N →* ℤ_[p]ˣ) (n : ℕ) (a : ℤ_[p]ˣ)

theorem twisted_comp (g : GK K) :
    twisted (μ.comp D.emb) n g = twisted μ n (D.emb g) := by
  simp only [twisted,MonoidHom.mul_apply,MonoidHom.pow_apply,MonoidHom.comp_apply,D.cyclotomic]

include hz in
theorem below_is_p : Primes.below (Reduction.below N z.v) = p := by
  by_contra he
  apply Primes.below_ne.mp he
  change algebraMap (𝓞 N) (𝓞 K) (p:𝓞 N) ∈ z.v.val
  rw [map_natCast]
  exact (not_iff_not.mp Primes.below_ne).mp hz

theorem full_unramified
    (hi : ∀ f : Primes.Frobenius N, f.v = Reduction.below N z.v →
      ∀ g, InertiaAt f.w g → twisted μ n g = 1)
    (w : RootIdeal N) (hw : Above w (Reduction.below N z.v))
    (g : GK N) (hg : InertiaAt w g) : twisted μ n g = 1 := by
  obtain ⟨φ,hφ⟩ := IntegralLevels.frobenius _ w hw
  exact hi ⟨_,w,φ,hφ⟩ rfl g hg

variable [Algebra ℤ_[p] E]
include hz in
theorem power_comp (_i : ℤ_[p] →+* E)
    (hd : ∀ f : Primes.Frobenius N, f.v = Reduction.below N z.v →
       (∀ g, InertiaAt f.w g → twisted μ n g = 1) ∧
       twisted μ n f.φ⁻¹ = a ^ Nat.log p (Primes.norm f.v)) :
    (∀ g, InertiaAt z.w g → twisted (μ.comp D.emb) n g = 1) ∧
    twisted (μ.comp D.emb) n z.φ⁻¹ = a ^ Nat.log p (Primes.norm z.v) := by
  have hi := full_unramified z μ n (fun f hf => (hd f hf).1)
  constructor
  · intro g hg
    rw [twisted_comp]
    exact hi _ (D.above_below z.frob.1) _ (by rw [D.inert,D.transfer_back]; exact hg)
  · obtain ⟨f,d,_,hf,he,hdown⟩ := RelativeFrobenius.downstairs D z
    let r := (scalar p E).comp (twisted μ n)
    have hu : Primes.Unramified r f.v := by
      rw [hf]
      intro w hw g hg
      rw [MonoidHom.comp_apply,hi w hw g hg,map_one]
    have hq := hdown r hu
    have h₁ : Primes.below f.v = p := by rw [hf]; exact below_is_p z hz
    have h₂ : Nat.log p (Primes.norm z.v) = Nat.log p (Primes.norm f.v) * d := by
      have ht := calc
        p ^ (Nat.log p (Primes.norm f.v) * d) = (p ^ Nat.log p (Primes.norm f.v))^d := pow_mul _ _ _
        _ = Primes.norm z.v := by rw [norm_from_log _ h₁,he]
      rw [← ht,Nat.log_pow (Fact.out : p.Prime).one_lt]
    rw [twisted_comp,h₂,pow_mul,← (hd f hf).2,← map_pow]
    exact (Units.map_injective (f:=(algebraMap ℤ_[p] E).toMonoidHom)
      (Coefficient.injective _)) hq

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
variable {J N L : Type u} [Fintype J] [Field N] [Field L]
    {m : ℕ} [NeZero m] {ζ : N} (hz : IsPrimitiveRoot ζ m)
    (Y : Lattice N J m) (β : ℚ_[p] →+* L) (j : N →+* L) (hs : m ∣ p-1)
open General
variable [NumberField N] [Algebra ℤ_[p] E] (τ : N →ₐ[ℚ] E)
    (σ : L →+* E) (hσ : ∀ a, σ (β a) = coeff (algebraMap ℤ_[p] E) a)
    (hτ : ∀ a, σ (j a) = τ a)
    (ho : Odd m) (hc : Fintype.card J = m)

variable [Algebra N K] (D : FieldView N K)
    (z : Primes.Frobenius K) (hv : Primes.below z.v = p)
    [TopologicalSpace E] [T2Space E] [IsTopologicalRing E] [Algebra.IsAlgebraic ℤ_[p] E]
    (A : AdicField (algebraMap ℤ_[p] E)) (hA : RayAvatar.SmallBalls A) (P : AdicPlace p E)
    (hP : P.atField τ.toRingHom = Reduction.below N z.v)
    (hm : 2 < m) (hcnd : General.Indices.conductor m)


include hσ ho hc hv hA hP hm hcnd in
theorem transfer_line (t : Characters J m) (μ : GK N →* ℤ_[p]ˣ)
    (hμc : Continuous μ) (hμ : matching (ideal_jac τ t.prop.2) μ (bad N p m)) :
    let b := β.comp (down p).toRingHom
    let y := Section.splitScalar b j hs (Section.splitData_exists b j hs hz).choose t
    ∃ a : ℤ_[p]ˣ, characterAt (z:=z) (unram z (μ.comp D.emb) (Ground.index t).toNat) a ∧
      down p y = Ordinary.eigenvalue a (Ground.index t).toNat := by
  intro b y
  let f₀ := reference (Reduction.below N z.v)
  have h₀ : P.atField τ.toRingHom = f₀.v := hP
  let hξ := integral_primitive hz
  obtain ⟨B,hB⟩ := choose_maps (K:=N) P
  have h := corrected_values B (reciprocity (imaginary hξ hm)) A hA hB hξ hs hc t hm hcnd
    (density N) μ hμ hμc (bad_finite N p m)
  have e := congrArg Units.val (h f₀ h₀).2
  have hp := power_split b j hs σ (fun a => hσ (down p a))
    _ (Section.splitData_exists b j hs hz).choose_spec t f₀ h₀ hξ ho hc
  unfold at_power at hp
  rw [shifted_value,hp] at e
  obtain ⟨a,ha,hy⟩ := split_unit (down p y) _ (v:=f₀.v) (below_is_p z hv) (Ground.index t).toNat e
  refine ⟨a,?_,hy⟩
  have hall (f : Primes.Frobenius N) (hf : f.v = Reduction.below N z.v) :=
    h f (hP.trans hf.symm)
  obtain ⟨hi,hf⟩ := power_comp D z hv μ (Ground.index t).toNat a (algebraMap ℤ_[p] E)
    (fun f hf => ⟨(hall f hf).1,by
      apply scalar_injective (E:=E)
      rw [(hall f hf).2,hf]
      change _ = scalar p E (a ^ Nat.log p (Primes.norm f₀.v))
      rw [← ha,(h f₀ h₀).2]; rfl⟩)
  exact character_at z _ _ a (hμc.comp D.continuous) hi hf

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open Matrix HodgeColumn.Columns
variable {I W Γ : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {z : Primes.Frobenius K} {hv : Primes.below z.v = p}
    (d : Position (localPoint z hv)) (r : decomp z.w → Matrix W W ℚ_[p])
    (A : Γ → Matrix W W ℚ_[p])
    (x : I → ℚ_[p]) (c : Γ → I → ℚ_[p]) (n : I → ℕ)

theorem of_columns (U : Matrix W I ℚ_[p]) (V : Matrix I W ℚ_[p])
    (hu : U * V = 1) (hl : V * U = 1)
    (hs : ∀ g, A g * U = U * diagonal (c g))
    (h : ∀ i, ∃ (μ : GK K →* ℤ_[p]ˣ) (a : ℤ_[p]ˣ),
      characterAt (z:=z) (unram z μ (n i)) a ∧ x i = Ordinary.eigenvalue a (n i) ∧
      ∀ (g : decomp z.w) l, (r g * U) l i = U l i * algebraMap ℤ_[p] ℚ_[p] (μ g.val).val) :
    splitLines d r A x c n := by
  have he : Fintype.card I = Fintype.card W := by
    have ht := Matrix.trace_mul_comm V U
    rw [hu,hl,Matrix.trace_one,Matrix.trace_one] at ht
    exact_mod_cast ht
  let e := Fintype.equivOfCardEq he
  let Y := U.submatrix e id
  have hd : IsUnit Y.det := by
    apply Matrix.isUnit_det_of_left_inverse (B:=V.submatrix id e)
    rw [show Y = U.submatrix e id from rfl,Matrix.submatrix_mul_equiv,hl,submatrix_id_id]
  have hy : Y.submatrix e.symm id = U := by
    apply Matrix.ext
    intro i k
    simp [Y]
  choose μ a hμ hx hr using h
  refine ⟨e,Y,a,fun i => unram z (μ i) (n i),hd,hμ,hx,?_,?_⟩
  · intro g l i
    rw [hy,hr,mul_assoc,weight_cancels,mul_one]
    exact (congrArg (fun M : Matrix W I ℚ_[p] => M l i) hy).symm
  · intro g l i
    rw [hy,hs,Matrix.mul_diagonal]
    simp [Y]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
variable {J N L : Type u} [Fintype J] [Field N] [Field L]
    {m : ℕ} [NeZero m] {ζ : N} (hz : IsPrimitiveRoot ζ m)
    (Y : Lattice N J m) (β : ℚ_[p] →+* L) (j : N →+* L) (hs : m ∣ p-1)
open General
variable [NumberField N] [Algebra ℤ_[p] E] (τ : N →ₐ[ℚ] E)
    (σ : L →+* E) (hσ : ∀ a, σ (β a) = coeff (algebraMap ℤ_[p] E) a)
    (hτ : ∀ a, σ (j a) = τ a)
    (ho : Odd m) (hc : Fintype.card J = m)

variable [Algebra N K] (D : FieldView N K)
    (z : Primes.Frobenius K) (hv : Primes.below z.v = p)
    [TopologicalSpace E] [T2Space E] [IsTopologicalRing E] [Algebra.IsAlgebraic ℤ_[p] E]
    (A : AdicField (algebraMap ℤ_[p] E)) (hA : RayAvatar.SmallBalls A) (P : AdicPlace p E)
    (hP : P.atField τ.toRingHom = Reduction.below N z.v)
    (hm : 2 < m) (hcnd : General.Indices.conductor m)

open HodgeColumn.Columns
variable {Γ : Type u} (u : Γ → J → rootsOfUnity m N)
    (r : GK N →* Matrix Y.W Y.W ℚ_[p]) (s : GK K →* Matrix Y.W Y.W ℚ_[p])
    (hr : Continuous r) (hg : at_good Y r hz)
    (M : GL Y.W ℚ_[p])
    (hM : ∀ g, s g * M.val = M.val * r (D.emb g))
    (hU : ∀ g, Fourier.act ℚ_[p] (pull Y.action) (u g) * M.val =
      M.val * Fourier.act ℚ_[p] (pull Y.action) (u g))

include hσ hτ ho hc hA hP hm hcnd hr hg hM hU in
theorem split_actual (d : Position (localPoint z hv)) :
    let b := β.comp (down p).toRingHom
    splitLines d (fun g => s g.val)
      (fun g => Fourier.act ℚ_[p] (pull Y.action) (u g))
      (fun t : Characters J m => down p
        (Section.splitScalar b j hs (Section.splitData_exists b j hs hz).choose t))
      (fun g t => label_p β j hs t (u g))
      (fun t => (Ground.index t).toNat) := by
  intro b
  obtain ⟨T⟩ := rational_table hz Y β j hs
  have h₁ := produces_samples hz Y β j hs τ σ hσ hτ ho hc T hg
  apply of_columns _ _ _ _ _ _ (M.val * T.U) (T.L * M.inv)
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc T.U,T.ul,Matrix.one_mul,M.val_inv]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc M.inv,M.inv_val,Matrix.one_mul,T.lu]
  · intro g
    rw [← Matrix.mul_assoc,hU,Matrix.mul_assoc,T.eigen,Matrix.mul_assoc]
  · intro i
    obtain ⟨μ,hμ,hχ,he⟩ := characters_of_samples T r hr _ _ (bad_finite N p m) h₁ i
    obtain ⟨a,ha,hx⟩ := transfer_line hz β j hs τ σ hσ ho hc D z hv A hA P hP hm hcnd i μ hμ hχ
    refine ⟨μ.comp D.emb,a,ha,hx,?_⟩
    intro g l
    rw [← Matrix.mul_assoc,hM,Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [he,mul_assoc]
    rfl

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}

variable [Algebra ℤ_[p] E] (P : AdicPlace p E)
  (N : Type u) [Field N] [NumberField N] [Algebra N K]
  (τ : K →ₐ[ℚ] E)

theorem contract :
    P.atField (τ.toRingHom.comp (algebraMap N K)) =
      Reduction.below N (P.atField τ.toRingHom) := by
  apply Subtype.ext
  apply Ideal.ext
  intro a
  have h : AdicPlace.integers (ℓ:=p) (τ.toRingHom.comp (algebraMap N K)) a =
      AdicPlace.integers (ℓ:=p) τ.toRingHom (algebraMap (𝓞 N) (𝓞 K) a) := by
    exact Subtype.ext rfl
  exact Iff.of_eq (congrArg (fun x => x ∈ P.P) h)

theorem find_embeddings (v : PointAt K p) :
    letI := structureMap v
    ∃ (σ : localField v →+* E) (φ : N →ₐ[ℚ] E),
      (∀ x, σ (algebraMap ℚ_[p] (localField v) x) = coeff (algebraMap ℤ_[p] E) x) ∧
      (∀ x, σ (PlaceRing.atField v.v (algebraMap N K x)) = φ x) ∧
      P.atField φ.toRingHom = Reduction.below N v.v := by
  letI := structureMap v
  letI := (coeff (algebraMap ℤ_[p] E)).toAlgebra
  haveI : FiniteDimensional ℚ_[p] (localField v) := OrdinaryGrading.finite v
  let s : LocalEmb v E := IsAlgClosed.lift
  let t := OrdinaryGrading.restrict v s
  refine ⟨s.toRingHom,(t.toRingHom.comp (algebraMap N K)).toRatAlgHom,s.commutes,
    fun _ => rfl,?_⟩
  exact (contract P N t).trans (congrArg (Reduction.below N) (prime_restrict v P s))

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Ordinary Ordinary.LocalFrobenius Crystalline.Rational Crystalline.Rational.OverUnramified
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open ProjectiveBetti AtCoefficient.PrimitiveDescent Matrix
variable {J N L : Type u} [Fintype J] [Field N] [Field L]
    {m : ℕ} [NeZero m] {ζ : N} (hz : IsPrimitiveRoot ζ m)
    (Y : Lattice N J m) (β : ℚ_[p] →+* L) (j : N →+* L) (hs : m ∣ p-1)

variable [NumberField N] [Algebra N K] (D : FieldView N K)
    (z : Primes.Frobenius K) (hv : Primes.below z.v = p)
    (ho : Odd m) (hc : Fintype.card J = m) (hm : 2 < m)
    (hcnd : General.Indices.conductor m)
open HodgeColumn.Columns
variable {Γ : Type u} (u : Γ → J → rootsOfUnity m N)
    (r : GK N →* Matrix Y.W Y.W ℚ_[p]) (s : GK K →* Matrix Y.W Y.W ℚ_[p])
    (hr : Continuous r) (hg : at_good Y r hz)
    (M : GL Y.W ℚ_[p])
    (hM : ∀ g, s g * M.val = M.val * r (D.emb g))
    (hU : ∀ g, Fourier.act ℚ_[p] (pull Y.action) (u g) * M.val =
      M.val * Fourier.act ℚ_[p] (pull Y.action) (u g))

set_option maxHeartbeats 7500000 in
include ho hc hm hcnd hr hg hM hU in
theorem arithmetic_split :
    let v := localPoint z hv
    letI := structureMap v
    let b := (algebraMap ℚ_[p] (localField v)).comp (down p).toRingHom
    let j₀ := (PlaceRing.atField z.v).comp (algebraMap N K)
    splitLines (position v) (fun g => s g.val)
      (fun g => Fourier.act ℚ_[p] (pull Y.action) (u g))
      (fun t : Characters J m => down p
        (Section.splitScalar b j₀ hs (Section.splitData_exists b j₀ hs hz).choose t))
      (fun g t => down p (Section.character b j₀ hs t (u g)).val)
      (fun t => (Ground.index t).toNat) := by
  intro v
  letI := structureMap v
  obtain ⟨E,hE,h₀,hc',hi,hτ,hT,hR,hA,A,hB⟩ := coefficient_field.{u} p
  obtain ⟨P⟩ := AdicPlace.exists_place p E
  obtain ⟨σ,φ,hσ,hφ,hP⟩ := find_embeddings P N v
  exact split_actual hz Y (algebraMap ℚ_[p] (localField v))
    ((PlaceRing.atField z.v).comp (algebraMap N K)) hs φ σ hσ hφ ho hc D z hv A hB P hP
    hm hcnd u r s hr hg M hM hU (position v)

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open Matrix
variable {W G : Type u} [Fintype W] [DecidableEq W] [Group G]
def rationalize (r : G →* Matrix W W ℤ_[p]) : G →* Matrix W W ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp r

theorem rational_continuous [TopologicalSpace G] {r : G →* Matrix W W ℤ_[p]}
    (h : Continuous r) : Continuous (rationalize r) := by
  have hc : Continuous (algebraMap ℤ_[p] ℚ_[p]) := continuous_subtype_val
  exact continuous_matrix fun i k => hc.comp (h.matrix_elem i k)

theorem commutes_int (M : GL W ℤ_[p]) (Y : Matrix W W ℤ)
    (h : M.val * (Int.castRingHom _).mapMatrix Y = (Int.castRingHom _).mapMatrix Y * M.val) :
    (Int.castRingHom ℚ_[p]).mapMatrix Y * (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) M).val =
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) M).val * (Int.castRingHom ℚ_[p]).mapMatrix Y := by
  let r := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m:=W)
  have he : r ((Int.castRingHom ℤ_[p]).mapMatrix Y) = (Int.castRingHom ℚ_[p]).mapMatrix Y := by
    apply Matrix.ext
    intro i k
    change algebraMap ℤ_[p] ℚ_[p] ((Y i k:ℤ):ℤ_[p]) = ((Y i k:ℤ):ℚ_[p])
    rw [map_intCast]
  have e := congrArg r h.symm
  rw [map_mul,map_mul,he] at e
  exact e

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open Jacobi.Local Columns
set_option maxHeartbeats 4600000

theorem odd_conductor (D : Numbers) : Jacobi.General.Indices.conductor D.m := by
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


theorem from_fermat (Y : OnProjective e N) (V : FieldView N K)
    (hs : D.m ∣ p-1)
    (r : GK N →* Matrix Y.L.W Y.L.W ℤ_[p]) (s : GK K →* Matrix Y.L.W Y.L.W ℤ_[p])
    (hr : Continuous r) (hg : at_good Y.L (rationalize r) hz)
    (M : GL Y.L.W ℤ_[p]) (hM : ∀ g, s g * M.val = M.val * r (V.emb g))
    (hU : ∀ g : symmetry (Matching.labels D e) N,
      M.val * (Int.castRingHom ℤ_[p]).mapMatrix (ProjectiveBetti.pull Y.L.action g.val) =
        (Int.castRingHom ℤ_[p]).mapMatrix (ProjectiveBetti.pull Y.L.action g.val) * M.val) :
    arithmeticLines (Y.ops hz) s hs := by
  intro z hv
  have ht (g : GK K) :
      rationalize s g * (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) M).val =
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) M).val * rationalize r (V.emb g) := by
    have h := congrArg ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m:=Y.L.W)) (hM g)
    rw [map_mul,map_mul] at h
    exact h
  exact arithmetic_split hz Y.L hs V z hv D.odd (slot_count (admissible D e).injective)
    (oddDegree D) (odd_conductor D) (fun g : symmetry (Matching.labels D e) N => g.val)
    (rationalize r) (rationalize s) (rational_continuous hr) hg
    (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) M) ht (fun g => commutes_int M _ (hU g))

end HodgeColumn
end BUFM.PoleProof
end



