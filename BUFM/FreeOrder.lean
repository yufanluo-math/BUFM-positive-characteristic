module

public import BUFM.Separating
public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Choose

/-! # Finite free orders detected by the rational test -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace BUFM.Proof
open Module IsLocalRing
universe u
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

theorem product_prec {I : Ideal R} [IsPrecomplete I R] (ι : Type*) [Fintype ι] :
    IsPrecomplete I (ι → R) := by
  classical
  constructor
  intro f h
  have hi (i : ι) : ∃ z : R, ∀ k, f k i ≡ z [SMOD (I ^ k • ⊤ : Ideal R)] := by
    apply IsPrecomplete.prec' (I := I) (fun k ↦ f k i)
    intro k l hkl
    have he := (h hkl).map (LinearMap.proj i : (ι → R) →ₗ[R] R)
    rw [Submodule.map_smul''] at he
    exact he.mono (Submodule.smul_mono le_rfl le_top)
  choose z hz using hi
  refine ⟨z,fun k ↦ SModEq.sub_mem.mpr ?_⟩
  rw [← Finset.univ_sum_single (f k - z)]
  apply Submodule.sum_mem
  intro i _
  have h₀ := hz i k
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at h₀
  change (Pi.single i (f k i - z i) : ι → R) ∈ (I ^ k • ⊤ : Submodule R (ι → R))
  have hm := Submodule.smul_mem_smul h₀
    (show (Pi.single i 1 : ι → R) ∈ (⊤ : Submodule R (ι → R)) from Submodule.mem_top)
  rwa [← Pi.single_smul', smul_eq_mul, mul_one] at hm

theorem finite_of_radical {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [IsLocalRing R] [IsNoetherianRing R]
    [Finite (ResidueField R)] (f : A →+* R) [IsLocalHom f]
    (h : maximalIdeal R ≤ (Ideal.map f (maximalIdeal A)).radical) : f.Finite := by
  classical
  let := f.toAlgebra
  let I := maximalIdeal A
  let J := I.map f
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  have : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
  have : Finite (R ⧸ J) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective hn)
  let := Fintype.ofFinite (R ⧸ J)
  obtain ⟨v,hv⟩ := (Ideal.Quotient.mk_surjective (I := J)).hasRightInverse
  let F := Fintype.linearCombination A v
  have : IsPrecomplete I ((R ⧸ J) → A) := product_prec _
  have hh : IsHausdorff (I.map (algebraMap A R)) R :=
    IsHausdorff.of_isLocalRing _ _ (IsLocalRing.map_maximalIdeal_lt_top f).ne
  have := IsHausdorff.map_algebraMap_iff.mp hh
  apply Module.Finite.of_surjective F
  apply surjective_of_mkQ_comp_surjective (I := I)
  rw [Ideal.smul_top_eq_map]
  change Function.Surjective ((Submodule.mkQ (J.restrictScalars A)).comp F)
  intro x
  obtain ⟨y,rfl⟩ := (Submodule.mkQ_surjective (J.restrictScalars A)) x
  let z := Ideal.Quotient.mk J y
  refine ⟨Pi.single z 1, ?_⟩
  rw [LinearMap.comp_apply, show F (Pi.single z 1) = v z by
    simp only [F,Fintype.linearCombination_apply_single, one_smul]]
  exact hv z

theorem padic_map [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hp : (p : R) ∈ maximalIdeal R) : Nonempty (ℤ_[p] →+* R) := by
  let I := maximalIdeal R
  have hn (n : ℕ) : ringChar (R ⧸ I^n) ∣ p^n := by
    apply ringChar.dvd
    rw [← map_natCast (Ideal.Quotient.mk (I^n)),Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp n)
  let j (n : ℕ) := ZMod.castHom (hn n) (R ⧸ I^n)
  let w (n : ℕ) : ℤ_[p] →+* R ⧸ I^n := (j n).comp (PadicInt.toZModPow n)
  have h {a b : ℕ} (hab : a ≤ b) : (Ideal.Quotient.factorPow I hab).comp (w b) = w a := by
    let z := ZMod.castHom (pow_dvd_pow p hab) (ZMod (p^a))
    have h₁ : (Ideal.Quotient.factorPow I hab).comp (j b) = (j a).comp z :=
      Subsingleton.elim _ _
    have h₂ : z.comp (PadicInt.toZModPow (p := p) b) = PadicInt.toZModPow a :=
      RingHom.ext (fun x ↦ PadicInt.cast_toZModPow a b hab x)
    unfold w
    rw [← RingHom.comp_assoc,h₁,RingHom.comp_assoc,h₂]
  exact ⟨(AdicCompletion.ofAlgEquiv I).symm.toRingEquiv.toRingHom.comp
    (AdicCompletion.liftRingHom I w h)⟩

theorem free_over_integers [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (reg : ∀ x : R, (p:R)*x = 0 → x = 0) : Module.Free ℤ_[p] R := by
  have aux (n : ℕ) (x : R) (h : (p:R)^n * x = 0) : x = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ',mul_assoc] at h
      exact ih (reg _ h)
  have : Module.IsTorsionFree ℤ_[p] R := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro z x hx
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    rw [Algebra.smul_def, PadicInt.unitCoeff_spec hz, map_mul, map_pow, map_natCast,
      mul_assoc] at hx
    exact aux _ _ (((PadicInt.unitCoeff hz).isUnit.map (algebraMap ℤ_[p] R)).mul_right_eq_zero.mp hx)
  infer_instance

omit [Fact p.Prime] in
theorem p_mem (R : Type*) [CommRing R] [IsLocalRing R] [CharP (ResidueField R) p] :
    (p:R) ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

theorem padic_matrices [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    {d : R} (h : Detects (p:R) d) :
    ∃ (m : ℕ) (f : R →+* Matrix (Fin m) (Fin m) ℤ_[p]), Function.Injective f := by
  have hp : (p:R) ∈ maximalIdeal R := p_mem R
  obtain ⟨f⟩ := padic_map hp
  have he : Ideal.map f (maximalIdeal ℤ_[p]) = Ideal.span {(p:R)} := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  have : IsLocalHom f := ((local_hom_tfae f).out 1 3).mpr (by
    rw [he, Ideal.span_le, Set.singleton_subset_iff]
    exact hp)
  have hf := finite_of_radical f (by rw [he]; exact h.radical hp)
  let := f.toAlgebra
  have : Module.Finite ℤ_[p] R := hf
  have := free_over_integers h.regular
  let b := Module.finBasis ℤ_[p] R
  exact ⟨_,(Algebra.leftMulMatrix b).toRingHom, Algebra.leftMulMatrix_injective b⟩

end BUFM.Proof
end
