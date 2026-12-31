import CoreBatch00288
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import CoreBatch00110
import CoreBatch00121
import CoreBatch00336


-- Positive.ReconstructCoordinatesByFaithfulBaseChange
section


/-! # Linearity and injectivity of component coordinates by faithful scalar extension -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {K R V F I : Type u} [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V] [CommRing R] [Algebra K R]
    {n : ℕ}
namespace Components
variable (c : (F ⊗[K] V) ≃ₗ[F] I → Fin n → F)
    (e : (F ⊗[K] R) ≃ₗ[F] I → F) (b : V → Fin n → R)
    (h : ∀ x i j, c (1 ⊗ₜ[K] x) i j = e (1 ⊗ₜ[K] (b x j)) i)

theorem detect {W : Type u} [AddCommGroup W] [Module K W] {x y : W}
    (he : (1:F) ⊗ₜ[K] x = 1 ⊗ₜ[K] y) : x = y := by
  rw [← sub_eq_zero,← Module.FaithfullyFlat.one_tmul_eq_zero_iff K W (A:=F),
    TensorProduct.tmul_sub,he,sub_self]

include h in
theorem faithful : Function.Injective b := by
  intro x y he
  apply detect (K:=K) (F:=F)
  apply c.injective
  ext i j
  rw [h,h,he]

def linear (h : ∀ x i j, c (1 ⊗ₜ[K] x) i j = e (1 ⊗ₜ[K] (b x j)) i) :
    V →ₗ[K] Fin n → R where
  toFun := b
  map_add' x y := by
    funext j
    apply detect (K:=K) (F:=F)
    apply e.injective
    funext i
    rw [Pi.add_apply,TensorProduct.tmul_add,map_add,Pi.add_apply,← h,← h,← h,
      TensorProduct.tmul_add,map_add,Pi.add_apply,Pi.add_apply]
  map_smul' a x := by
    funext j
    apply detect (K:=K) (F:=F)
    apply e.injective
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply]
    rw [← h,TensorProduct.tmul_smul,TensorProduct.tmul_smul,
      ← IsScalarTower.algebraMap_smul F a,← IsScalarTower.algebraMap_smul F a,
      map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,h]

end Components
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheBasisBeforeSplittingCoefficients
section


/-! # Recovering a basis from simultaneous comparison of the two scalar extensions -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {K R V F I : Type u} [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V] [CommRing R] [Algebra K R]
    {n : ℕ}
namespace Components
variable (c : (F ⊗[K] V) ≃ₗ[F] I → Fin n → F)
    (e : (F ⊗[K] R) ≃ₗ[F] I → F) (b : V → Fin n → R)
    (h : ∀ x i j, c (1 ⊗ₜ[K] x) i j = e (1 ⊗ₜ[K] (b x j)) i)

variable [Fintype I] [FiniteDimensional K R] [FiniteDimensional K V]

include c e in
theorem same_dimension : finrank K V = finrank K (Fin n → R) := by
  have h₁ := c.finrank_eq
  have h₂ := e.finrank_eq
  rw [finrank_baseChange,finrank_pi] at h₂
  rw [finrank_baseChange,finrank_pi_fintype] at h₁
  rw [finrank_pi_fintype,h₁]
  simp only [finrank_pi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,h₂,smul_eq_mul]
  exact Nat.mul_comm _ _

def basis (h : ∀ x i j, c (1 ⊗ₜ[K] x) i j = e (1 ⊗ₜ[K] (b x j)) i) :
    V ≃ₗ[K] Fin n → R := by
  have hi : Function.Injective (linear c e b h) := faithful c e b h
  exact LinearEquiv.ofBijective (linear c e b h)
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (same_dimension c e)).mp hi⟩

end Components
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.FiniteInclusions
section


/-! # Embeddings into a prescribed finite field -/
noncomputable section
namespace BUFM.Dwork
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

open Polynomial

theorem frobenius_dvd (K : Type u) [Field K] {p a b : ℕ}
    (hp : p.Prime) (hab : a ∣ b) :
    (X ^ p^a - X : K[X]) ∣ X ^ p^b - X := by
  have h (n : ℕ) : (X ^ p^n - X : K[X]) = X * (X ^ (p^n-1) - 1) := by
    rw [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
  rw [h a,h b]
  apply mul_dvd_mul_left
  have hd : p^a-1 ∣ p^b-1 := by
    obtain ⟨c,rfl⟩ := hab
    rw [pow_mul]
    simpa only [one_pow] using nat_sub_dvd_pow_sub_pow (p^a) 1 c
  obtain ⟨c,hc⟩ := hd
  rw [hc,pow_mul]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (X ^ (p^a-1) : K[X]) 1 c

theorem field_inclusion {K : Type u} {L : Type v} [Field K] [Field L]
    [Finite L] {p a b : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    (hK : Nat.card K = p ^ a) (hL : Nat.card L = p ^ b)
    (hb : b ≠ 0) (hab : a ∣ b) : Nonempty (K →+* L) := by
  letI := ZMod.algebra K p
  letI := ZMod.algebra L p
  letI := FiniteField.isSplittingField_of_nat_card_eq p a hK
  have hp : p.Prime := Fact.out
  have h0 : (X ^ p^b - X : (ZMod p)[X]) ≠ 0 := by
    intro he
    have h := congrArg natDegree (sub_eq_zero.mp he)
    rw [natDegree_X_pow,natDegree_X] at h
    exact (Nat.one_lt_pow hb hp.one_lt).ne' h
  have h := FiniteField.splits_X_pow_nat_card_sub_X (K := L) p
  rw [hL] at h
  exact ⟨(IsSplittingField.lift K _ (splits_of_splits_of_dvd _ h0 h
    (frobenius_dvd _ hp hab))).toRingHom⟩

end BUFM.Dwork

end
end


-- Positive.PrescribedResidue
section






/-! # Choosing the residue coefficients before choosing either Dwork system -/
noncomputable section
namespace BUFM.Dwork
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

theorem choose_residue (k₀ : Type u) [Field k₀] [CharP k₀ 2]
    {s d : ℕ} (hs : Nat.card k₀ = 2^s) (hd : s ∣ d) (hp : 2 ≤ d) :
    ∃ (k : Type u) (_ : CommRing k) (_ : IsLocalRing k),
      Finite (ResidueField k) ∧ CharP (ResidueField k) 2 ∧
      Nat.card (ResidueField k) = 2^(2*d) ∧ Nonempty (k₀ →+* ResidueField k) := by
  let k := ULift.{u} (GaloisField 2 (2*d))
  have hn : 2*d ≠ 0 := by omega
  haveI : Finite (ResidueField k) := Finite.of_surjective (residue k) residue_surjective
  haveI : CharP (ResidueField k) 2 := charP_of_injective_ringHom (residue k).injective 2
  have he : Nat.card (ResidueField k) = 2^(2*d) := by
    rw [← Nat.card_congr (Equiv.ofBijective (residue k) ⟨(residue k).injective,residue_surjective⟩)]
    exact (Nat.card_ulift _).trans (GaloisField.card 2 _ hn)
  exact ⟨k,inferInstance,inferInstance,inferInstance,inferInstance,he,
    field_inclusion hs he hn (hd.trans (dvd_mul_left d 2))⟩

structure TransvectionLaws : Prop where
  dyadic (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2] :
    Kantor ι k
  prime (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] [Finite k] (p : ℕ)
      [Fact p.Prime] [CharP k p] : PrimeKantor ι k p

end BUFM.Dwork

end
end


-- Positive.RootsAsCharactersOfResidueUnits
section



/-! # Values at a generator in Thorne's convention -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 350000

variable {A : Type u} [CommRing A] {F : Type v} [Field F] [Finite F]
    {ι : Type w} {p q : ℕ}

/-- Evaluation of the inverse character, with the argument in residue units. -/
def value (g : Fˣ) (χ : Fˣ →* Aˣ) : A := ↑(χ g)⁻¹

omit [Finite F] in
theorem value_pow (g : Fˣ) (χ : Fˣ →* Aˣ) (n : ℕ) :
    value (g ^ n) χ = value g χ ^ n := by
  rw [value,value,map_pow,← inv_pow,Units.val_pow_eq_pow_val]

theorem realize_value {g : Fˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    {x : A} (hx : x ^ (Nat.card F - 1) = 1) :
    ∃! χ : Fˣ →* Aˣ, value g χ = x := by
  have ht : 1 < Nat.card F := Finite.one_lt_card
  let u := (IsUnit.of_pow_eq_one hx (by omega)).unit
  have hu : orderOf u⁻¹ ∣ orderOf g := by
    rw [orderOf_inv, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
    apply orderOf_dvd_of_pow_eq_one
    exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx)
  refine ⟨monoidHomOfForallMemZpowers hg hu,?_,?_⟩
  · exact show value g (monoidHomOfForallMemZpowers hg hu) = x by
      rw [value,monoidHomOfForallMemZpowers_apply_gen,inv_inv]
      rfl
  · intro χ h
    apply (MonoidHom.eq_iff_eq_on_generator hg _ _).2
    rw [monoidHomOfForallMemZpowers_apply_gen,← inv_eq_iff_eq_inv]
    exact Units.ext h

omit [Finite F] in
theorem residue_trivial [IsLocalRing A] {g : Fˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    {χ : Fˣ →* Aˣ} (hx : residue A (value g χ) = 1) (z : Fˣ) :
    residue A (χ z) = 1 := by
  let r := (Units.map (residue A).toMonoidHom).comp χ
  have hr : r = 1 := by
    apply (MonoidHom.eq_iff_eq_on_generator hg _ _).2
    change r g = 1
    apply inv_eq_one.mp
    rw [show (r g)⁻¹ = Units.map (residue A).toMonoidHom (χ g)⁻¹ from
      (map_inv (Units.map (residue A).toMonoidHom) (χ g)).symm]
    exact Units.ext hx
  exact congrArg (Units.val : (ResidueField A)ˣ → _) (DFunLike.congr_fun hr z)

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.InertiaPolynomialsForResidueCharacters
section


/-! # The inertia equations for powers of the specified tame generator -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 350000

variable {A : Type u} [CommRing A] {F : Type v} [Field F] [Finite F]
    {ι : Type w} {p q : ℕ}

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

open Polynomial

/-- Each inertial polynomial uses the character evaluated on the
corresponding power of the residue unit. -/
def characterEquations (q : ℕ) (g : Fˣ) (χ : ι → Fˣ →* Aˣ) : Ideal (AmbientRing ι A) :=
  let y : Cells ι → AmbientRing ι A := MvPowerSeries.X
  let Φ := 1 + mat y false
  let W := 1 + mat y true
  let P (m : ℕ) := ∏ i, (X - C (base ι A (value (g^m) (χ i))))
  Ideal.span {a | (∃ m n : ℕ, a = ((W^m).charpoly - P m).coeff n) ∨
    (∃ i j, a = (Φ * W - W^q * Φ) i j)}

omit [Finite F] in
theorem characterEquations_eq (q : ℕ) {g : Fˣ} {χ : ι → Fˣ →* Aˣ}
    {α : ι → A} (hv : ∀ i, value g (χ i) = α i) :
    characterEquations q g χ = allEquations q α := by
  have ee : (fun m : ℕ ↦ ∏ i, (X - C (base ι A (value (g^m) (χ i))))) =
      fun m : ℕ ↦ (diagonal (base ι A ∘ α) ^ m).charpoly := by
    funext m
    rw [diagonal_pow,LocalBasis.diagonal_poly]
    simp only [value_pow,hv,map_pow,Pi.pow_apply,Function.comp_apply]
  unfold characterEquations
  rw [ee]

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TransvectionRank
section


/-! # The rank-one convention for transvections inside the special linear group -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

def RankOne (g : GL ι k) := finrank k (LinearMap.range (action g - 1)) = 1

theorem of_line (h : Transvection g) : RankOne g := by
  obtain ⟨hg,_,w,hw⟩ := h
  let f := action g - 1
  have he : LinearMap.range f ≤ Submodule.span k {w} := by
    rintro y ⟨x,rfl⟩
    obtain ⟨t,ht⟩ := hw x
    exact Submodule.mem_span_singleton.mpr ⟨t,ht.symm⟩
  have hr : LinearMap.range f ≠ ⊥ := by
    rw [Ne,LinearMap.range_eq_bot]
    intro hf
    exact hg (Units.ext ((Matrix.toLinAlgEquiv' (R := k) (n := ι)).injective
      ((sub_eq_zero.mp hf).trans (map_one _).symm)))
  have hn : w ≠ 0 := by
    rintro rfl
    exact hr (bot_unique (by simpa using he))
  have ha := Submodule.finrank_mono he
  rw [finrank_span_singleton hn] at ha
  have hb := mt Submodule.finrank_eq_zero.mp hr
  exact Nat.le_antisymm ha (Nat.one_le_iff_ne_zero.mpr hb)

theorem to_line (hg : g ∈ special ι k) (h : RankOne g) : Transvection g := by
  let f := action g - 1
  have hn : finrank k (LinearMap.range f) = 1 := h
  haveI : Nontrivial (LinearMap.range f) := (finrank_pos_iff (R:=k)).mp (by rw [hn]; decide)
  obtain ⟨w,hw⟩ := exists_ne (0 : LinearMap.range f)
  have hspan := (finrank_eq_one_iff_of_nonzero w hw).mp hn
  refine ⟨?_,hg,w.val,fun x ↦ ?_⟩
  · rintro rfl
    have hh : f = 0 := sub_eq_zero.mpr (map_one _)
    rw [hh,LinearMap.range_zero,finrank_bot] at hn
    contradiction
  · let y : LinearMap.range f := ⟨f x,x,rfl⟩
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
      (show y ∈ Submodule.span k {w} by rw [hspan]; trivial)
    exact ⟨t,congrArg Subtype.val ht.symm⟩

end BUFM.Dwork.Transvections

end
end


-- Positive.TameMatrixStatementsInCharacterForm
section


/-! # The trivial and pairwise distinct character cases of Thorne, Proposition 3.16 -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 350000

variable {A : Type u} [CommRing A] {F : Type v} [Field F] [Finite F]
    {ι : Type w} {p q : ℕ}

/-- The two completed
local assertions of Proposition 3.16 for characters of residue units.
The argument g of the characters is the image of a full tame generator. -/
def CharacterStatements (p : ℕ) : Prop :=
  ∀ {A ι F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [CharP (ResidueField A) p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field F] [Finite F] {g : Fˣ} {a : A} {q : ℕ},
    Irreducible a → IsPrimePow q → q ≡ 1 [MOD p] → Nat.card F = q →
    (∀ z, z ∈ Subgroup.zpowers g) →
      CaseOne (characterEquations q g (fun _ : ι ↦ (1 : Fˣ →* Aˣ)))
        (base ι A a) (Fintype.card ι ^ 2) ∧
      ∀ χ : ι → Fˣ →* Aˣ, Function.Injective χ → (∀ i z, residue A (χ i z) = 1) →
        CaseTwo (characterEquations q g χ) (base ι A a) (Fintype.card ι ^ 2)

theorem CharacterStatements.matrix (h : CharacterStatements.{u} p) : Thorne.{u} p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ a q ha hq hmod
  obtain ⟨l, b, hl, hb, e⟩ := hq
  haveI : Fact l.Prime := ⟨Nat.prime_iff.mpr hl⟩
  let F := ULift.{u} (GaloisField l b)
  have hF : Nat.card F = q :=
    (Nat.card_ulift _).trans ((GaloisField.card l b hb.ne').trans e)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨triv,dist⟩ := h (ι := ι) ha ⟨l,b,hl,hb,e⟩ hmod hF hg
  rw [characterEquations_eq q (α := fun _ ↦ 1) (fun i ↦ by simp [value])] at triv
  refine ⟨triv,?_⟩
  intro α hinj hres hp
  have ex (i : ι) := (realize_value hg (x := α i) (by rw [hF]; exact hp i)).exists
  choose χ hχ using ex
  have hin : Function.Injective χ := by
    intro i j h
    exact hinj (by rw [← hχ i,← hχ j,h])
  have hr (i : ι) := residue_trivial hg (χ := χ i) (by rw [hχ,hres])
  have hh := dist χ hin hr
  rwa [characterEquations_eq q hχ] at hh

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TransvectionClassification
section


/-! # The alternatives in the published classification of irreducible transvection groups -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

def SubfieldCase (H : Subgroup (GL ι k)) : Prop :=
  ∃ K : Subfield k, K ≠ ⊤ ∧ ∃ B : GL ι k, ∀ g ∈ H, ∃ t : kˣ,
    ∀ i j, (t : k) * (B * g * B⁻¹).val i j ∈ K

def HermitianCase (H : Subgroup (GL ι k)) : Prop :=
  ∃ b : ℕ, Nat.card k = b^2 ∧ ∃ B : GL ι k, ∀ g ∈ H,
    (B * g * B⁻¹).valᵀ * ((B * g * B⁻¹).val.map (fun x ↦ x ^ b)) = 1

def Permuted (g : GL ι k) (σ : Equiv.Perm ι) : Prop :=
  ∀ i j, g.val i j ≠ 0 ↔ i = σ j

def MonomialCase (H : Subgroup (GL ι k)) : Prop :=
  ∃ b : ℕ, Nat.card k = 2^b ∧ ∃ B : GL ι k,
    (∀ g ∈ H, ∃ σ, Permuted (B * g * B⁻¹) σ) ∧
      (∀ σ, ∃ g ∈ H, Permuted (B * g * B⁻¹) σ)

/-- Consequences only of the alternatives in Eberhard, J. Algebra 653
(2024), Theorem 1.4. The last disjuncts retain only the numerical
conditions on the symplectic, orthogonal, symmetric and exceptional cases.
The classification itself is an external result. -/
def Classification : Prop :=
  ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k],
    2 ≤ Fintype.card ι → ∀ H : Subgroup (GL ι k), H ≤ special ι k →
    Simple H → H = Subgroup.closure {g | g ∈ H ∧ RankOne g} →
    ¬ SubfieldCase H →
    H = special ι k ∨ HermitianCase H ∨ Even (Fintype.card ι) ∨ MonomialCase H ∨
      Fintype.card ι = 2 ∨ Fintype.card ι = 3 ∨ Fintype.card ι = 6

end BUFM.Dwork.Transvections

end
end


-- Positive.ProperFiniteSubfield
section


/-! # The Frobenius power fixed by a proper subfield -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

variable [Finite k] [CharP k p] {K : Subfield k}

theorem degree_drop [Fact p.Prime] (hk : Nat.card k = p ^ d) (hK : K ≠ ⊤) :
    ∃ i : ℕ, 0 < i ∧ i < d ∧ ∀ x ∈ K, iterateFrobenius k p i x = x := by
  have hlt : (K : Set k) ⊂ Set.univ :=
    ⟨Set.subset_univ _,fun he ↦ hK (top_unique (fun x _ ↦ he (Set.mem_univ x)))⟩
  have hn := Set.ncard_lt_ncard hlt
  rw [Set.ncard_univ,hk,← Set.Nat.card_coe_set_eq] at hn
  letI := Fintype.ofFinite K
  haveI : CharP K p := K.subtype.charP K.subtype.injective p
  obtain ⟨m,hp,h⟩ := FiniteField.card K p
  have hc : Fintype.card K < p^d :=
    (Nat.card_eq_fintype_card.symm : Fintype.card K = Nat.card K).trans_lt hn
  rw [h,Nat.pow_lt_pow_iff_right hp.one_lt] at hc
  refine ⟨m,m.pos,hc,fun x hx ↦ ?_⟩
  rw [iterateFrobenius_def,← h]
  exact congrArg (fun x : K ↦ (x : k)) (FiniteField.pow_card (⟨x,hx⟩ : K))

theorem prime_minimal [Fact p.Prime] (hk : Nat.card k = p) : ¬ SubfieldCase H := by
  rintro ⟨K,hK,_⟩
  obtain ⟨i,hi,hj,_⟩ := degree_drop (p:=p) (d:=1) (hk.trans (pow_one p).symm) hK
  omega

end BUFM.Dwork.Transvections

end
end


-- Positive.TwistedConjugation
section


/-! # Projective descent in the original basis -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

variable (f : k →+* k) {K : Subfield k} {t : kˣ}
local notation "m" => GeneralLinearGroup.map f

theorem entries_fixed (hf : ∀ x ∈ K, f x = x)
    (he : ∀ i j, t.val * g.val i j ∈ K) :
    f.mapMatrix g.val = (t / Units.map f.toMonoidHom t).val • g.val := by
  ext i j
  have hi := hf _ (he i j)
  rw [map_mul] at hi
  have ht : f t.val ≠ 0 := (map_ne_zero f).mpr t.ne_zero
  rw [Units.val_div_eq_div_val]
  change f (g.val i j) = t.val / f t.val * g.val i j
  rw [div_mul_eq_mul_div,eq_div_iff ht,mul_comm,hi]

theorem after_conjugation {z : kˣ}
    (h : f.mapMatrix (B * g * B⁻¹).val = z.val • (B * g * B⁻¹).val) :
    (B⁻¹ * m B).val * f.mapMatrix g.val = z.val • (g.val * (B⁻¹ * m B).val) := by
  have hl : (B⁻¹ * m B) * m g = B⁻¹ * m (B*g*B⁻¹) * m B := by
    rw [map_mul,map_mul,map_inv]
    simp only [mul_assoc,inv_mul_cancel, mul_one]
  change ((B⁻¹ * m B) * m g).val = _
  rw [hl,Units.val_mul,Units.val_mul]
  change B.inv * f.mapMatrix (B*g*B⁻¹).val * (m B).val = _
  rw [h,mul_smul_comm,smul_mul_assoc]
  have he : B⁻¹ * (B*g*B⁻¹) * m B = g * (B⁻¹ * m B) := by
    simp only [mul_assoc,inv_mul_cancel_left]
  exact congrArg (fun a : GL ι k ↦ z.val • a.val) he

end BUFM.Dwork.Transvections

end
end


-- Positive.PermutedEntries
section


/-! # Monomial matrices determine their permutation functorially -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

theorem Permuted.unique (a : Permuted g σ) (b : Permuted g τ) : σ = τ := by
  ext j
  exact (b (σ j) j).mp ((a _ _).mpr rfl)

theorem Permuted.one : Permuted (1 : GL ι k) (1 : Equiv.Perm ι) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem Permuted.mul (a : Permuted g σ) (b : Permuted h τ) : Permuted (g*h) (σ*τ) := by
  intro i j
  rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single (τ j)]
  · rw [mul_ne_zero_iff,a,b]
    simp
  · intro r _ hn
    rw [show h.val r j = 0 from by_contra fun hv ↦ hn ((b _ _).mp hv),mul_zero]
  · simp

theorem MonomialCase.quotient (a : MonomialCase H) :
    ∃ π : H →* Equiv.Perm ι, Function.Surjective π := by
  obtain ⟨_,_,B,hb,hb'⟩ := a
  choose σ hs using fun g : H ↦ hb g.val g.property
  let π : H →* Equiv.Perm ι := {
    toFun := σ
    map_one' := by
      apply (hs 1).unique
      simpa using (Permuted.one (ι := ι) (k := k))
    map_mul' g h := by
      apply (hs (g*h)).unique
      simpa only [Subgroup.coe_mul,mul_assoc,inv_mul_cancel_left] using (hs g).mul (hs h) }
  refine ⟨π,fun τ ↦ ?_⟩
  obtain ⟨g,hg,hτ⟩ := hb' τ
  exact ⟨⟨g,hg⟩,(hs ⟨g,hg⟩).unique hτ⟩

end BUFM.Dwork.Transvections

end
end


-- Positive.TransvectionForms
section


/-! # Turning both conjugacy alternatives into equations on the given matrices -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

def tr (B : GL ι k) : GL ι k :=
  ⟨B.valᵀ,B.invᵀ,by rw [← transpose_mul,B.inv_val,transpose_one],
    by rw [← transpose_mul,B.val_inv,transpose_one]⟩

theorem transport (f : k →+* k)
    (h : (B*g*B⁻¹).valᵀ * f.mapMatrix (B*g*B⁻¹).val = 1) :
    g.valᵀ * (B.valᵀ * f.mapMatrix B.val) * f.mapMatrix g.val = B.valᵀ * f.mapMatrix B.val := by
  calc
    _ = (B*g).valᵀ * f.mapMatrix (B*g).val := by
        rw [Units.val_mul,transpose_mul,map_mul]
        simp only [Matrix.mul_assoc]
    _ = (B*g*B⁻¹*B).valᵀ * f.mapMatrix (B*g*B⁻¹*B).val := by rw [inv_mul_cancel_right]
    _ = _ := by
      rw [Units.val_mul,transpose_mul,map_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ _ (f.mapMatrix B.val),
        h,one_mul]

variable [CharP k 2]
theorem descent [Finite k] (hk : Nat.card k = 2^(2*d)) (h : SubfieldCase H) :
    Descent H d := by
  obtain ⟨K,hK,B,hB⟩ := h
  obtain ⟨i,hi,hd,hf⟩ := degree_drop hk hK
  let f := iterateFrobenius k 2 i
  refine ⟨i,hi,hd,B⁻¹ * GeneralLinearGroup.map f B,fun g hg ↦ ?_⟩
  obtain ⟨t,ht⟩ := hB g hg
  exact ⟨_,after_conjugation f (entries_fixed f hf ht)⟩

theorem unitary (hk : Nat.card k = 2^(2*d)) (h : HermitianCase H) : Unitary H d := by
  obtain ⟨b,hb,B,hB⟩ := h
  have he : b = 2^d := Nat.pow_left_injective (by decide : 2 ≠ 0)
    (hb.symm.trans (by rw [hk,Nat.mul_comm 2 d,pow_mul]))
  subst b
  let f := iterateFrobenius k 2 d
  refine ⟨tr B * GeneralLinearGroup.map f B,fun g hg ↦ transport f ?_⟩
  exact hB g hg

end BUFM.Dwork.Transvections

end
end


-- Positive.SpecializeKantor
section



/-! # Excluding the exceptional degrees and specializing the two field sizes -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

variable [Finite k] (T : Classification.{u})

theorem Classification.odd (T : Classification.{u}) (hn : 5 ≤ Fintype.card ι)
    (ho : Odd (Fintype.card ι)) (hd : H ≤ special ι k) (hs : Simple H)
    (hg : H = Subgroup.closure {g | g ∈ H ∧ Transvection g}) (ha : ¬ SubfieldCase H) :
    H = special ι k ∨ HermitianCase H ∨ MonomialCase H := by
  obtain ⟨d,he⟩ := ho
  have heq : {g | g ∈ H ∧ Transvection g} = {g | g ∈ H ∧ RankOne g} := by
    ext g
    exact ⟨fun h ↦ ⟨h.1,of_line h.2⟩,fun h ↦ ⟨h.1,to_line (hd h.1) h.2⟩⟩
  rw [heq] at hg
  rcases T (by omega) H hd hs hg ha with h|h|h|h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨j,hj⟩ := h
    omega
  · exact .inr (.inr h)
  all_goals omega

include T in
theorem dyadic [CharP k 2] : Kantor ι k := by
  intro d _ hk hn ho H hd hs hg
  by_cases h : SubfieldCase H
  · exact .inr (.inl (descent hk h))
  rcases T.odd hn ho hd hs hg h with hf|hu|hm
  · exact .inl hf
  · exact .inr (.inr (.inl (unitary hk hu)))
  · exact .inr (.inr (.inr hm.quotient))

include T in
theorem prime [Fact p.Prime] [CharP k p] : PrimeKantor ι k p := by
  intro hp h₂ hk hn ho H hd hs hg
  rcases T.odd hn ho hd hs hg (prime_minimal hk) with hf|hu|hm
  · exact hf
  · obtain ⟨b,hb,_⟩ := hu
    have he := hp.pow_eq_iff.mp (hb.symm.trans hk)
    omega
  · obtain ⟨b,hb,_⟩ := hm
    have he := hp.pow_eq_iff.mp (hb.symm.trans hk)
    omega

theorem Classification.laws (T : Classification.{u}) : TransvectionLaws.{u} :=
  ⟨fun _ _ _ _ _ _ _ ↦ dyadic T,fun _ _ _ _ _ _ _ _ _ ↦ prime T⟩

end BUFM.Dwork.Transvections

end
end


-- Positive.PermutationMatricesInCharacteristicTwo
section


/-! # Every permutation matrix is special in characteristic two -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000


namespace Monomial
variable [CharP k 2] (k) (σ : Equiv.Perm ι)

def table : Matrix ι ι k := (1 : Matrix ι ι k).submatrix id σ

omit [CharP k 2] [Fintype ι] in
theorem entry (i j : ι) : table k σ i j = if i = σ j then 1 else 0 := by
  rw [table,submatrix_apply,id_eq,one_apply]

theorem determinant : (table k σ).det = 1 := by
  rw [table,det_permute',det_one,mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · rw [h,Units.val_one,Int.cast_one]
  rw [h,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,CharTwo.neg_eq]

def lift : GL ι k := GeneralLinearGroup.mkOfDetNeZero (table k σ)
  ((determinant k σ).trans_ne one_ne_zero)

theorem permuted : Permuted (lift k σ) σ := by
  intro i j
  change table k σ i j ≠ 0 ↔ _
  rw [entry]
  simp

end Monomial

end BUFM.Dwork.Transvections

end
end


-- Positive.TheMonomialMatricesWithEntriesInRootsOfUnity
section


/-! # The monomial matrices in Section 6.3 of Eberhard -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

namespace Monomial

def standard (a : ℕ) (g : GL ι k) : Prop :=
  g.val.det = 1 ∧ (∀ j, ∃! i, g.val i j ≠ 0) ∧ (∀ i, ∃! j, g.val i j ≠ 0) ∧
  ∀ i j, g.val i j ≠ 0 → g.val i j ^ a = 1

theorem support {a : ℕ} (h : standard a g) : ∃ σ, Permuted g σ := by
  classical
  choose f hf using fun j ↦ (h.2.1 j).exists
  have hi : Function.Injective f := by
    intro i j he
    apply (h.2.2.1 (f i)).unique (hf i)
    rw [he]
    exact hf j
  refine ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,fun i j ↦ ?_⟩
  exact ⟨fun hij ↦ (h.2.1 j).unique hij (hf j),fun he ↦ he.symm ▸ hf j⟩

theorem contains [CharP k 2] (a : ℕ) (σ : Equiv.Perm ι) : standard a (lift k σ) := by
  refine ⟨determinant k σ,fun j ↦ ⟨σ j,(permuted k σ _ _).mpr rfl,?_⟩,
    fun i ↦ ⟨σ.symm i,(permuted k σ _ _).mpr (σ.apply_symm_apply i).symm,?_⟩,?_⟩
  · exact fun i hi ↦ (permuted k σ i j).mp hi
  · intro j hj
    apply σ.injective
    rw [σ.apply_symm_apply]
    exact ((permuted k σ _ _).mp hj).symm
  intro i j h
  change table k σ i j ^ a = 1
  rw [entry,if_pos ((permuted k σ i j).mp h),one_pow]

end Monomial
end BUFM.Dwork.Transvections

end
end
