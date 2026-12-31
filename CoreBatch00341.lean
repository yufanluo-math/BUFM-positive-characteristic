import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import CoreBatch00334
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Data.Matrix.Rank
import CoreBatch00330
import CoreBatch00331
import BUFM.RestrictedGroup
import BUFM.OrbitTypes
import BUFM.UnramifiedLayers
import CoreBatch00332
import BUFM.OneCocycles
import BUFM.FibrePoints
import Mathlib.FieldTheory.SeparableDegree


-- Positive.LeadingTermOfPowersOfTheTameRelation
section







/-! # The first nonvanishing term in a power of the tame relation -/
noncomputable section
namespace BUFM.TameGeometry.Cyclic
open Matrix Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
variable {A B : Type*} [Ring A] [AddCommGroup B]

theorem first_order (J : A) (f : A →+ B) (q a : ℕ)
    (h : ∀ k, a + 1 < k → f (J ^ k) = 0) :
    f (((1+J)^q - 1) * J^a) = q • f (J^(a+1)) := by
  induction q generalizing a with
  | zero => simp
  | succ q ih =>
    have eq : ((1 + J)^(q+1) - 1) * J^a =
        ((1 + J)^q - 1) * J^a + ((1 + J)^q - 1) * J^(a+1) + J^(a+1) := by
      rw [pow_succ (1+J), pow_succ' J]
      noncomm_ring
    rw [eq,map_add,map_add,ih a h,ih (a+1) (fun k hk ↦ h k (by omega)),
      h (a+1+1) (by omega),smul_zero,add_zero,succ_nsmul]

theorem leading_power (J : A) (q a : ℕ) (f : A →+ B)
    (h : ∀ k, a < k → f (J^k) = 0) :
    f (((1+J)^q - 1)^a) = q^a • f (J^a) := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    let g : A →+ B :=
      { toFun := fun x ↦ f (((1+J)^q - 1) * x)
        map_zero' := by simp
        map_add' := fun x y ↦ by rw [mul_add,map_add] }
    have hg : ∀ k, a < k → g (J^k) = 0 := by
      intro k hk
      change f (((1+J)^q - 1) * J^k) = 0
      rw [first_order J f q k (fun u hu ↦ h u (by omega)),h (k+1) (by omega),smul_zero]
    rw [pow_succ' ((1+J)^q - 1)]
    change g _ = _
    rw [ih g hg]
    change q^a • f (((1+J)^q - 1) * J^a) = _
    rw [first_order J f q a h,← mul_nsmul,pow_succ' q]

theorem tame_power {A : Type*} [Ring A] {Φ J : A} {q : ℕ}
    (ht : Φ * (1+J) = (1+J)^q * Φ) (a : ℕ) :
    Φ * J^a = ((1+J)^q-1)^a * Φ := by
  have h : Φ * J = ((1+J)^q-1) * Φ := by
    rw [sub_mul,← ht,mul_add,mul_one,one_mul,add_sub_cancel_left]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,h,mul_assoc]
end BUFM.TameGeometry.Cyclic

end
end


-- Positive.TameFrobeniusOnTheKernelAndImageOfEveryPower
section



/-! # The two filtrations and the scalar on every kernel layer -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w z
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N F : Module.End k V} {a b n q p h : ℕ}
theorem power_vanishes_later {v : V} (hv : (N ^ a) v = 0) (hab : a ≤ b) :
    (N ^ b) v = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm,pow_add,Module.End.mul_apply,hv,map_zero]

theorem tame_image (ht : F * (1 + N) = (1 + N)^q * F) (a : ℕ) (v : V)
    (hv : v ∈ range (N ^ a)) : F v ∈ range (N ^ a) := by
  obtain ⟨w,rfl⟩ := hv
  let U := range (N ^ a)
  let f := (U.mkQ.comp (LinearMap.applyₗ (R := k) (M₂ := V) (F w))).toAddMonoidHom
  have hz (b) (hb : a ≤ b) : f (N ^ b) = 0 :=
    Submodule.Quotient.mk_eq_zero U |>.mpr (range_down N hb ⟨F w,rfl⟩)
  have hl := Cyclic.leading_power N q a f (fun b hb ↦ hz b hb.le)
  rw [hz a le_rfl,smul_zero] at hl
  rw [← Module.End.mul_apply,Cyclic.tame_power ht,Module.End.mul_apply]
  exact (Submodule.Quotient.mk_eq_zero U).mp hl

theorem tame_layer (ht : F * (1 + N) = (1 + N)^q * F) {v : V}
    (hv : (N ^ (a+1)) (F v) = 0) :
    F ((N ^ a) v) = ((q : k)^a) • ((N ^ a) (F v)) := by
  let f := (LinearMap.applyₗ (R := k) (M₂ := V) (F v)).toAddMonoidHom
  have h := Cyclic.leading_power N q a f (fun _ hb ↦ power_vanishes_later hv hb)
  rw [← Module.End.mul_apply,Cyclic.tame_power ht,Module.End.mul_apply,← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul]
  exact h
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w z
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N F : Module.End k V} {a b n q p h : ℕ}
theorem tame_kernel (ht : F * (1 + N) = (1 + N)^q * F) (hq : (q : k) ≠ 0)
    (hn : N^n = 0) {v : V} (hv : (N ^ a) v = 0) : (N ^ a) (F v) = 0 := by
  by_cases h : a ≤ n
  · induction h using Nat.decreasingInduction with
    | self => rw [hn,zero_apply]
    | of_succ j _ ih =>
      have h₁ := ih (power_vanishes_later hv (Nat.le_succ j))
      have ht' := tame_layer ht h₁
      rw [hv,map_zero] at ht'
      exact (smul_eq_zero.mp ht'.symm).resolve_left (pow_ne_zero j hq)
  rw [pow_eq_zero_of_le (le_of_not_ge h) hn,zero_apply]

theorem tame_last (ht : F * (1 + N) = (1 + N)^q * F) (hq : (q : k) ≠ 0)
    (hn : N^n = 0) (a : ℕ) (v : V) (hv : v ∈ lastVectors N a) :
    F v ∈ lastVectors N a := by
  refine ⟨tame_image ht a v hv.1,mem_ker.mpr ?_⟩
  exact pow_one N ▸ tame_kernel (a := 1) (v := v) ht hq hn (by rw [pow_one]; exact mem_ker.mp hv.2)

theorem subspace_poly {W : Submodule k V} (hf : ∀ v ∈ W, F v ∈ W) (v : V)
    (hv : v ∈ W) (P : k[X]) : aeval F P v ∈ W := by
  let Y := F.restrict hf
  have h := equivariant_polynomial W.subtype Y F (fun _ ↦ rfl) P ⟨v,hv⟩
  exact h ▸ (aeval Y P ⟨v,hv⟩).property
end BUFM.TameGeometry.JordanLabel
end
end


-- Positive.TheProductOfScaledPolynomialsAnnihilatingTheMonodromyImage
section




/-! # A polynomial relation on each image before reducing the coefficients -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w z
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N F : Module.End k V} {a b n q p h : ℕ}
theorem polynomial_on_last_vectors [FiniteDimensional k V]
    (ht : F * (1 + N) = (1 + N)^q * F) (hq : (q : k) ≠ 0) (hn : N^n = 0)
    (a : ℕ) {R : k[X]} (hr : aeval F R = 0) :
    ∃ P : k[X], P.Monic ∧ P ∣ R ∧ P.natDegree ≤ finrank k (lastVectors N a) ∧
    ∀ v ∈ lastVectors N a, aeval F P v = 0 := by
  let L := lastVectors N a
  let Y := F.restrict (tame_last ht hq hn a)
  have hY : IsIntegral k Y := ⟨Y.charpoly,Y.charpoly_monic,Y.aeval_self_charpoly⟩
  have hh (P : k[X]) (v : L) : L.subtype (aeval Y P v) = aeval F P v.val :=
    equivariant_polynomial L.subtype Y F (fun _ ↦ rfl) P v
  refine ⟨minpoly k Y,minpoly.monic hY,minpoly.dvd _ _ ?_,?_,?_⟩
  · apply LinearMap.ext
    intro v
    apply L.subtype_injective
    rw [hh,hr,zero_apply,zero_apply,map_zero]
  · have hd := Polynomial.natDegree_le_of_dvd (minpoly.dvd k Y Y.aeval_self_charpoly)
      Y.charpoly_monic.ne_zero
    rwa [Y.charpoly_natDegree] at hd
  · intro v hv
    have hx := hh (minpoly k Y) ⟨v,hv⟩
    rw [minpoly.aeval,zero_apply,map_zero] at hx
    exact hx.symm
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w z
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N F : Module.End k V} {a b n q p h : ℕ}
theorem on_kernel_layer (ht : F * (1 + N) = (1 + N)^q * F) (hq : (q : k) ≠ 0)
    (hn : N^n = 0) (j : ℕ) (P : k[X]) (v : V) (hv : (N^(j+1)) v = 0) :
    (N^j) (aeval (((q:k)^j) • F) P v) = aeval F P ((N ^ j) v) := by
  induction P using Polynomial.induction_on generalizing v with
  | C r =>
    rw [aeval_C,aeval_C]
    exact (N ^ j).map_smul r v
  | add P Q hp hq' =>
    simp only [map_add,add_apply,hp v hv,hq' v hv]
  | monomial b r ih =>
    have hf := tame_kernel ht hq hn hv
    have hw : (N ^ (j+1)) ((((q:k)^j) • F) v) = 0 := by
      rw [LinearMap.smul_apply,map_smul,hf,smul_zero]
    rw [pow_succ,← mul_assoc,map_mul (aeval _),map_mul (aeval F),aeval_X,aeval_X,
      Module.End.mul_apply,Module.End.mul_apply,ih _ hw,LinearMap.smul_apply,map_smul,
      ← tame_layer ht hf]

def scaled {R : Type*} [CommRing R] (q j : ℕ) (P : R[X]) : R[X] :=
  P.comp (C ((q:R)^j) * Polynomial.X)

theorem scaled_apply (q j : ℕ) (P : k[X]) (F : Module.End k V) :
    aeval F (scaled q j P) = aeval (((q:k)^j) • F) P := by
  rw [scaled,aeval_comp,map_mul,aeval_C,aeval_X,Algebra.smul_def]
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w z
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N F : Module.End k V} {a b n q p h : ℕ}
def orbitPolynomial {R : Type*} [CommRing R] (q r : ℕ) (P : R[X]) : R[X] :=
  ∏ j ∈ Finset.range r, scaled q j P

theorem annihilate_image (ht : F * (1 + N) = (1 + N)^q * F) (hq : (q : k) ≠ 0)
    (hn : N^n = 0) {P : k[X]} (hp : ∀ v ∈ lastVectors N a, aeval F P v = 0)
    (j : ℕ) (v : V) (hv : v ∈ range (N ^ a)) (hz : (N ^ j) v = 0) :
    aeval F (orbitPolynomial q j P) v = 0 := by
  induction j generalizing v with
  | zero =>
    simpa only [orbitPolynomial,Finset.range_zero,Finset.prod_empty,map_one,pow_zero] using hz
  | succ j ih =>
    have hw : (N ^ j) v ∈ lastVectors N a := by
      refine ⟨?_,mem_ker.mpr ?_⟩
      · obtain ⟨u,rfl⟩ := hv
        exact ⟨(N^j) u,LinearMap.congr_fun ((Commute.refl N).pow_pow a j).eq u⟩
      · rwa [← Module.End.mul_apply,← pow_succ']
    have hu : (N^j) (aeval F (scaled q j P) v) = 0 := by
      rw [scaled_apply,on_kernel_layer ht hq hn j P v hz,hp _ hw]
    have hi := subspace_poly (tame_image ht a) v hv (scaled q j P)
    rw [orbitPolynomial,Finset.prod_range_succ,map_mul,Module.End.mul_apply]
    exact ih _ hi hu

theorem annihilator_of_power_rank [FiniteDimensional k V]
    (ht : F * (1 + N) = (1 + N)^q * F) (hq : (q : k) ≠ 0) (hn : N^n = 0)
    (a : ℕ) {R : k[X]} (hr : aeval F R = 0) :
    ∃ P : k[X], P.Monic ∧ P ∣ R ∧
      P.natDegree + finrank k (range (N ^ (a+1))) ≤ finrank k (range (N ^ a)) ∧
      aeval F (orbitPolynomial q n P) * N ^ a = 0 := by
  obtain ⟨P,hP,hd,hle,hp⟩ := polynomial_on_last_vectors ht hq hn a hr
  refine ⟨P,hP,hd,(Nat.add_le_add_right hle _).trans (last_dimension N a).le,?_⟩
  apply LinearMap.ext
  intro v
  exact annihilate_image ht hq hn hp n _ ⟨v,rfl⟩ (by rw [hn,zero_apply])
end BUFM.TameGeometry.JordanLabel
end
end


-- Positive.TheScaledAnnihilatorWithMatrixCoefficients
section



/-! # The matrix annihilator and its evaluation under scalar change -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Polynomial
universe u v w z
set_option maxHeartbeats 3250000
variable {A : Type u} [CommRing A] {k : Type v} [Field k] {R : Type w} [CommRing R]
    {ι : Type z} [Fintype ι] [DecidableEq ι] {a b n q p h : ℕ}
theorem orbitPolynomial_map (f : A →+* R) (q n : ℕ) (P : A[X]) :
    Polynomial.map f (orbitPolynomial q n P) = orbitPolynomial q n (P.map f) := by
  simp only [orbitPolynomial,scaled,Polynomial.map_prod,Polynomial.map_comp,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,Polynomial.map_natCast,_root_.map_pow,_root_.map_natCast]

theorem orbitPolynomial_at_one (P : R[X]) (n : ℕ) (hq : (q:R) = 1) :
    orbitPolynomial q n P = P ^ n := by
  simp [orbitPolynomial,scaled,hq]

theorem aeval_matrix_map (F : Matrix ι ι A) (P : A[X]) (f : A →+* R) :
    f.mapMatrix (aeval F P) = aeval (f.mapMatrix F) (P.map f) := by
  induction P using Polynomial.induction_on with
  | C r =>
    rw [Polynomial.map_C,aeval_C,aeval_C]
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.algebraMap_eq_diagonal]
    · simp [Matrix.algebraMap_eq_diagonal,h]
  | add P Q hp hq =>
    rw [Polynomial.map_add,_root_.map_add,_root_.map_add,_root_.map_add,hp,hq]
  | monomial b r ih =>
    rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,map_mul (aeval F),
      map_mul f.mapMatrix,map_mul (aeval (f.mapMatrix F)),aeval_X,aeval_X,ih]
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Polynomial
universe u v w z
set_option maxHeartbeats 3250000
variable {A : Type u} [CommRing A] {k : Type v} [Field k] {R : Type w} [CommRing R]
    {ι : Type z} [Fintype ι] [DecidableEq ι] {a b n q p h : ℕ}
theorem matrix_annihilator {F N : Matrix ι ι k}
    (ht : F * (1 + N) = (1 + N)^q * F) (hq : (q : k) ≠ 0) (hn : N^n = 0)
    (a : ℕ) :
    ∃ P : k[X], P.Monic ∧ P ∣ F.charpoly ∧
      P.natDegree + (N ^ (a+1)).rank ≤ (N ^ a).rank ∧
      aeval F (orbitPolynomial q n P) * N ^ a = 0 := by
  let E : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  have h := congrArg E ht
  simp only [_root_.map_mul,_root_.map_add,_root_.map_pow,map_one] at h
  have hc : aeval (E F) F.charpoly = 0 := by
    rw [aeval_algHom_apply E,Matrix.aeval_self_charpoly,map_zero]
  have hz : E N ^ n = 0 := by rw [← _root_.map_pow,hn,map_zero]
  obtain ⟨P,hp,hd,hl,hw⟩ := annihilator_of_power_rank h hq hz a hc
  rw [← _root_.map_pow,← _root_.map_pow] at hl
  refine ⟨P,hp,hd,hl,E.injective ?_⟩
  rw [_root_.map_mul,_root_.map_pow,← aeval_algHom_apply,map_zero]
  exact hw
end BUFM.TameGeometry.JordanLabel
end
end


-- Positive.DescendingThroughPowersOfTameInertia
section


/-! # Eliminating off-diagonal terms by descending through powers of inertia -/
noncomputable section
namespace BUFM.TameGeometry.Cyclic
open Matrix Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
variable {R : Type u} [CommRing R]
    {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ]
omit [DecidableEq κ] [DecidableEq γ] in
theorem block_at_power {Φ J : Matrix ι ι R} {q : ℕ}
    (ht : Φ * (1+J) = (1+J)^q * Φ)
    {F : Matrix κ ι R} {G : Matrix ι γ R} {A : Matrix κ κ R} {B : Matrix γ γ R}
    (hf : F * Φ = A * F) (hg : Φ * G = G * B) (a : ℕ)
    (h : ∀ b, a < b → F * J^b * G = 0) :
    A * (F * J^a * G) = q^a • ((F * J^a * G) * B) := by
  let f : Matrix ι ι R →+ Matrix κ γ R :=
    { toFun := fun x ↦ F * x * G * B
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul] }
  have hf' : ∀ b, a < b → f (J^b) = 0 := by
    intro b hb
    change F * J^b * G * B = 0
    rw [h b hb,Matrix.zero_mul]
  calc
    _ = F * (Φ * J^a) * G := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hf,Matrix.mul_assoc F Φ]
    _ = f (((1+J)^q-1)^a) := by
      rw [tame_power ht]
      change F * (((1+J)^q-1)^a * Φ) * G = F * ((1+J)^q-1)^a * G * B
      simp only [Matrix.mul_assoc,hg]
    _ = _ := leading_power J q a f hf'

omit [DecidableEq κ] [DecidableEq γ] in
theorem all_off_diagonal {Φ J : Matrix ι ι R} {q : ℕ}
    (hn : IsNilpotent J) (ht : Φ * (1+J) = (1+J)^q * Φ)
    {F : Matrix κ ι R} {G : Matrix ι γ R} {A : Matrix κ κ R} {B : Matrix γ γ R}
    (hf : F * Φ = A * F) (hg : Φ * G = G * B)
    (he : ∀ a : ℕ, ∀ Z : Matrix κ γ R, A * Z = q^a • (Z * B) → Z = 0) :
    ∀ a : ℕ, F * J^a * G = 0 := by
  obtain ⟨n,hn⟩ := hn
  have aux (r x : ℕ) (hx : n ≤ r + x) : ∀ a : ℕ, x ≤ a → F * J^a * G = 0 := by
    induction r generalizing x with
    | zero =>
      intro a ha
      have e : J^a = 0 := by
        rw [show a = n + (a-n) by omega,pow_add,hn,zero_mul]
      rw [e,Matrix.mul_zero,Matrix.zero_mul]
    | succ r ih =>
      intro a ha
      exact he a _ (block_at_power ht hf hg a fun b hb ↦ ih (x+1) (by omega) b (by omega))
  exact fun a ↦ aux n a (by omega) a le_rfl
end BUFM.TameGeometry.Cyclic

end
end


-- Positive.SeparationOfResiduallyDistinctTameBlocks
section



/-! # The Sylvester equation for blocks with distinct residual eigenvalues -/
noncomputable section
namespace BUFM.TameGeometry.Cyclic
open Matrix Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
variable {R : Type u} [CommRing R]
    {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ]
def primary [IsLocalRing R] (A : Matrix ι ι R) (a : ResidueField R) : Prop :=
  IsNilpotent ((residue R).mapMatrix A - algebraMap (ResidueField R) _ a)

theorem primary_unit [IsLocalRing R] {B : Matrix κ κ R} {a b : ResidueField R}
    (hb : primary B b) (ha : a ≠ b) :
    IsUnit ((residue R).mapMatrix B - algebraMap (ResidueField R) (Matrix κ κ _) a) := by
  let Y := (residue R).mapMatrix B - algebraMap (ResidueField R) _ b
  have hY : IsNilpotent Y := hb
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ha))).map
    (algebraMap (ResidueField R) (Matrix κ κ (ResidueField R)))
  have hh := hY.isUnit_add_right_of_commute hu (Algebra.commutes (b-a) Y).symm
  rw [map_sub] at hh
  convert hh using 1
  dsimp only [Y]
  abel

theorem sylvester [IsLocalRing R] {A : Matrix ι ι R} {B : Matrix κ κ R}
    {a b : ResidueField R} (hA : primary A a) (hB : primary B b) (hne : a ≠ b)
    (Z : Matrix ι κ R) (h : A * Z = Z * B) : Z = 0 := by
  obtain ⟨r,hr⟩ := residue_surjective (R := R) a
  let A₀ := A - algebraMap R (Matrix ι ι R) r
  let B₀ := B - algebraMap R (Matrix κ κ R) r
  have ha : IsNilpotent ((residue R).mapMatrix A₀) := by
    dsimp only [A₀]
    rw [map_sub,scalar_change,hr]
    exact hA
  have hb : IsUnit ((residue R).mapMatrix B₀) := by
    dsimp only [B₀]
    rw [map_sub,scalar_change,hr]
    exact primary_unit hB hne
  have ht : A₀ * Z = Z * B₀ := by
    dsimp only [A₀,B₀]
    rw [Matrix.sub_mul,Matrix.mul_sub,h,scalar_rect]
  have hc := polynomial_rect ht A₀.charpoly
  rw [Matrix.aeval_self_charpoly,Matrix.zero_mul] at hc
  let W := aeval B₀ A₀.charpoly
  have hz : Z * W = 0 := hc.symm
  have hw : IsUnit W.det := annihilator_unit A₀ B₀ ha hb
  calc
    Z = Z * (W * W⁻¹) := by rw [Matrix.mul_nonsing_inv W hw,Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc,hz,Matrix.zero_mul]

theorem separated_powers [IsLocalRing R] {Φ J : Matrix ι ι R} {q : ℕ}
    (hn : IsNilpotent J) (ht : Φ * (1+J) = (1+J)^q * Φ)
    (hq : (q : ResidueField R) = 1)
    {F : Matrix κ ι R} {G : Matrix ι γ R} {A : Matrix κ κ R} {B : Matrix γ γ R}
    (hf : F * Φ = A * F) (hg : Φ * G = G * B)
    {a b : ResidueField R} (hA : primary A a) (hB : primary B b) (hne : a ≠ b) :
    ∀ k : ℕ, F * J^k * G = 0 := by
  apply all_off_diagonal hn ht hf hg
  intro k Z h
  have hu : primary (q^k • B) b := by
    unfold primary
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ResidueField R),Nat.cast_pow,hq,one_pow,one_smul]
    exact hB
  apply sylvester hA hu hne
  rw [Matrix.mul_smul,h]
end BUFM.TameGeometry.Cyclic

end
end


-- Positive.FrobeniusPrimarySummandsAreStableUnderTameInertia
section


/-! # Tame inertia stabilizes the lifted primary summands -/
noncomputable section
namespace BUFM.TameGeometry.Cyclic
open Matrix Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
variable {R : Type u} [CommRing R]
    {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ]
structure Decomposition [IsLocalRing R] (Φ : Matrix ι ι R) {I : Type v} [Fintype I]
    (d : I → ℕ) where
  col (i : I) : Matrix ι (Fin (d i)) R
  row (i : I) : Matrix (Fin (d i)) ι R
  left (i : I) : row i * col i = 1
  total : ∑ i, col i * row i = 1
  block (i : I) : Matrix (Fin (d i)) (Fin (d i)) R
  onRow (i : I) : row i * Φ = block i * row i
  onCol (i : I) : Φ * col i = col i * block i
  eig : I → ResidueField R
  distinct : Function.Injective eig
  primaryAt (i : I) : primary (block i) (eig i)

variable [IsLocalRing R] {I : Type v} [Fintype I] {d : I → ℕ}
    {Φ J : Matrix ι ι R} {q : ℕ}

def Decomposition.part (D : Decomposition Φ d) (X : Matrix ι ι R) (i : I) :=
  D.row i * X * D.col i

theorem disjoint (D : Decomposition Φ d) {i j : I} (hne : i ≠ j) :
    D.row i * D.col j = 0 := by
  apply sylvester (D.primaryAt i) (D.primaryAt j) (D.distinct.ne hne)
  rw [← Matrix.mul_assoc, ← D.onRow, Matrix.mul_assoc, D.onCol, Matrix.mul_assoc]

theorem preserved (D : Decomposition Φ d) (hn : IsNilpotent J)
    (ht : Φ * (1+J) = (1+J)^q * Φ) (hq : (q : ResidueField R) = 1) (i : I) :
    J * D.col i = D.col i * D.part J i := by
  classical
  calc
    J * D.col i = (∑ k, D.col k * D.row k) * (J * D.col i) := by
      rw [D.total,Matrix.one_mul]
    _ = D.col i * D.part J i := by
      rw [Matrix.sum_mul,Finset.sum_eq_single i]
      · rw [Decomposition.part, Matrix.mul_assoc,Matrix.mul_assoc]
      · intro j _ hji
        have hz := separated_powers hn ht hq (D.onRow j) (D.onCol i)
          (D.primaryAt j) (D.primaryAt i) (D.distinct.ne hji) 1
        rw [pow_one,Matrix.mul_assoc] at hz
        rw [Matrix.mul_assoc,hz,Matrix.mul_zero]
      · simp

theorem nilpart (D : Decomposition Φ d) (hn : IsNilpotent J)
    (ht : Φ * (1+J) = (1+J)^q * Φ) (hq : (q : ResidueField R) = 1) (i : I) :
    IsNilpotent (D.part J i) := by
  have he := preserved D hn ht hq i
  obtain ⟨k,hk⟩ := hn
  have h := polynomial_rect he (X ^ k)
  rw [map_pow,map_pow,aeval_X,aeval_X,hk,Matrix.zero_mul] at h
  refine ⟨k,?_⟩
  calc
    _ = D.row i * (D.col i * D.part J i ^ k) := by
      rw [← Matrix.mul_assoc,D.left,Matrix.one_mul]
    _ = 0 := by rw [← h,Matrix.mul_zero]
end BUFM.TameGeometry.Cyclic

end
end


-- Positive.KernelOfAllCocycles
section





/-! # Simultaneous vanishing of all cocycles on the kernel of the action -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

open Primes Reduction Reduction.Classes Topology
variable {K : Type u} [Field K] [NumberField K] {G M : Type u}
    [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M} {π : GK K →* G} {U : Set (Place K)}

omit [NumberField K] in
def trivialOn (A : Action G M) (π : GK K →* G) : Subgroup (GK K) where
  carrier := {x | x ∈ (A.comp π).ker ∧ ∀ z : cocycles A, z.val (π x) = 0}
  one_mem' := ⟨Subgroup.one_mem _,fun z ↦ by rw [map_one,Z₁.unit z.property]⟩
  mul_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    refine ⟨Subgroup.mul_mem _ hx hy, fun z ↦ ?_⟩
    rw [map_mul,Z₁.rule z.property,h,k,map_zero,zero_add]
  inv_mem' := by
    rintro x ⟨hx,h⟩
    refine ⟨Subgroup.inv_mem _ hx,fun z ↦ ?_⟩
    have he := Z₁.rule z.property (π x⁻¹) (π x)
    rw [← map_mul,inv_mul_cancel,map_one,Z₁.unit z.property,h,map_zero,add_zero] at he
    exact he.symm

omit [NumberField K] in
theorem trivial_closed (hπ : Continuous π) (ha : IsLocallyConstant A) :
    IsClosed (trivialOn A π : Set (GK K)) := by
  change IsClosed ({x | A (π x) = 1} ∩ {x | ∀ z : cocycles A, z.val (π x) = 0})
  rw [Set.setOf_forall]
  exact ((ha.comp_continuous hπ).isClosed_fiber 1).inter
    (isClosed_iInter fun z : cocycles A ↦ (z.property.1.comp_continuous hπ).isClosed_fiber 0)

omit [NumberField K] in
def restrictedCharacter (A : Action G M) (π : GK K →* G) (z : cocycles A) :
    (A.comp π).ker →* Multiplicative M where
  toFun x := Multiplicative.ofAdd (z.val (π x.val))
  map_one' := by
    change Multiplicative.ofAdd (z.val (π 1)) = _
    rw [map_one,Z₁.unit z.property]
    rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (z.val (π (x.val*y.val))) = _
    rw [map_mul,Z₁.rule z.property,show A (π x.val) = 1 from x.property,
      AddMonoid.End.one_apply]
    rfl

end BUFM.CompactSupport.Segment

end
end


-- Positive.OpenCocycleKernel
section


/-! # The common kernel is open by bounded-exponent class field theory -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

open Primes Reduction Reduction.Classes Topology
variable {K : Type u} [Field K] [NumberField K] {G M : Type u}
    [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M} {π : GK K →* G} {U : Set (Place K)}

omit [NumberField K] in
theorem trivial_abelian (A : Action G M) (π : GK K →* G) :
    AbelianMod (A.comp π).ker (trivialOn A π) := by
  intro x hx y hy
  let a : (A.comp π).ker := ⟨x,hx⟩
  let b : (A.comp π).ker := ⟨y,hy⟩
  refine ⟨(a*b*(b*a)⁻¹).property,fun z ↦ ?_⟩
  change Multiplicative.toAdd (restrictedCharacter A π z (a*b*(b*a)⁻¹)) = 0
  have e : restrictedCharacter A π z (a*b*(b*a)⁻¹) = 1 := by
    rw [map_mul,map_inv,map_mul,map_mul,mul_comm (restrictedCharacter A π z b),mul_inv_cancel]
  rw [e]
  rfl

omit [NumberField K] in
theorem trivial_power (A : Action G M) (π : GK K →* G) :
    ∀ x ∈ (A.comp π).ker, x ^ Nat.card M ∈ trivialOn A π := by
  intro x hx
  let a : (A.comp π).ker := ⟨x,hx⟩
  refine ⟨(a^Nat.card M).property,fun z ↦ ?_⟩
  change Multiplicative.toAdd (restrictedCharacter A π z (a^Nat.card M)) = 0
  rw [map_pow,toAdd_pow,card_nsmul_eq_zero']

theorem trivial_open [Finite M] (h : HilbertClass K) (l : LocalGeneration K) (hu : U.Finite)
    (q : Restricted U π) (ha : IsLocallyConstant A) :
    IsOpen (trivialOn A π : Set (GK K)) := by
  have hπ := q.quotient.continuous
  refine bounded h l hu ((ha.comp_continuous hπ).isOpen_fiber 1)
    (fun _ hx ↦ hx.1) (trivial_closed hπ ha) (trivial_abelian A π) ?_ Nat.card_pos
    (trivial_power A π)
  intro v hv w hw x hx hi
  exact ⟨hx,fun z ↦ by rw [q.unramified hv w hw x hi,Z₁.unit z.property]⟩

end BUFM.CompactSupport.Segment

end
end


-- Positive.GlobalCocycleFiniteness
section



/-! # Finiteness of global one-cocycles for every finite continuous module -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

open Primes Reduction Reduction.Classes Topology
variable {K : Type u} [Field K] [NumberField K] {G M : Type u}
    [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M} {π : GK K →* G} {U : Set (Place K)}

theorem global_finite [Finite M] (h : HilbertClass K) (l : LocalGeneration K) (hu : U.Finite)
    (q : Restricted U π) (ha : IsLocallyConstant A) : Finite (cocycles A) := by
  let D := trivialOn A π
  haveI := top_group (K := K)
  haveI := compact_galois (K := K)
  haveI := D.quotient_finite_of_isOpen (trivial_open h l hu q ha)
  let r (z : cocycles A) (x : GK K ⧸ D) := z.val (π x.out)
  have e (z : cocycles A) (x : GK K) : r z x = z.val (π x) := by
    obtain ⟨d,hd⟩ := QuotientGroup.mk_out_eq_mul D x
    unfold r
    rw [hd,map_mul,Z₁.rule z.property,d.property.2 z,map_zero,add_zero]
  apply Finite.of_injective r
  intro z y he
  apply Subtype.ext
  funext g
  obtain ⟨x,rfl⟩ := q.quotient.surjective g
  rw [← e,← e,he]

theorem h_one_finite [Finite M] (h : HilbertClass K) (l : LocalGeneration K) (hu : U.Finite)
    (q : Restricted U π) (ha : IsLocallyConstant A) : Finite (HOne A) :=
  letI := global_finite h l hu q ha
  classes_finite _ _

end BUFM.CompactSupport.Segment

end
end


-- Positive.RealCupKernel
section




/-! # The archimedean cup test detects characters on the norm kernel -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes
universe u v w
set_option maxHeartbeats 1200000

variable {G M W : Type u} [Group G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {c : G} {b : G → G → M}


open scoped Classical
variable [TopologicalSpace G]

def test (v : M) (g : G) : M := if g = 1 then 0 else v

theorem test_cycle [DiscreteTopology G] (hc : Involution c) {v : M} (h : norm A c v = 0) :
    Z₁ A (test v) := by
  rw [norm_eq] at h
  apply Z₁.of_rule (.of_discrete _)
  intro g k
  rcases hc.split g with rfl|rfl <;> rcases hc.split k with rfl|rfl <;>
    simp [test,hc.ne,hc.square,h]

omit [TopologicalSpace G] in
theorem cup_eval (hc : Involution c) (hd : ∀ w, D c w = -w)
    {z : G → M →+ W} {v : M} (h : norm A c v = 0)
    {f : G → W} (e : cup₁ A D (test v) z = d₁ D f) : z c v = 0 := by
  have e₁ := congrFun (congrFun e 1) 1
  simp [cup₁,d₁,test] at e₁
  have e₂ := congrFun (congrFun e c) c
  have h' : A c v = -v := eq_neg_of_add_eq_zero_right ((norm_eq v).symm.trans h)
  simpa [cup₁,dual_apply,d₁,test,hc.ne,hc.square,inv_eq_of_mul_eq_one_right hc.square,hd,h',
    e₁.symm] using e₂

end BUFM.CompactSupport.AtReal

end
end


-- Positive.RealCupPerfect
section


/-! # Right nondegeneracy in degree one at a real place -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes
universe u v w
set_option maxHeartbeats 1200000

variable {G M W : Type u} [Group G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {c : G} {b : G → G → M}


variable [TopologicalSpace G] {K : Type u} [Field K] {p a : ℕ}
    {D' : Action G (Mu K p a)}

theorem norm_boundary (hc : Involution c) (hd : ∀ w, D' c w = -w)
    (hn : ∀ x : M, p^a • x = 0) {z : G → M →+ Mu K p a}
    (hz : Z₁ (dual A D') z) (h : ∀ v, norm A c v = 0 → z c v = 0) :
    ∃ x, z = d₀ (dual A D') x := by
  obtain ⟨x,hx⟩ := factor_norm hn (norm A c) (z c) h
  refine ⟨-x,?_⟩
  funext g
  rcases hc.split g with rfl|hg
  · simp [hz.unit,d₀]
  subst g
  ext v
  rw [← hx v,norm_eq,map_add]
  simp [d₀,dual_apply,inv_eq_of_mul_eq_one_right hc.square,hd,add_comm]

theorem real_perfect {V : Type u} {S : Places G V} {v : V} {c' : S.D v}
    [DiscreteTopology (S.D v)] (hc : Involution c') (hd : ∀ w, D' (S.i v c') w = -w)
    (hn : ∀ x : M, p^a • x = 0) {t : ClassTrace D' S} (ht : FaithfulInvariant t v)
    (hA : IsLocallyConstant A) (hD : IsLocallyConstant D') : LocalPerfect t v hA hD := by
  intro z hz h
  apply norm_boundary hc hd hn hz
  intro x hx
  have hb := test_cycle hc hx
  obtain ⟨_,_,e⟩ := ht _ (local_product hA hD hb hz) (h _ hb)
  exact cup_eval hc hd hx e

end BUFM.CompactSupport.AtReal

end
end


-- Positive.EmbeddingCountOnFibre
section



/-! # Finitely many geometric lifts force an algebraic residue extension -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FiniteFibre
open Geometry
open scoped nonZeroDivisors
variable {L : Type u} [Field L] [Algebra L E] {e : R →+* E}
    {j : R →+* A} {f : A →+* E}

/-- The residue field is generated as a field by the affine coordinates. -/
def Ratios (f : A →+* E) : Prop := ∀ y : E, ∃ a b, f a / f b = y

theorem algebraic (L : Type u) [Field L] [Algebra L E] (h : Ratios f) (k : R →+* L)
    (hk : (algebraMap L E).comp k = f.comp j)
    (hfin : Finite (Extends j ((algebraMap L (AlgebraicClosure E)).comp k))) :
    Algebra.IsAlgebraic L E := by
  let t : Field.Emb L E → Extends j ((algebraMap L (AlgebraicClosure E)).comp k) :=
    fun g ↦ ⟨g.toRingHom.comp f,by
      rw [RingHom.comp_assoc,← hk,← RingHom.comp_assoc]
      exact congrArg (fun m ↦ RingHom.comp m k) (RingHom.ext (fun x ↦ g.commutes x))⟩
  have ht : Function.Injective t := by
    intro g i he
    have h' : g.toRingHom.comp f = i.toRingHom.comp f := congrArg Subtype.val he
    have he' (x) : g (f x) = i (f x) := DFunLike.congr_fun h' x
    ext y
    obtain ⟨a,b,rfl⟩ := h y
    rw [map_div₀,map_div₀,he',he']
  letI := Finite.of_injective t ht
  by_contra hh
  haveI := Algebra.transcendental_iff_not_isAlgebraic.mpr hh
  exact not_finite (Field.Emb L E)

end FiniteFibre

end BUFM.Incidence

end
end


-- Positive.GenerateAtFiniteFibre
section


/-! # Generation by the images of a finite list of affine coordinates -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FiniteFibre
open Geometry
open scoped nonZeroDivisors
variable {L : Type u} [Field L] [Algebra L E] {e : R →+* E}
    {j : R →+* A} {f : A →+* E}

theorem adjoin_top (L : Type u) [Field L] [Algebra L E] (h : Ratios f) (k : R →+* L)
    (hk : (algebraMap L E).comp k = f.comp j) (hj : j.FiniteType) :
    ∃ Z : Set E, Z.Finite ∧ IntermediateField.adjoin L Z = ⊤ := by
  letI := j.toAlgebra
  letI : Algebra.FiniteType R A := hj
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  let Z := f '' (s : Set A)
  let B := IntermediateField.adjoin L Z
  have hb (a : A) : f a ∈ B := by
    have ha : a ∈ Algebra.adjoin R (s : Set A) := by rw [hs];exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin L Z ⟨x,hx,rfl⟩
    | algebraMap x =>
      change f (j x) ∈ B
      rw [← RingHom.comp_apply,← hk]
      exact B.algebraMap_mem (k x)
    | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact B.mul_mem hx hy
  refine ⟨Z,s.finite_toSet.image f,eq_top_iff.mpr ?_⟩
  intro y _
  obtain ⟨a,b,rfl⟩ := h y
  exact B.div_mem (hb a) (hb b)

theorem finite_dimensional (L : Type u) [Field L] [Algebra L E] (h : Ratios f) (k : R →+* L)
    (hk : (algebraMap L E).comp k = f.comp j) (hj : j.FiniteType)
    (hfin : Finite (Extends j ((algebraMap L (AlgebraicClosure E)).comp k))) :
    Module.Finite L E := by
  haveI := algebraic L h k hk hfin
  obtain ⟨Z,hZ,ht⟩ := adjoin_top L h k hk hj
  haveI := hZ.to_subtype
  have hh : Module.Finite L (IntermediateField.adjoin L Z) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  rw [ht] at hh
  exact Module.Finite.of_surjective (IntermediateField.topEquiv (F := L) (E := E)).toLinearMap
    (IntermediateField.topEquiv (F := L) (E := E)).surjective

end FiniteFibre

end BUFM.Incidence

end
end


-- Positive.ResidueDenominators
section


/-! # Clearing a simultaneous denominator over the image of the base -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FiniteFibre
open Geometry
open scoped nonZeroDivisors
variable {L : Type u} [Field L] [Algebra L E] {e : R →+* E}
    {j : R →+* A} {f : A →+* E}

theorem denominators (T L : Type u) [CommRing T] [IsDomain T] [Field L] [Algebra T L]
    [IsFractionRing T L] [Algebra L E] [Module.Finite L E]
    (he : ∀ r : T, ∃ x : R, e x = algebraMap L E (algebraMap T L r)) :
    FiniteResidue e := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := L) (M := E)
  refine ⟨n,v,?_⟩
  intro y
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun L (v := v) (x := y)).mp
    (by rw [hv];exact Submodule.mem_top)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite T⁰ c
  have h (i : Fin n) : ∃ t : T, algebraMap T L t = algebraMap T L (d : T) * c i := by
    simpa only [Algebra.smul_def] using hd i
  choose t ht using h
  obtain ⟨a,ha⟩ := he d
  choose b hb using fun i ↦ he (t i)
  refine ⟨a,b,?_,?_⟩
  · rw [ha]
    rw [map_ne_zero]
    intro hx
    exact nonZeroDivisors.ne_zero d.property ((IsFractionRing.injective T L)
      (hx.trans (map_zero _).symm))
  rw [ha,← hc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb,ht,map_mul,Algebra.smul_def,mul_assoc]

end FiniteFibre

end BUFM.Incidence

end
end
