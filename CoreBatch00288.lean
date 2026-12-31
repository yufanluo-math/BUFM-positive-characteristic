import CoreBatch00274
import CoreBatch00282
import CoreBatch00283
import CoreBatch00258
import Mathlib.FieldTheory.Normal.Basic
import CoreBatch00244
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic


-- Positive.ExactPeriods
section



/-! # The two period functors on the weakly admissible subobjects -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (Fin n → F)} {x : Fin n → F}

/-- The subobject, rank and exactness parts of the filtered comparison
theorem with descent. The line assertion only identifies the period
data of a character already known to act on the quotient. -/
structure ExactPeriods (D : UnderlyingComparison B ν Φ M θ)
    (R : G →* Matrix ι ι F) (L : Lines G I F) where
  image : ∀ U hU, D.Y.WeaklyAdmissible (D.sub U hU) → Submodule F (ι → F)
  rank : ∀ U hU eU, finrank F (image U hU eU) = finrank F U
  mono : ∀ U hU eU V hV eV, D.sub U hU ≤ D.sub V hV → image U hU eU ≤ image V hV eV
  stable : ∀ U hU eU, Stable R (image U hU eU)
  line : ∀ U hU eU V hV eV z τ b (δ : G →* F),
    LineLayer B Φ M θ U V z τ b → ByScalar R (image U hU eU) (image V hV eV) δ →
    L δ τ b

namespace ExactPeriods
variable {D : UnderlyingComparison B ν Φ M θ}
    (E : ExactPeriods D R L)

include E

omit [Group I] [Fintype S] in
theorem realized_line (hU : CoordinateStable Φ M θ U) (hV : CoordinateStable Φ M θ V)
    (eU : D.Y.WeaklyAdmissible (D.sub U hU)) (eV : D.Y.WeaklyAdmissible (D.sub V hV))
    {z : F} {τ : I → F} {b : ℕ}
    (h : LineLayer B Φ M θ U V z τ b) :
    ∃ δ, L δ τ b ∧ ByScalar R (E.image U hU eU) (E.image V hV eV) δ := by
  have hi := E.mono U hU eU V hV eV (D.mono _ _ _ _ h.inc)
  have hd : finrank F (E.image V hV eV) = finrank F (E.image U hU eU) + 1 := by
    rw [E.rank,E.rank,h.one]
  obtain ⟨δ,hδ⟩ := quotient_character hi hd (E.stable _ _ _) (E.stable _ _ _)
  exact ⟨δ,E.line _ _ _ _ _ _ _ _ _ δ h hδ,hδ⟩

end ExactPeriods

end Weil

end BUFM.Periods

end
end


-- Positive.CoordinateComparison
section


/-! # Deriving the coordinate realization from the ambient comparison theorems -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (Fin n → F)} {x : Fin n → F}

variable {D : UnderlyingComparison B ν (diag n a) M θ} (E : ExactPeriods D R L)

def ExactPeriods.compare (E : ExactPeriods D R L) (ha : ∀ i : Fin n, a i.val ≠ 0) :
    Comparison B M ν a θ R L where
  weak _ := inequality ha D.necessary
  sub _ h := E.image _ _ (D.balanced_sub ha h)
  rank A _ := (E.rank _ _ _).trans (dimension F A)
  mono _ _ _ _ h := E.mono _ _ _ _ _ _ (D.mono _ _ _ _ (coordinate_le F h))
  stable _ _ := E.stable _ _ _
  quotient _ hA _ hC _ _ hi hC' hM hB := E.realized_line _ _
    (D.balanced_sub ha hA) (D.balanced_sub ha hC)
    (graded θ (a := a) hA.1 hC.1 hi hC' hM hB)

end Weil

end BUFM.Periods

end
end


-- Positive.WeilModule
section




/-! # One split Weil module with its ambient comparison and exact realization -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (Fin n → F)} {x : Fin n → F}

/-- Matrices on the actual Weil module, in a basis of the given
semisimplification. The filtration and comparison are required in only
this basis. There is no ordered Galois flag in the input. -/
structure Model (R : G →* Matrix ι ι F) (u : I →* G) (ε : I → F)
    (ν : Slope F q) (a : ℕ → F) (θ : Fin n → I → F) where
  Φ : Matrix (Fin n) (Fin n) F
  M : Matrix (Fin n) (Fin n) F
  comm : Φ * diag n a = diag n a * Φ
  nil : IsNilpotent (Φ - diag n a)
  monodromy : M * Φ = (q : F) • (Φ * M)
  S : Type u
  [labels : Fintype S]
  [positive : Nonempty S]
  B : S → Filtration F n
  D : UnderlyingComparison B ν Φ M θ
  L : Lines G I F
  realize : ExactPeriods D R L
  laws : CharacterLaws u ε L

attribute [instance] Model.labels Model.positive

def at_diagonal (ha : ∀ i : Fin n, a i.val ≠ 0) (he : Φ = diag n a)
    (D : UnderlyingComparison B ν Φ M θ)
    (T : ExactPeriods D R L) : Comparison B M ν a θ R L := by
  subst Φ
  exact T.compare ha

def Model.filtered (Y : Model R u ε ν a θ) (ha : ∀ i : Fin n, a i.val ≠ 0) :
    FilteredParameter R u θ ε ν a where
  M := Y.M
  Φ := Y.Φ
  comm := Y.comm
  nil := Y.nil
  monodromy := Y.monodromy
  S := Y.S
  B := Y.B
  L := Y.L
  period h := at_diagonal ha h Y.D Y.realize
  rankOne := Y.laws.rank_one

end Weil

namespace SmoothPrincipal
variable {T : Support I F n}

/-- The period comparison is requested only for the Jacquet ordering
whose slopes have already been shown to be consecutive. -/
def FromWeil (T : Support I F n) (R : G →* Matrix ι ι F) (u : I →* G)
    (ε : I → F) (ν : Slope F q) :=
  ∀ (τ : Equiv.Perm (Fin n)) (a : ℕ → F), (∀ i, a i.val = T.frob (τ i)) →
    Split n ν a → Nonempty (Weil.Model R u ε ν a (T.inertia ∘ τ))

theorem FromWeil.orders (h : FromWeil T R u ε ν) (ht : ∀ i, T.frob i ≠ 0) :
    HasPeriods T R u ε ν := by
  intro τ a ha hs
  obtain ⟨D⟩ := h τ a ha hs
  exact ⟨D.filtered (fun i ↦ by rw [ha]; exact ht (τ i))⟩

end SmoothPrincipal

end BUFM.Periods

end
end


-- Positive.DistinctWeilRoots
section


/-! # Distinct Frobenius eigenvalues for a twist of Steinberg -/
noncomputable section
namespace BUFM.Periods

open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1600000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n q : ℕ} {ν : Slope F q} {a : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil

omit [Group I]

def progression (q : ℕ) (x : F) (i : ℕ) := (q:F)^i * x

theorem nonzero (ν : Slope F q) {x : F} (hx : x ≠ 0) (i : ℕ) :
    progression q x i ≠ 0 := mul_ne_zero (pow_ne_zero i ν.residue) hx

theorem distinct (ν : Slope F q) {x : F} (hx : x ≠ 0) :
    Function.Injective (progression q x) := by
  intro i j h
  have e := congrArg ν.val (mul_right_cancel₀ hx h)
  rw [ν.power,ν.power] at e
  exact Nat.cast_injective (R:=ℚ) e

theorem diagonal_of_simple_roots (h : Function.Injective a)
    (hc : Φ * diag n a = diag n a * Φ) (hu : IsNilpotent (Φ - diag n a)) :
    Φ = diag n a := by
  have he : Φ = diagonal (fun i ↦ Φ i i) := by
    ext i j
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ e]
    have ht := congrArg (fun X : Matrix (Fin n) (Fin n) F ↦ X i j) hc
    dsimp only [diag] at ht
    rw [mul_diagonal,diagonal_mul,mul_comm] at ht
    exact Classical.byContradiction fun hn ↦ e
      (Fin.ext (h (mul_right_cancel₀ hn ht.symm)))
  obtain ⟨d,hd⟩ := hu
  unfold diag at hd
  rw [he,diagonal_sub,diagonal_pow] at hd
  rw [he]
  apply congrArg diagonal
  funext i
  have e := congrArg (fun X : Matrix (Fin n) (Fin n) F ↦ X i i) hd
  dsimp only at e
  rw [diagonal_apply_eq,Matrix.zero_apply,Pi.pow_apply] at e
  exact sub_eq_zero.mp (Classical.byContradiction fun h₀ ↦ pow_ne_zero d h₀ e)

end Weil
end BUFM.Periods

end
end


-- Positive.TopFilteredModule
section


/-! # The Hodge number and Newton number of the entire module -/
noncomputable section
namespace BUFM.Periods

open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1600000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n q : ℕ} {ν : Slope F q} {a : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil

omit [Group I]

theorem whole : coordinate F (indices n n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [dimension,length_indices le_rfl,finrank_pi,Fintype.card_fin]

theorem total_hodge (B : S → Filtration F n) :
    hodge B ⊤ = (Fintype.card S : ℚ) * triangles n := by
  have he (s : S) : (∑ i ∈ range n, depth (B s) ⊤ (i+1)) = triangles n := by
    rw [← Filtration.minimal_sum (le_refl n)]
    apply sum_congr rfl
    intro i _
    rw [depth,inf_of_le_right (le_top : (B s).D (i+1) ≤ ⊤),(B s).dim]
  simp only [hodge,he,sum_const,card_univ,nsmul_eq_mul]

theorem total_newton (S : Type u) [Fintype S] (ν : Slope F q)
    (ha : ∀ i : Fin n, a i.val ≠ 0) (hf : ClosedFor (diag n a) ⊤) :
    newtonNumber S ν hf = (Fintype.card S : ℚ) * ∑ i ∈ range n, ν.val (a i) := by
  revert hf
  rw [← whole (F:=F) (n:=n)]
  intro hf
  rw [newton_value S ν a ha,expected,newton,sum_indices (fun i ↦ ν.val (a i)) le_rfl]

end Weil
end BUFM.Periods

end
end


-- Positive.AdmissibilitySum
section


/-! # The sum of all slopes from weak admissibility without a normalization hypothesis -/
noncomputable section
namespace BUFM.Periods

open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1600000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n q : ℕ} {ν : Slope F q} {a : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil

omit [Group I]

theorem UnderlyingComparison.total [Nonempty S] (D : UnderlyingComparison B ν Φ M θ)
    (he : Φ = diag n a) (ha : ∀ i : Fin n, a i.val ≠ 0) :
    (∑ i ∈ range n, ν.val (a i)) = (triangles n : ℚ) := by
  subst Φ
  have h := CoordinateStable.all (diag n a) M θ
  have ht := D.ambient.2.1
  rw [← D.full h,D.hodge_eq,D.newton_eq,total_hodge,total_newton S ν ha] at ht
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ht.symm

end Weil
end BUFM.Periods

end
end


-- Positive.RationalSlopeSeparation
section




/-! # A polynomial over the fixed field separating whole slope spaces -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

variable [Algebra E F] [Normal E F]

omit [Fintype I] in
theorem root (h : ∀ σ : F ≃ₐ[E] F, ∀ z, ν.val (σ z) = ν.val z)
    {y : F} (he : aeval y (minpoly E x) = 0) : ν.val x = ν.val y := by
  have hi : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  have hh := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) he (minpoly.monic hi)
  obtain ⟨σ,hσ⟩ := MulAction.mem_orbit_iff.mp ((Normal.minpoly_eq_iff_mem_orbit F).mp hh)
  change σ y = x at hσ
  rw [← hσ,h]

theorem separate (h : ∀ σ : F ≃ₐ[E] F, ∀ z, ν.val (σ z) = ν.val z)
    (a : I → Fin n → F) (ha : ∀ i j b c, ν.val (a i b) = ν.val (a j c) → b = c)
    (A : Finset (Fin n)) :
    ∃ p : E[X], ∀ i j, aeval (a i j) p = 0 ↔ j ∈ A := by
  classical
  refine ⟨∏ i, ∏ j ∈ A, minpoly E (a i j),?_⟩
  intro i j
  simp only [map_prod,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨l,_,b,hb,e⟩
    rwa [← ha l i b j (root h e)]
  · exact fun hj ↦ ⟨i,mem_univ i,j,hj,minpoly.aeval E _⟩

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.PowerSlopeSpaces
section


/-! # Eigenvalues of the linear power on all coefficient embeddings -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral


theorem valuation_power (ν : Slope F q) (hx : x ≠ 0) (k : ℕ) :
    ν.val (x ^ k) = (k : ℚ) * ν.val x := by
  induction k with
  | zero => rw [pow_zero,ν.trivial,Nat.cast_zero,zero_mul]
  | succ k ih =>
    rw [pow_succ,ν.product _ _ (pow_ne_zero k hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

variable (Y : Splits ν I t Φ k)
def eigen (x : F) (i : I) (j : Fin n) := Y.τ i (progression q x j.val ^ k)

omit [Fintype I] in
theorem distinct_slopes (hx : x ≠ 0) (hk : k ≠ 0) (i j : I) (b c : Fin n)
    (h : ν.val (eigen Y x i b) = ν.val (eigen Y x j c)) : b = c := by
  unfold eigen at h
  rw [Y.isometric,Y.isometric,valuation_power ν (nonzero ν hx _),valuation_power ν (nonzero ν hx _)] at h
  have he := mul_left_cancel₀ (show (k:ℚ) ≠ 0 from by exact_mod_cast hk) h
  unfold progression at he
  rw [ν.product _ _ (pow_ne_zero _ ν.residue) hx,ν.product _ _ (pow_ne_zero _ ν.residue) hx,
    ν.power,ν.power] at he
  exact Fin.ext (Nat.cast_injective (R:=ℚ) (add_right_cancel he))

theorem extend_kernel (F : Type u) [Field F] [Algebra K F] (s : V →ₗ[K] V) :
    (LinearMap.ker s).baseChange F = LinearMap.ker (s.baseChange F) := by
  rw [scalar_range]
  apply Eq.symm
  rw [← LinearMap.exact_iff]
  exact Module.Flat.lTensor_exact F s.exact_subtype_ker_map

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.LinearPowerCoordinates
section


/-! # Action on a single coefficient coordinate -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral
variable {a : ℕ → F}


omit [Fintype I]
theorem diagonal_power (a : ℕ → F) (z : Fin n → F) (b : Fin n) (k : ℕ) :
    ((Matrix.toLin' (diag n a) ^ k) z) b = a b.val ^ k * z b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,Matrix.toLin'_apply,diag,mulVec_diagonal]
    change a b.val * ((Matrix.toLin' (diag n a) ^ k) z) b = _
    rw [ih,pow_succ',mul_assoc]

def powered (Y : Splits ν I t Φ k) (a : ℕ → F) (i : I) (b : Fin n) : F :=
  Y.τ i (a b.val ^ k)

theorem entry (Y : Splits ν I t (diag n a) k)
    (z : F ⊗[K] V) (i : I) (b : Fin n) :
    Y.c (t.baseChange F z) i b = powered Y a i b * Y.c z i b := by
  have h := congrFun (Y.action z i) b
  rw [diagonal_power] at h
  change (Y.τ i).symm (Y.c _ i b) = _ * (Y.τ i).symm (Y.c z i b) at h
  apply (Y.τ i).symm.injective
  rw [h,map_mul,powered,RingEquiv.symm_apply_apply]

theorem power_entry (Y : Splits ν I t (diag n a) k)
    (z : F ⊗[K] V) (i : I) (b : Fin n) (m : ℕ) :
    Y.c ((t.baseChange F ^ m : Module.End F _) z) i b = powered Y a i b ^ m * Y.c z i b := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',Module.End.mul_apply,entry,ih,pow_succ',mul_assoc]

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.StringOfRegularMonodromy
section



/-! # Consecutive nonzero matrix entries in a regular monodromy block -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral


variable {M : Matrix (Fin n) (Fin n) F}
def Stepwise (M : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, M i j ≠ 0 → j.val = i.val + 1

theorem path (h : Stepwise M) (m : ℕ) (i j : Fin n) (e : (M^m) i j ≠ 0) :
    j.val = i.val + m ∧
    ∀ b c, i.val ≤ b.val → c.val = b.val + 1 → c.val ≤ j.val → M b c ≠ 0 := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero,Matrix.one_apply] at e
    by_cases h : i = j
    · subst j
      refine ⟨rfl,fun b c hb hc hj ↦ ?_⟩
      omega
    · exact (e (if_neg h)).elim
  | succ m ih =>
    rw [pow_succ,Matrix.mul_apply] at e
    obtain ⟨l,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    have hh := left_ne_zero_of_mul he
    have hl := right_ne_zero_of_mul he
    obtain ⟨ha,hb⟩ := ih l hh
    have hs := h l j hl
    refine ⟨by omega,?_⟩
    intro b c hi hc hj
    by_cases hc' : c.val ≤ l.val
    · exact hb b c hi hc hc'
    have h₁ : b = l := Fin.ext (by omega)
    have h₂ : c = j := Fin.ext (by omega)
    rwa [h₁,h₂]

theorem consecutive (h : Stepwise M) (hm : M^(n-1) ≠ 0)
    (b c : Fin n) (hc : c.val = b.val+1) : M b c ≠ 0 := by
  obtain ⟨i,j,he⟩ : ∃ i j, (M^(n-1)) i j ≠ 0 := by
    by_contra! hn
    exact hm (by ext i j; exact hn i j)
  obtain ⟨e,he⟩ := path h (n-1) i j he
  exact he b c (by omega) hc (by omega)

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.PeriodPolynomialEntry
section


/-! # Evaluation after splitting coefficients -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral
variable {a : ℕ → F}


variable (Y : Splits ν I t (diag n a) k)

omit [Fintype I] in
theorem entry_polynomial (z : F ⊗[K] V) (i : I) (b : Fin n) (p : K[X]) :
    Y.c (((aeval t p).baseChange F) z) i b =
      aeval (powered Y a i b) p * Y.c z i b := by
  change Y.c ((Module.End.baseChangeHom K F V (aeval t p)) z) i b = _
  rw [← aeval_algHom_apply]
  change Y.c ((aeval (t.baseChange F : Module.End F _) p) z) i b = _
  induction p using Polynomial.induction_on' with
  | add p p' h h' =>
    rw [map_add,LinearMap.add_apply,map_add,Pi.add_apply,Pi.add_apply,h,h',map_add,add_mul]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,
      Algebra.algebraMap_eq_smul_one,Module.End.mul_apply,LinearMap.smul_apply,
      Module.End.one_apply,← IsScalarTower.algebraMap_smul F, map_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,power_entry,map_mul,aeval_C,map_pow,aeval_X,mul_assoc]

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RegularMonodromySubsets
section


/-! # Invariant coordinate subspaces are initial segments -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral


variable {M : Matrix (Fin n) (Fin n) F}
def Initial (A : Finset (Fin n)) :=
  ∀ b c : Fin n, c.val = b.val+1 → c ∈ A → b ∈ A

theorem stepwise (ν : Slope F q) (hx : x ≠ 0)
    (hm : M * diag n (progression q x) = (q:F) • (diag n (progression q x) * M)) :
    Stepwise M := by
  intro i j he
  have hc := congrArg (fun W : Matrix (Fin n) (Fin n) F ↦ W i j) hm
  dsimp only [diag] at hc
  rw [mul_diagonal,Matrix.smul_apply,smul_eq_mul,diagonal_mul,mul_comm,← mul_assoc] at hc
  apply distinct ν hx
  rw [mul_right_cancel₀ he hc,progression,progression,pow_succ',mul_assoc]

theorem initial (h : Stepwise M) (hm : M^(n-1) ≠ 0) (hc : ClosedFor M (coordinate F A)) :
    Initial A := by
  intro b c e ha
  have h' : Pi.single c 1 ∈ coordinate F A := by
    apply supported_iff.mpr
    intro i hi
    rw [Pi.single_eq_of_ne (by intro hh; rw [hh] at hi; exact hi ha)]
  by_contra hn
  have hh := supported_iff.mp (hc _ h') b hn
  rw [Matrix.mulVec_single_one] at hh
  exact consecutive h hm b c e hh

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.PeriodKernelSupport
section


/-! # Rational kernels and support after all scalar embeddings -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral
variable {a : ℕ → F}

variable (Y : Splits ν I t (diag n a) k)

omit [Fintype I] in
theorem transported_support (τ : I → F ≃+* F) (A : Finset (Fin n)) (z : I → Fin n → F) :
    z ∈ transported τ (fun _ ↦ coordinate F A) ↔ ∀ i, ∀ b ∉ A, z i b = 0 := by
  rw [transported,Submodule.mem_pi]
  constructor
  · intro h i b hb
    obtain ⟨y,hy,e⟩ := h i (Set.mem_univ i)
    rw [← e]
    change τ i (y b) = 0
    rw [supported_iff.mp hy b hb,map_zero]
  · intro h i _
    refine ⟨fun b ↦ (τ i).symm (z i b),supported_iff.mpr ?_,?_⟩
    · intro b hb
      rw [h i b hb,map_zero]
    · funext b
      exact (τ i).apply_symm_apply _

variable [Algebra E K] [Algebra E F] [IsScalarTower E K F]

def part (t : V →ₗ[K] V) (p : E[X]) : Submodule K V :=
  LinearMap.ker (aeval t (p.map (algebraMap E K)))

omit [Fintype I] in
theorem split_kernel (p : E[X]) (h : ∀ i j, aeval (powered Y a i j) p = 0 ↔ j ∈ A) :
    Y.corresponds (part t p) (coordinate F A) := by
  rw [Splits.corresponds,part,extend_kernel]
  ext y
  obtain ⟨z,rfl⟩ := Y.c.surjective y
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,
    LinearMap.mem_ker,transported_support,← Y.c.map_eq_zero_iff]
  constructor
  · intro hz i b hb
    have e := congrFun (congrFun hz i) b
    rw [entry_polynomial,aeval_map_algebraMap] at e
    exact (mul_eq_zero.mp e).resolve_left (mt (h i b).mp hb)
  · intro hz
    funext i b
    rw [entry_polynomial,aeval_map_algebraMap]
    by_cases hb : b ∈ A
    · rw [(h i b).mpr hb,zero_mul]; rfl
    · rw [hz _ _ hb,mul_zero]; rfl

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ShiftedPowerRoots
section


/-! # Separation remains valid after applying monodromy -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

variable (Y : Splits ν I t (diag n (progression q x)) k)

omit [Fintype I] in
theorem after_shift (hx : x ≠ 0) (hk : k ≠ 0) (i j : I) (b c : Fin n)
    (h : ν.val (eigen Y x i b) = ν.val ((q:F)^k * eigen Y x j c)) :
    b.val = c.val + 1 := by
  have hn : eigen Y x j c ≠ 0 := by
    unfold eigen
    exact (_root_.map_ne_zero _).mpr (pow_ne_zero _ (nonzero ν hx _))
  rw [ν.product _ _ (pow_ne_zero _ ν.residue) hn,ν.power] at h
  unfold eigen at h
  rw [Y.isometric,Y.isometric,valuation_power ν (nonzero ν hx _),valuation_power ν (nonzero ν hx _)] at h
  unfold progression at h
  rw [ν.product _ _ (pow_ne_zero _ ν.residue) hx,ν.product _ _ (pow_ne_zero _ ν.residue) hx,
    ν.power,ν.power] at h
  have hu : (k:ℚ) ≠ 0 := by exact_mod_cast hk
  apply Nat.cast_injective (R := ℚ)
  apply mul_left_cancel₀ hu
  rw [Nat.cast_succ]
  linarith only [h]

variable [Algebra E F] [Normal E F]
theorem lower_selector (h : ∀ σ : F ≃ₐ[E] F, ∀ z, ν.val (σ z) = ν.val z)
    (hx : x ≠ 0) (hk : k ≠ 0) (ha : Initial A) :
    ∃ p : E[X], (∀ i j, aeval (eigen Y x i j) p = 0 ↔ j ∈ A) ∧
      ∀ i j, aeval ((q:F)^k * eigen Y x i j) p = 0 → j ∈ A := by
  classical
  refine ⟨∏ i, ∏ j ∈ A, minpoly E (eigen Y x i j),?_,?_⟩
  · intro i j
    simp only [map_prod,Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨l,_,b,hb,e⟩
      rwa [← distinct_slopes Y hx hk l i b j (root h e)]
    · exact fun hj ↦ ⟨i,mem_univ i,j,hj,minpoly.aeval E _⟩
  · intro i j
    simp only [map_prod,Finset.prod_eq_zero_iff]
    rintro ⟨l,_,b,hb,e⟩
    exact ha j b (after_shift Y hx hk l i b j (root h e)) hb

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.MonodromyOnKernels
section




/-! # The effect of monodromy on the defining polynomial of a slope kernel -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral


theorem intertwiners {N r : V →ₗ[K] V} (h : Function.Semiconj N t r)
    (p : K[X]) (z : V) : N ((aeval t p) z) = aeval r p (N z) := by
  induction p using Polynomial.induction_on' with
  | add p p' h h' =>
    rw [map_add,LinearMap.add_apply,map_add,h,h',map_add,LinearMap.add_apply]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,map_mul,aeval_C,map_pow,aeval_X,
      Algebra.algebraMap_eq_smul_one,Module.End.mul_apply,Module.End.mul_apply,
      LinearMap.smul_apply,Module.End.one_apply,LinearMap.smul_apply,Module.End.one_apply,
      map_smul,Module.End.pow_apply,Module.End.pow_apply,h.iterate_right m]

theorem scaled_relation {N : V →ₗ[K] V} (s : K) (h : ∀ z, N (t z) = s • t (N z))
    (p : K[X]) (z : V) :
    N ((aeval t p) z) = (aeval t (p.comp (C s * X))) (N z) := by
  rw [aeval_comp]
  apply intertwiners
  intro y
  rw [map_mul,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,Module.End.mul_apply,
    LinearMap.smul_apply,Module.End.one_apply]
  exact h y

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.PreservationByMonodromy
section


/-! # Stability under monodromy before extension of scalars -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral
variable {a : ℕ → F}

variable (Y : Splits ν I t (diag n a) k)

omit [Fintype I]
theorem test_kernel (p : K[X]) (z : V) :
    aeval t p z = 0 ↔ ∀ i b, aeval (powered Y a i b) p * Y.c (1 ⊗ₜ[K] z) i b = 0 := by
  rw [← Module.FaithfullyFlat.one_tmul_eq_zero_iff K V (A:=F),
    ← LinearMap.baseChange_tmul,← Y.c.map_eq_zero_iff]
  constructor
  · intro h i b
    rw [← entry_polynomial,h]
    rfl
  · intro h
    funext i b
    rw [entry_polynomial,h]
    rfl

variable [Algebra E K] [Algebra E F] [IsScalarTower E K F]

theorem stable_monodromy {N : V →ₗ[K] V}
    (hn : ∀ z, N (t z) = (q:K)^k • t (N z)) (p : E[X])
    (h₀ : ∀ i j, aeval (powered Y a i j) p = 0 ↔ j ∈ A)
    (h₁ : ∀ i j, aeval ((q:F)^k * powered Y a i j) p = 0 → j ∈ A) :
    ∀ z ∈ part t p, N z ∈ part t p := by
  intro z hz
  rw [part,LinearMap.mem_ker] at hz ⊢
  have h := congrArg N hz
  rw [map_zero,scaled_relation _ hn,test_kernel Y] at h
  rw [test_kernel Y]
  intro i b
  rw [aeval_map_algebraMap]
  by_cases hb : b ∈ A
  · rw [(h₀ _ _).mpr hb,zero_mul]
  have he := h i b
  rw [aeval_comp,map_mul,aeval_C,map_pow,map_natCast,aeval_X,aeval_map_algebraMap] at he
  rw [(mul_eq_zero.mp he).resolve_left (mt (h₁ i b) hb),mul_zero]

end Spectral
end BUFM.Periods.Weil.Splitting

end
end
