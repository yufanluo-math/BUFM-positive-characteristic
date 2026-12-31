import CoreBatch10276
import CoreBatch00288
import CoreBatch00270
import CoreBatch00312
import CoreBatch00274
import CoreBatch00327
import CoreBatch00345


-- Positive.PeriodFixedField
section



/-! # The rational p-adic field in the coefficients of a period comparison -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}


variable (D : CompletionData κ)

abbrev j : ℚ_[p] →+* F := IsFractionRing.lift D.scalar_injective
abbrev scalars : Algebra ℚ_[p] F := (j D).toAlgebra

theorem algebraic : letI := scalars D; Algebra.IsAlgebraic ℚ_[p] F := by
  letI := κ.toAlgebra
  letI := scalars D
  haveI : IsScalarTower ℤ_[p] ℚ_[p] F := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsFractionRing.lift_algebraMap D.scalar_injective x).symm
  haveI := D.algebraic
  exact ⟨fun y ↦ IsAlgebraic.extendScalars (IsFractionRing.injective ℤ_[p] ℚ_[p])
    (Algebra.IsAlgebraic.isAlgebraic y)⟩

theorem invariant_norm : letI := scalars D
    ∀ σ : F ≃ₐ[ℚ_[p]] F, ∀ z, ‖D.i (σ z)‖ = ‖D.i z‖ := by
  letI := scalars D
  haveI := algebraic D
  intro σ z
  exact Norms.algebraic (F := ℚ_[p]) (D.i.comp σ.toRingEquiv.toRingHom) D.i
    (fun a ↦ by
      change ‖D.i (σ (algebraMap ℚ_[p] F a))‖ = ‖a‖
      rw [σ.commutes]
      exact D.extends_padic a)
    D.extends_padic z

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.IsocrystalScalarAction
section



/-! # Rational scalar action on the ambient isocrystal -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}


/-- The residue cardinality, the rational scalar action and the two
absolute operators before passing to any subobject. -/
structure Rational (κ : ℤ_[p] →+* F) (P : Period B ν) where
  field : CompletionData κ
  unit : ∀ z, ‖field.i z‖ = 1 → ν.val z = 0
  ι : ℚ_[p] →+* P.K
  tower : ∀ z, algebraMap P.K F (ι z) = j field z
  degree : q = p ^ P.f
  add : ∀ a b, P.φ (a+b) = P.φ a + P.φ b
  lin : ∀ a z, P.φ (ι a • z) = ι a • P.φ z
  relation : ∀ z, P.monodromy (P.φ z) = (p:P.K) • P.φ (P.monodromy z)

namespace Rational
variable {P : Period B ν} (D : Rational κ P)

omit [Fintype S] in
theorem invariant (D : Rational κ P) : letI := scalars D.field
    ∀ σ : F ≃ₐ[ℚ_[p]] F, ∀ z, ν.val (σ z) = ν.val z := by
  letI := scalars D.field
  intro σ z
  by_cases h : z = 0
  · rw [h,map_zero]
  have hs : σ z ≠ 0 := (_root_.map_ne_zero _).mpr h
  have hz : ‖D.field.i z‖ ≠ 0 := norm_ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr h)
  have h₁ := D.unit (σ z * z⁻¹) (by
    rw [map_mul,map_inv₀,norm_mul,norm_inv,invariant_norm D.field σ z,mul_inv_cancel₀ hz])
  have h₂ := ν.product z z⁻¹ h (inv_ne_zero h)
  rw [ν.product _ _ hs (inv_ne_zero h)] at h₁
  rw [mul_inv_cancel₀ h,ν.trivial] at h₂
  exact add_right_cancel (h₁.trans h₂)

end Rational
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AbsoluteMonodromyRelation
section


/-! # Monodromy and the linear power of absolute Frobenius -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

namespace Rational
variable {P : Period B ν} (D : Rational κ P)
omit [Fintype S]

include D
theorem iterate_relation (m : ℕ) (z : P.V) :
    P.monodromy (P.φ^[m] z) = (p:P.K)^m • P.φ^[m] (P.monodromy z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := D.lin ((p:ℚ_[p]) ^ m)
    rw [map_pow,map_natCast] at h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',D.relation,ih,h,
      pow_succ',MulAction.mul_smul]

theorem power_relation (z : P.V) :
    P.monodromy (P.t z) = (q:P.K)^P.k • P.t (P.monodromy z) := by
  have hs : (q:P.K)^P.k = (p:P.K)^(P.f*P.k) := by
    have hd := congrArg (fun i : ℕ ↦ (i:P.K)) D.degree
    change (q:P.K) = ((p^P.f:ℕ) : P.K) at hd
    rw [hd,Nat.cast_pow,pow_mul]
  rw [P.power,P.power,hs,D.iterate_relation]

omit D in
theorem commutes (P : Period B ν) : Function.Commute P.φ P.t := by
  intro z
  rw [P.power,P.power]
  exact (Function.iterate_succ_apply' P.φ _ z).symm.trans (Function.iterate_succ_apply P.φ _ z)

end Rational
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RationalSpectralSubspaces
section





/-! # Intrinsic isocrystal subspaces and stability under commuting descent actions -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

namespace Rational
variable {P : Period B ν} (D : Rational κ P)

/-- In particular, this covers the coefficient action and the Galois
descent operators. They need only be linear over the rational field. -/
def Intrinsic (D : Rational κ P) (C : Submodule P.K P.V) :=
  ∀ g : P.V → P.V, (∀ a b, g (a+b) = g a + g b) →
    (∀ a z, g (D.ι a • z) = D.ι a • g z) →
    Function.Commute g P.t → ∀ z ∈ C, g z ∈ C

theorem spectral (D : Rational κ P) [IsAlgClosed F] (hx : x ≠ 0)
    (Y : P.Compatible (diag n (progression q x))) (hA : Initial A) :
    ∃ C : Submodule P.K P.V, P.forget.Stable C ∧ D.Intrinsic C ∧
      Y.X.corresponds C (coordinate F A) := by
  letI := D.ι.toAlgebra
  letI := scalars D.field
  haveI : IsScalarTower ℚ_[p] P.K F := IsScalarTower.of_algebraMap_eq (fun z ↦ (D.tower z).symm)
  haveI := algebraic D.field
  haveI : IsAlgClosure ℚ_[p] F := ⟨inferInstance, inferInstance⟩
  obtain ⟨f,h₀,h₁⟩ := lower_selector Y.X D.invariant hx P.positive hA
  have hi : D.Intrinsic (part P.t f) :=
    fun _ ha hs ht ↦ stable_absolute (E:=ℚ_[p]) ha hs ht f
  exact ⟨part P.t f,⟨hi P.φ D.add D.lin (commutes P),
    stable_monodromy Y.X D.power_relation f h₀ h₁⟩,hi,split_kernel Y.X f h₀⟩

end Rational
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AmbientIsocrystal
section



/-! # Descent for all invariant coordinate subspaces of a full block -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}


/-- One filtered isocrystal. No subobjects or realization of flags are
part of these data. -/
structure Ambient (κ : ℤ_[p] →+* F) (B : S → Filtration F n) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) where
  P : Period B ν
  weak : P.forget.WeaklyAdmissible ⊤
  ground : Rational κ P
  coord : P.Compatible Φ

namespace Ambient
variable (Y : Ambient κ B ν Φ)
omit [Fintype I]

theorem multiplicity {P₀ : Period B ν} (P₁ : P₀.Compatible Φ) (C : Submodule P₀.K P₀.V)
    (hc : P₁.X.corresponds C U) :
    finrank P₀.K C = Fintype.card (S × P₀.J) * finrank F U := by
  have h := split_intersection C C P₁.X.c P₁.X.τ (fun _ ↦ U) (fun _ ↦ U) hc hc
  rw [inf_idem] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  rw [inf_idem] at h
  exact h

variable [IsAlgClosed F]

theorem descends (Y : Ambient κ B ν Φ) (hx : x ≠ 0) (he : Φ = diag n (progression q x))
    (hM : M * Φ = (q:F) • (Φ * M)) (hm : M^(n-1) ≠ 0)
    (U : Submodule F (Fin n → F)) (hu : CoordinateStable Φ M θ U) :
    ∃ C : Submodule Y.P.K Y.P.V, Y.P.forget.Stable C ∧ Y.ground.Intrinsic C ∧
      Y.coord.X.corresponds C U := by
  subst Φ
  obtain ⟨A,rfl⟩ := hu.selected
  exact Y.ground.spectral hx Y.coord (initial (stepwise ν hx hM) hm hu.nil)

end Ambient
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.WeaklyAdmissibleRealization
section



/-! # The period functor with descent on weakly admissible subobjects -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}

namespace Ambient
variable (Y : Ambient κ B ν Φ)
omit [Fintype I]


/-- The inverse period functor on rational subobjects. Its source is
specified before choosing eigenvectors or a chain of submodules. Ranks
are measured before extending scalars. The last condition records the
periods of a character on a one-dimensional subquotient. -/
structure Inverse (Y : Ambient κ B ν Φ) (M : Matrix (Fin n) (Fin n) F)
    (θ : Fin n → I → F) (r : G →* Matrix ι ι F) (L : Lines G I F) where
  image : ∀ C, Y.ground.Intrinsic C → Y.P.forget.WeaklyAdmissible C → Submodule F (ι → F)
  rank : ∀ (C : Submodule Y.P.K Y.P.V) a b, finrank Y.P.K C = Fintype.card (S × Y.P.J) * finrank F (image C a b)
  stable : ∀ C a b, Stable r (image C a b)
  mono : ∀ C a b D e f, C ≤ D → image C a b ≤ image D e f
  line : ∀ C a b D e f U V z τ w (δ : G →* F),
    Y.coord.X.corresponds C U → Y.coord.X.corresponds D V →
    LineLayer B Φ M θ U V z τ w → ByScalar r (image C a b) (image D e f) δ →
    L δ τ w

variable (T : Inverse Y M θ r L)

theorem rank (T : Inverse Y M θ r L)
    (C : Submodule Y.P.K Y.P.V) (a : Y.ground.Intrinsic C) (b : Y.P.forget.WeaklyAdmissible C)
    (hc : Y.coord.X.corresponds C U) :
    finrank F (T.image C a b) = finrank F U := by
  haveI := Y.P.labels
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := S × Y.P.J))
    ((T.rank C a b).symm.trans (multiplicity Y.coord C hc))

end Ambient
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.FilteredSpacesFromKernels
section


/-! # The coordinate diagram is recovered from ambient period data -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}

namespace Ambient
variable (Y : Ambient κ B ν Φ)
omit [Fintype I]

variable [IsAlgClosed F] (hx : x ≠ 0) (he : Φ = diag n (progression q x))
    (hM : M * Φ = (q:F) • (Φ * M)) (hm : M^(n-1) ≠ 0)

def restrictions (Y : Ambient κ B ν Φ) (θ : Fin n → I → F) (hx : x ≠ 0)
    (he : Φ = diag n (progression q x)) (hM : M * Φ = (q:F) • (Φ * M)) (hm : M^(n-1) ≠ 0) :
    UnderlyingComparison B ν Φ M θ where
  P := Y.P
  ambient := Y.weak
  coord := Y.coord
  sub U hu := (Y.descends hx he hM hm U hu).choose
  stable U hu := (Y.descends hx he hM hm U hu).choose_spec.1
  descent U hu := (Y.descends hx he hM hm U hu).choose_spec.2.2

theorem intrinsic (U : Submodule F (Fin n → F)) (hu : CoordinateStable Φ M θ U) :
    Y.ground.Intrinsic ((Y.restrictions θ hx he hM hm).sub U hu) :=
  (Y.descends hx he hM hm U hu).choose_spec.2.1

def exact_restrictions (T : Inverse Y M θ r L) :
    ExactPeriods (Y.restrictions θ hx he hM hm) r L where
  image U hu a := T.image _ (Y.intrinsic hx he hM hm U hu) a
  rank U hu a := Y.rank T _ (Y.intrinsic hx he hM hm U hu) a
    ((Y.restrictions θ hx he hM hm).descent U hu)
  mono _ _ _ _ _ _ h := T.mono _ _ _ _ _ _ h
  stable _ _ a := T.stable _ _ a
  line U hu a V hv b z τ w δ hl hc := T.line _ _ a _ _ b _ _ z τ w δ
    ((Y.restrictions θ hx he hM hm).descent U hu)
    ((Y.restrictions θ hx he hM hm).descent V hv) hl hc

end Ambient
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RationalSlopeSelector
section


/-! # Rational equations for an arbitrary collection of distinct slopes -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}



/-- Separation of the valuations suffices for rational descent. -/
structure Separated (n : ℕ) (ν : Slope F q) (a : ℕ → F) : Prop where
  nz : ∀ i : Fin n, a i.val ≠ 0
  injective : Function.Injective (fun i : Fin n ↦ ν.val (a i.val))

theorem of_ordinary (hs : Split n ν a) : Separated n ν a := by
  refine ⟨fun i ↦ (hs _ i.isLt).1,?_⟩
  intro i j h
  change ν.val (a i.val) = ν.val (a j.val) at h
  rw [(hs _ i.isLt).2,(hs _ j.isLt).2] at h
  exact Fin.ext (Nat.cast_injective (R:=ℚ) h)

theorem of_progression (ν : Slope F q) (hx : x ≠ 0) :
    Separated n ν (progression q x) := by
  refine ⟨fun i ↦ nonzero ν hx _,?_⟩
  intro i j h
  change ν.val (progression q x i.val) = ν.val (progression q x j.val) at h
  unfold progression at h
  rw [ν.product _ _ (pow_ne_zero _ ν.residue) hx,ν.product _ _ (pow_ne_zero _ ν.residue) hx,
    ν.power,ν.power] at h
  exact Fin.ext (Nat.cast_injective (R:=ℚ) (add_right_cancel h))

omit [Fintype I] in
theorem distinct_powered (Y : Splits ν I t Φ k) (hs : Separated n ν a)
    (hk : k ≠ 0) (i j : I) (b c : Fin n)
    (h : ν.val (powered Y a i b) = ν.val (powered Y a j c)) : b = c := by
  unfold powered at h
  rw [Y.isometric,Y.isometric,valuation_power ν (hs.nz b),valuation_power ν (hs.nz c)] at h
  exact hs.injective (mul_left_cancel₀ (show (k:ℚ) ≠ 0 from by exact_mod_cast hk) h)

theorem selector (Y : Splits ν I t (diag n a) k)
    [Algebra E F] [Normal E F] (h : ∀ σ : F ≃ₐ[E] F, ∀ z, ν.val (σ z) = ν.val z)
    (hs : Separated n ν a) (hk : k ≠ 0) (A : Finset (Fin n)) :
    ∃ p : E[X], ∀ i j, aeval (powered Y a i j) p = 0 ↔ j ∈ A := by
  classical
  refine ⟨∏ i, ∏ j ∈ A, minpoly E (powered Y a i j),?_⟩
  intro i j
  simp only [map_prod,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨l,_,b,hb,e⟩
    rwa [← distinct_powered Y hs hk l i b j (root h e)]
  exact fun hj ↦ ⟨i,mem_univ i,j,hj,minpoly.aeval E _⟩

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.SupportInTheRationalKernel
section


/-! # Coordinates of a vector in a rational spectral kernel -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}



omit [Fintype I] in
theorem kernel_criterion (Y : Splits ν I t (diag n a) k)
    [Algebra E K] [Algebra E F] [IsScalarTower E K F] (g : E[X])
    (hg : ∀ i j, aeval (powered Y a i j) g = 0 ↔ j ∈ A) (z : V) :
    z ∈ part t g ↔ ∀ i : I,
      (fun j ↦ (Y.τ i).symm (Y.c (1 ⊗ₜ[K] z) i j)) ∈ coordinate F A := by
  rw [part,LinearMap.mem_ker,test_kernel Y]
  simp only [aeval_map_algebraMap,supported_iff,RingEquiv.map_eq_zero_iff]
  constructor
  · intro h i j hj
    exact (mul_eq_zero.mp (h i j)).resolve_left (mt (hg i j).mp hj)
  intro h i j
  by_cases hj : j ∈ A
  · rw [(hg i j).mpr hj,zero_mul]
  rw [h i j hj,mul_zero]

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.MonodromyInThePeriodBasis
section


/-! # Comparison of monodromy within a single period module -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}



def periodVector (Y : Splits ν I t Φ k) (i : I) (z : V) : Fin n → F :=
  fun j ↦ (Y.τ i).symm (Y.c (1 ⊗ₜ[K] z) i j)

/-- Transporting a basis around the factors by a power of absolute Frobenius
scales monodromy. The matrix here belongs to the period module, with no
condition involving monodromy of an automorphic parameter. -/
def Aligned (Y : Splits ν I t Φ k) (N : V →ₗ[K] V) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i, ∃ a : Fˣ, ∀ z, periodVector Y i (N z) = a.val • (M *ᵥ periodVector Y i z)

omit [Fintype I] in
theorem Aligned.stable {Y : Splits ν I t (diag n a) k} {N : V →ₗ[K] V}
    (h : Aligned Y N M) [Algebra E K] [Algebra E F] [IsScalarTower E K F] (g : E[X])
    (hg : ∀ i j, aeval (powered Y a i j) g = 0 ↔ j ∈ A)
    (hc : ClosedFor M (coordinate F A)) : ∀ z ∈ part t g, N z ∈ part t g := by
  intro z hz
  rw [kernel_criterion Y g hg] at hz ⊢
  intro i
  obtain ⟨a,ha⟩ := h i
  change periodVector Y i (N z) ∈ _
  rw [ha]
  exact (coordinate F A).smul_mem _ (hc _ (hz i))

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.DescentFromSlopeSeparation
section


/-! # Rational descent of all stable coordinate subspaces without regular monodromy -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}



namespace Ambient
omit [Fintype I]

theorem by_slopes [IsAlgClosed F] (Y : Ambient κ B ν Φ) (hs : Separated n ν a)
    (he : Φ = diag n a) (hm : Aligned Y.coord.X Y.P.monodromy M)
    (U : Submodule F (Fin n → F)) (hu : CoordinateStable Φ M θ U) :
    ∃ C : Submodule Y.P.K Y.P.V, Y.P.forget.Stable C ∧ Y.ground.Intrinsic C ∧
      Y.coord.X.corresponds C U := by
  subst Φ
  obtain ⟨A,rfl⟩ := hu.selected
  let D := Y.ground
  letI := D.ι.toAlgebra
  letI := scalars D.field
  haveI : IsScalarTower ℚ_[p] Y.P.K F := IsScalarTower.of_algebraMap_eq (fun z ↦ (D.tower z).symm)
  haveI := algebraic D.field
  haveI : IsAlgClosure ℚ_[p] F := ⟨inferInstance, inferInstance⟩
  obtain ⟨f,hf⟩ := selector Y.coord.X D.invariant hs Y.P.positive A
  have hi : D.Intrinsic (part Y.P.t f) :=
    fun _ ha hs ht ↦ stable_absolute (E:=ℚ_[p]) ha hs ht f
  exact ⟨part Y.P.t f,⟨hi Y.P.φ D.add D.lin (Rational.commutes Y.P),
    hm.stable f hf hu.nil⟩,hi,split_kernel Y.coord.X f hf⟩
end Ambient

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.PeriodComparisonBySlopes
section


/-! # Restriction of the period comparison using slope separation -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}

namespace Ambient
variable (Y : Ambient κ B ν Φ)
omit [Fintype I]

variable [IsAlgClosed F] (hs : Separated n ν a) (he : Φ = diag n a)
    (hm : Aligned Y.coord.X Y.P.monodromy M)

def slope_spaces (Y : Ambient κ B ν Φ) (θ : Fin n → I → F) (hs : Separated n ν a)
    (he : Φ = diag n a)
    (hm : Aligned Y.coord.X Y.P.monodromy M) :
    UnderlyingComparison B ν Φ M θ where
  P := Y.P
  ambient := Y.weak
  coord := Y.coord
  sub U hu := (Y.by_slopes hs he hm U hu).choose
  stable U hu := (Y.by_slopes hs he hm U hu).choose_spec.1
  descent U hu := (Y.by_slopes hs he hm U hu).choose_spec.2.2

theorem slope_intrinsic (U : Submodule F (Fin n → F)) (hu : CoordinateStable Φ M θ U) :
    Y.ground.Intrinsic ((Y.slope_spaces θ hs he hm).sub U hu) :=
  (Y.by_slopes hs he hm U hu).choose_spec.2.1

def slope_periods (T : Inverse Y M θ r L) :
    ExactPeriods (Y.slope_spaces θ hs he hm) r L where
  image U hu a := T.image _ (Y.slope_intrinsic hs he hm U hu) a
  rank U hu a := Y.rank T _ (Y.slope_intrinsic hs he hm U hu) a
    ((Y.slope_spaces θ hs he hm).descent U hu)
  mono _ _ _ _ _ _ h := T.mono _ _ _ _ _ _ h
  stable _ _ a := T.stable _ _ a
  line U hu a V hv b z τ w δ hl hc := T.line _ _ a _ _ b _ _ z τ w δ
    ((Y.slope_spaces θ hs he hm).descent U hu)
    ((Y.slope_spaces θ hs he hm).descent V hv) hl hc

end Ambient
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.OrdinaryFromAmbient
section



/-! # The local comparison on the full ordinary parameter -/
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

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}



variable [Group I] {u : I →* G} {ε : I → F} {a : ℕ → F}

/-- Data on the ambient filtered module in the basis of Frobenius
eigenlines. The monodromy matrix is the one on this module. -/
structure InOneBasis (κ : ℤ_[p] →+* F) (r : G →* Matrix ι ι F)
    (u : I →* G) (ε : I → F) (ν : Slope F q) (a : ℕ → F) (θ : Fin n → I → F) where
  M : Matrix (Fin n) (Fin n) F
  monodromy : M * diag n a = (q:F) • (diag n a * M)
  S : Type u
  [labels : Fintype S]
  B : S → Filtration F n
  Y : Ambient κ B ν (diag n a)
  inBasis : Aligned Y.coord.X Y.P.monodromy M
  L : Lines G I F
  realize : Y.Inverse M θ r L
  laws : CharacterLaws u ε L

attribute [instance] InOneBasis.labels

def InOneBasis.model [IsAlgClosed F] (D : InOneBasis κ r u ε ν a θ)
    (hs : Split n ν a) : Model r u ε ν a θ where
  Φ := diag n a
  M := D.M
  comm := rfl
  nil := ⟨1,by rw [pow_one,sub_self]⟩
  monodromy := D.monodromy
  S := D.S
  positive := D.Y.P.labels
  B := D.B
  D := D.Y.slope_spaces θ (of_ordinary hs) rfl D.inBasis
  L := D.L
  realize := D.Y.slope_periods (of_ordinary hs) rfl D.inBasis D.realize
  laws := D.laws


end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.CoefficientBasisForTheCrystal
section



/-! # Rational coefficients for a split crystalline module -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {Φ : Matrix (Fin n) (Fin n) F} {P : Period B ν} {D : P.Compatible Φ}

/-- In a basis of the crystal over K₀ tensored with a finite coefficient
field, the absolute Frobenius permutes the embeddings of K₀. The basis
on one component diagonalizes the residue Frobenius and is transported
to the others by absolute Frobenius. -/
structure CrystalBasis (P : Period B ν) (D : P.Compatible Φ) where
  R : Type u
  [ring : CommRing R]
  [alg : Algebra P.K R]
  [finite : FiniteDimensional P.K R]
  b : P.V ≃ₗ[P.K] Fin n → R
  σ : R ≃+* R
  d : Fin n → R
  frobenius : ∀ x j, b (P.φ x) j = d j * σ (b x j)
  monodromy : P.monodromy = 0
  eval : (S × P.J) → R →+* F
  coordinates : ∀ x i j, D.X.c (1 ⊗ₜ[P.K] x) i j = eval i (b x j)

attribute [instance] CrystalBasis.ring CrystalBasis.alg CrystalBasis.finite

namespace CrystalBasis
variable (X : CrystalBasis P D)

def closed (C : Submodule P.K P.V) : Prop :=
  ∀ a : X.R, ∀ x ∈ C, X.b.symm (a • X.b x) ∈ C

omit [Fintype S] in
theorem closed_part (A : Finset (Fin n)) : X.closed (RationalFrame.part X.b A) := by
  intro a x hx j hj
  rw [X.b.apply_symm_apply,Pi.smul_apply,hx j hj,smul_zero]

omit [Fintype S] in
theorem stable_part (A : Finset (Fin n)) :
    P.forget.Stable (RationalFrame.part (K := P.K) (V := P.V) X.b A) := by
  constructor
  · intro x hx j hj
    change X.b (P.φ x) j = 0
    rw [X.frobenius,hx j hj,map_zero,mul_zero]
  · intro x _
    change P.monodromy x ∈ RationalFrame.part X.b A
    rw [X.monodromy,LinearMap.zero_apply]
    exact Submodule.zero_mem _

omit [Fintype S] in
theorem split (A : Finset (Fin n)) :
    D.X.corresponds (RationalFrame.part X.b A) (coordinate F A) := by
  refine RationalFrame.corresponds _ ?_ _
  intro x i j h
  rw [X.coordinates,h,map_zero]

end CrystalBasis

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RotationOfTheUnramifiedComponents
section


/-! # Transport of coordinates through the embeddings of the unramified field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace CyclicCoordinates
variable {R E V : Type u} [CommRing R] [Field E] {f n : ℕ}
    (θ : R ≃+* (Fin f → E)) (φ : V → V) (z : V → Fin n → E)

def tuple (x : V) (j : Fin n) : R :=
  θ.symm (fun i ↦ z (φ^[i.val] x) j)

theorem tuple_apply (x : V) (i : Fin f) (j : Fin n) :
    θ (tuple θ φ z x j) i = z (φ^[i.val] x) j := by
  simp [tuple]

variable [NeZero f]

def step : (Fin f → E) ≃+* (Fin f → E) where
  toEquiv := Equiv.arrowCongr (Equiv.addRight (1 : Fin f)).symm (Equiv.refl E)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def rotate : R ≃+* R := θ.trans (step.trans θ.symm)

theorem rotate_apply (r : R) (i : Fin f) : θ (rotate θ r) i = θ r (i+1) := by
  change θ (θ.symm (step (θ r))) i = _
  rw [θ.apply_symm_apply]
  rfl

theorem index (i : Fin f) : (i+1).val = if i.val + 1 = f then 0 else i.val + 1 := by
  rw [Fin.val_add]
  change (i.val + 1 % f) % f = _
  rw [Nat.add_mod_mod]
  split
  · rename_i h
    rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

end CyclicCoordinates
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AbsoluteFrobeniusFromItsResiduePower
section


/-! # The last transition is given by the residue Frobenius -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace CyclicCoordinates
variable {R E V : Type u} [CommRing R] [Field E] {f n : ℕ}
    (θ : R ≃+* (Fin f → E)) (φ : V → V) (z : V → Fin n → E)

variable [NeZero f]

def transition (a : R) : R :=
  θ.symm fun i ↦ if i.val + 1 = f then θ a 0 else 1

theorem transport (j : Fin n) (a : R)
    (ha : ∀ x, tuple θ φ z (φ^[f] x) j = a * tuple θ φ z x j) (x : V) :
    tuple θ φ z (φ x) j = transition θ a * rotate θ (tuple θ φ z x j) := by
  apply θ.injective
  funext i
  rw [map_mul,Pi.mul_apply,rotate_apply,tuple_apply,tuple_apply,index,
    ← Function.iterate_succ_apply]
  unfold transition
  rw [θ.apply_symm_apply]
  by_cases hi : i.val + 1 = f
  · rw [if_pos hi,if_pos hi,Nat.succ_eq_add_one,hi]
    have h := congrArg (fun r ↦ θ r 0) (ha x)
    simpa only [map_mul,Pi.mul_apply,tuple_apply,Fin.val_zero,Function.iterate_zero_apply] using h
  · rw [if_neg hi,if_neg hi,one_mul]

end CyclicCoordinates
end BUFM.Periods.Weil.Splitting

end
end
