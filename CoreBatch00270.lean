import CoreBatch00253
import CoreBatch00257
import CoreBatch00258
import CoreBatch00259
import BUFM.FunctionalPrecision


-- Positive.UnderlyingIsocrystal
section




/-! # Testing weak admissibility before imposing coefficients or descent -/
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

/-- Underlying vector space over the maximal unramified subfield of
the semistability extension. The two numbers use the same normalization.
The inequality is tested on all subspaces stable under Frobenius and
monodromy. No coefficient or descent condition is part of this test. -/
structure Underlying where
  K : Type u
  [field : Field K]
  D : Type u
  [add : AddCommGroup D]
  [mod : Module K D]
  [finite : FiniteDimensional K D]
  frob : D → D
  monodromy : D →ₗ[K] D
  tH : Submodule K D → ℚ
  tN : Submodule K D → ℚ

attribute [instance] Underlying.field Underlying.add Underlying.mod Underlying.finite

namespace Underlying
variable (Y : Underlying.{u}) {A C : Submodule Y.K Y.D}

def Stable (A : Submodule Y.K Y.D) : Prop :=
  (∀ x ∈ A, Y.frob x ∈ A) ∧ (∀ x ∈ A, Y.monodromy x ∈ A)

def WeaklyAdmissible (A : Submodule Y.K Y.D) : Prop :=
  Y.Stable A ∧ Y.tH A = Y.tN A ∧ ∀ C ≤ A, Y.Stable C → Y.tH C ≤ Y.tN C

theorem from_ambient (h : Y.WeaklyAdmissible ⊤)
    (hs : Y.Stable A) (he : Y.tH A = Y.tN A) : Y.WeaklyAdmissible A :=
  ⟨hs,he,fun C _ ↦ h.2.2 C le_top⟩

end Underlying


namespace Splitting
open scoped TensorProduct
/-- A semistable period space, with its actual filtration before
splitting. Here K is the maximal unramified subfield of the auxiliary
field L. The q-Frobenius is the f-th power of absolute Frobenius. Only a
power acting linearly over K is used for determinants. J accounts for
the coefficient embeddings over one label. -/
structure Period (B : S → Filtration F n) (ν : Slope F q) where
  labels : Nonempty S
  K : Type u
  [fieldK : Field K]
  [embed : Algebra K F]
  L : Type u
  [fieldL : Field L]
  [extendsK : Algebra K L]
  [over : Algebra L F]
  V : Type u
  [add : AddCommGroup V]
  [moduleV : Module K V]
  [finite : FiniteDimensional K V]
  φ : V → V
  inj : Function.Injective φ
  monodromy : V →ₗ[K] V
  f : ℕ
  residue : 0 < f
  k : ℕ
  positive : k ≠ 0
  t : V →ₗ[K] V
  power : ∀ x, t x = φ^[f*k] x
  J : Type u
  [fin : Fintype J]
  [mult : Nonempty J]
  H : Filtered L (L ⊗[K] V) B J

attribute [instance] Period.fieldK Period.embed Period.fieldL Period.extendsK Period.over
  Period.add Period.moduleV Period.finite Period.fin Period.mult

end Splitting
end Weil

end BUFM.Periods

end
end


-- Positive.RestrictionOfPeriodScalars
section


/-! # The weak admissibility test after forgetting coefficients -/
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


namespace Splitting.Period
open scoped TensorProduct
variable (P : Period B ν) {A₀ : Submodule P.K P.V}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3600000

def fixed (A₀ : Submodule P.K P.V) := ∀ x ∈ A₀, P.φ x ∈ A₀

omit [Fintype S]
theorem repeated (h : P.fixed A₀) (m : ℕ) (x : P.V) (hx : x ∈ A₀) :
    P.φ^[m] x ∈ A₀ := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact h _ ih

def onPart (A₀ : Submodule P.K P.V) (h : P.fixed A₀) : Module.End P.K A₀ :=
  P.t.restrict (fun x hx ↦ by rw [P.power]; exact P.repeated h _ x hx)

theorem part_injective (h : P.fixed A₀) : Function.Injective (P.onPart A₀ h) := by
  intro x y e
  have a : P.t x.val = P.t y.val := congrArg Subtype.val e
  rw [P.power,P.power] at a
  exact Subtype.ext (P.inj.iterate _ a)

def forget : Underlying.{u} := by
  classical
  exact {
    K := P.K
    D := P.V
    frob := P.φ
    monodromy := P.monodromy
    tH := fun C ↦ P.H.number (C.baseChange P.L)
    tN := fun C ↦ if h : P.fixed C then number ν P.J P.k (P.onPart C h) else 0
  }

theorem at_frob (h : P.fixed A₀) :
    P.forget.tN A₀ = number ν P.J P.k (P.onPart A₀ h) := by
  classical
  exact dif_pos h

end Splitting.Period

end Weil

end BUFM.Periods

end
end


-- Positive.WeakPeriodRestriction
section


/-! # Restricting a weakly admissible object to a balanced stable summand -/
noncomputable section
namespace BUFM.Periods.Weil.Underlying
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {Y : Underlying.{u}} {A : Submodule Y.K Y.D}

def restrict (A : Submodule Y.K Y.D) (h : Y.Stable A) : Underlying.{u} where
  K := Y.K
  D := A
  frob x := ⟨Y.frob x.val,h.1 _ x.property⟩
  monodromy := Y.monodromy.restrict h.2
  tH B := Y.tH (B.map A.subtype)
  tN B := Y.tN (B.map A.subtype)

theorem stable_image (h : Y.Stable A) (C : Submodule Y.K A)
    (hC : (Y.restrict A h).Stable C) : Y.Stable (C.map A.subtype) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hC.1 x hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hC.2 x hx,rfl⟩

theorem weak_restrict (h : Y.WeaklyAdmissible A) :
    (Y.restrict A h.1).WeaklyAdmissible ⊤ := by
  refine ⟨⟨fun _ _ ↦ trivial,fun _ _ ↦ trivial⟩,?_,?_⟩
  · change Y.tH (Submodule.map A.subtype ⊤) = Y.tN (Submodule.map A.subtype ⊤)
    rw [Submodule.map_subtype_top,h.2.1]
  intro C _ hC
  exact h.2.2 _ (Submodule.map_subtype_le A C) (stable_image h.1 C hC)

end BUFM.Periods.Weil.Underlying

end
end


-- Positive.TheBoundsOfTheUnderlyingHodgeFiltration
section


/-! # Recovering the bounds and inclusions before splitting the filtration -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 395000
variable {K V F S J : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Field F] [Algebra K F] [Fintype S] [Fintype J]
    {n p q : ℕ} {B : S → Filtration F n} {ν : Slope F q}

namespace Filtered
variable [FiniteDimensional K V] (Y : Filtered K V B J)

theorem step_rank (i : ℕ) : finrank K (Y.fil i) = Fintype.card (S × J) * (n-i) := by
  have h := split_intersection (Y.fil i) (Y.fil i) Y.split Y.τ _ _ (Y.levels i) (Y.levels i)
  rw [inf_idem] at h
  rw [h]
  calc
    _ = ∑ _ : S × J, (n-i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [inf_idem,Filtration.dim]
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

theorem step_mono : Antitone Y.fil := by
  intro i j h
  have eq := split_intersection (Y.fil j) (Y.fil i) Y.split Y.τ _ _ (Y.levels j) (Y.levels i)
  have hei (x : S × J) : (B x.1).D j ⊓ (B x.1).D i = (B x.1).D j :=
    inf_eq_left.mpr ((B x.1).mono h)
  apply inf_eq_left.mp
  apply Submodule.eq_of_le_of_finrank_le inf_le_left
  rw [eq,Y.step_rank]
  apply le_of_eq
  symm
  calc
    _ = ∑ _ : S × J, (n-j) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hei x,Filtration.dim]
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

theorem ends_at (i : ℕ) (h : n ≤ i) : Y.fil i = ⊥ := by
  rw [← Submodule.finrank_eq_zero,Y.step_rank,Nat.sub_eq_zero_of_le h,mul_zero]

theorem starts_at : Y.fil 0 = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [Y.step_rank,Nat.sub_zero,← Module.finrank_baseChange (R := F),Y.split.finrank_eq,
    finrank_pi_fintype,finrank_pi,Fintype.card_fin,sum_const,card_univ,smul_eq_mul]

end Filtered

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheHodgeNumberFromTheActualGradedQuotients
section


/-! # The Hodge number on an arbitrary subspace from its graded quotients -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 395000
variable {K V F S J : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Field F] [Algebra K F] [Fintype S] [Fintype J]
    {n p q : ℕ} {B : S → Filtration F n} {ν : Slope F q}

namespace Filtered
variable [FiniteDimensional K V] (Y : Filtered K V B J) (A : Submodule K V)

def gradedDimension (i : ℕ) : ℕ :=
  finrank K ((A ⊓ Y.fil i : Submodule K V) ⧸
    (A ⊓ Y.fil (i+1) : Submodule K V).submoduleOf (A ⊓ Y.fil i))

theorem graded_step (i : ℕ) :
    (Y.gradedDimension A i : ℚ) =
      (finrank K (A ⊓ Y.fil i : Submodule K V) : ℚ) -
      finrank K (A ⊓ Y.fil (i+1) : Submodule K V) := by
  have h : A ⊓ Y.fil (i+1) ≤ A ⊓ Y.fil i := inf_le_inf_left A (Y.step_mono (Nat.le_succ i))
  have he := Submodule.finrank_quotient_add_finrank
    ((A ⊓ Y.fil (i+1) : Submodule K V).submoduleOf (A ⊓ Y.fil i))
  rw [(Submodule.submoduleOfEquivOfLe h).finrank_eq] at he
  rw [eq_sub_iff_add_eq,gradedDimension]
  exact_mod_cast he

theorem telescoping (d : ℕ → ℚ) (k : ℕ) :
    ∑ i ∈ range k, (i : ℚ) * (d i - d (i+1)) =
      (∑ i ∈ range k, d (i+1)) - k * d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,ih,Nat.cast_succ]
    ring

def hodgeDegree : ℚ := ∑ i ∈ range n, (i : ℚ) * (Y.gradedDimension A i : ℚ)

theorem sum_of_steps : Y.hodgeDegree A =
    ∑ i ∈ range n, (finrank K (A ⊓ Y.fil (i+1) : Submodule K V) : ℚ) := by
  unfold hodgeDegree
  simp_rw [Y.graded_step]
  rw [telescoping (fun j ↦ (finrank K (A ⊓ Y.fil j : Submodule K V) : ℚ)) n]
  rw [Y.ends_at n le_rfl,inf_bot_eq,finrank_bot,Nat.cast_zero,mul_zero,sub_zero]

theorem normalized_steps : Y.number A = Y.hodgeDegree A / Fintype.card J := by
  rw [Y.sum_of_steps,number]

end Filtered

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AbsoluteAndRelativeValuationsOfFrobenius
section


/-! # From relative to absolute Frobenius and the valuation with value one at p -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 395000
variable {K V F S J : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Field F] [Algebra K F] [Fintype S] [Fintype J]
    {n p q : ℕ} {B : S → Filtration F n} {ν : Slope F q}

namespace Period
variable (P : Period B ν)
omit [Fintype S]

/-- Scale the value at the residue cardinality to the value at p. -/
def absoluteValuation (z : F) : ℚ := P.f * ν.val z

theorem power_rule (z : F) (hz : z ≠ 0) (j : ℕ) : ν.val (z ^ j) = j * ν.val z := by
  induction j with
  | zero => rw [pow_zero,ν.trivial,Nat.cast_zero,zero_mul]
  | succ j ih =>
    rw [pow_succ,ν.product _ _ (pow_ne_zero j hz) hz,ih,Nat.cast_succ,add_mul,one_mul]

theorem normalized_at_p (h : q = p ^ P.f) : P.absoluteValuation (p : F) = 1 := by
  have he : (q : F) = (p : F) ^ P.f := by rw [← Nat.cast_pow]; exact congrArg (Nat.cast (R := F)) h
  have hn : (p : F) ≠ 0 := by
    intro hp
    exact ν.residue (by rw [he,hp,zero_pow P.residue.ne'])
  rw [absoluteValuation,← power_rule (ν := ν) _ hn,← he,ν.scale]

/-- The determinant of the linear iterate on the underlying space.
The iterate is the product of the residue degree and the exponent
chosen to kill the descent action. -/
def newtonDegree (A : Submodule P.K P.V) (h : P.fixed A) : ℚ :=
  P.absoluteValuation (algebraMap P.K F (LinearMap.det (P.onPart A h))) / (↑(P.f * P.k) : ℚ)

theorem normalized_newton (A : Submodule P.K P.V) (h : P.fixed A) :
    P.forget.tN A = P.newtonDegree A h / Fintype.card P.J := by
  have hf : (P.f : ℚ) ≠ 0 := by exact_mod_cast P.residue.ne'
  have hk : (P.k : ℚ) ≠ 0 := by exact_mod_cast P.positive
  have hj : (Fintype.card P.J : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [P.at_frob h,number,newtonDegree,absoluteValuation,Nat.cast_mul]
  field_simp
  ring

end Period

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.WeakAdmissibilityBeforeDividingByTheCoefficientMultiplicity
section


/-! # The ordinary weak admissibility condition before normalizing multiplicities -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 395000
variable {K V F S J : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Field F] [Algebra K F] [Fintype S] [Fintype J]
    {n p q : ℕ} {B : S → Filtration F n} {ν : Slope F q}

namespace Period
variable (P : Period B ν)

/-- The usual Hodge degree and Newton degree on a stable subspace. -/
def hodgeDegree (A : Submodule P.K P.V) : ℚ :=
  P.H.hodgeDegree (A.baseChange P.L)

def weak (A : Submodule P.K P.V) : Prop :=
  ∃ h : P.fixed A, (∀ x ∈ A, P.monodromy x ∈ A) ∧
    P.hodgeDegree A = P.newtonDegree A h ∧
    ∀ C ≤ A, ∀ hc : P.fixed C, (∀ x ∈ C, P.monodromy x ∈ C) →
      P.hodgeDegree C ≤ P.newtonDegree C hc

theorem normalized_hodge (A : Submodule P.K P.V) :
    P.forget.tH A = P.hodgeDegree A / Fintype.card P.J :=
  P.H.normalized_steps _

theorem weak_iff (A : Submodule P.K P.V) :
    P.weak A ↔ P.forget.WeaklyAdmissible A := by
  have hj : (0 : ℚ) < Fintype.card P.J := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨hf,hm,eq,le⟩
    refine ⟨⟨hf,hm⟩,?_,?_⟩
    · rw [P.normalized_hodge A,P.normalized_newton A hf,eq]
    rintro C hc ⟨ha,hb⟩
    rw [P.normalized_hodge C,P.normalized_newton C ha,div_le_div_iff_of_pos_right hj]
    exact le C hc ha hb
  rintro ⟨⟨hf,hm⟩,eq,le⟩
  refine ⟨hf,hm,?_,?_⟩
  · rwa [P.normalized_hodge A,P.normalized_newton A hf,div_left_inj' hj.ne'] at eq
  intro C hc ha hb
  have t := le C hc ⟨ha,hb⟩
  rwa [P.normalized_hodge C,P.normalized_newton C ha,div_le_div_iff_of_pos_right hj] at t

/-- The order isomorphism keeps the underlying vector subspace
unchanged. Additional scalar and descent conditions may be imposed. -/
def objects (invariant : Submodule P.K P.V → Prop) :
    {A : Submodule P.K P.V // invariant A ∧ P.forget.WeaklyAdmissible A} ≃o
    {A : Submodule P.K P.V // invariant A ∧ P.weak A} where
  toFun A := ⟨A.val,A.prop.1,(P.weak_iff A.val).mpr A.prop.2⟩
  invFun A := ⟨A.val,A.prop.1,(P.weak_iff A.val).mp A.prop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Period

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheValuationAtTheActualResidueCharacteristic
section


/-! # Computing the Newton degree with the valuation normalized at the coefficient prime -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 395000
variable {K V F S J : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Field F] [Algebra K F] [Fintype S] [Fintype J]
    {n p q : ℕ} {B : S → Filtration F n} {ν : Slope F q}

namespace Period
variable (P : Period B ν)

omit [Fintype S] in
theorem from_value_at_p (h : q = p ^ P.f) :
    (fun z ↦ ν.val z / ν.val (p : F)) = P.absoluteValuation := by
  have he : (P.f : ℚ) * ν.val (p : F) = 1 := P.normalized_at_p h
  have hp : ν.val (p : F) ≠ 0 := fun e ↦ by rw [e,mul_zero] at he; exact zero_ne_one he
  funext z
  rw [div_eq_iff hp,absoluteValuation,mul_right_comm,he,one_mul]

def byValuation (v : F → ℚ) (A : Submodule P.K P.V) (ha : P.fixed A) : ℚ :=
  v (algebraMap P.K F (LinearMap.det (P.onPart A ha))) / (↑(P.f * P.k) : ℚ)

def weakWith (v : F → ℚ) (A : Submodule P.K P.V) : Prop :=
  ∃ h : P.fixed A, (∀ x ∈ A, P.monodromy x ∈ A) ∧
    P.hodgeDegree A = P.byValuation v A h ∧
    ∀ C ≤ A, ∀ hc : P.fixed C, (∀ x ∈ C, P.monodromy x ∈ C) →
      P.hodgeDegree C ≤ P.byValuation v C hc

def weakAt (p : ℕ) := P.weakWith (fun z ↦ ν.val z / ν.val (p : F))

theorem weakAt_iff (h : q = p ^ P.f) (A : Submodule P.K P.V) :
    P.weakAt p A ↔ P.forget.WeaklyAdmissible A := by
  rw [weakAt,P.from_value_at_p h]
  exact P.weak_iff _

def objectsAt (h : q = p ^ P.f) (invariant : Submodule P.K P.V → Prop) :
    {A : Submodule P.K P.V // invariant A ∧ P.forget.WeaklyAdmissible A} ≃o
    {A : Submodule P.K P.V // invariant A ∧ P.weakAt p A} where
  toFun A := ⟨A.val,A.prop.1,(P.weakAt_iff h A.val).mpr A.prop.2⟩
  invFun A := ⟨A.val,A.prop.1,(P.weakAt_iff h A.val).mp A.prop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Period

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.NormalizedDeterminantsOfTwoLinearFrobeniusIterates
section


/-! # Normalized determinants with two possible linearization degrees -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3450000
set_option synthInstance.maxHeartbeats 450000
variable {K V F : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Field F] [Algebra K F] {n d q f : ℕ} {ν : Slope F q}

namespace Newton

theorem det_nonzero [FiniteDimensional K V] {T : Module.End K V}
    (hT : Function.Injective T) : algebraMap K F (LinearMap.det T) ≠ 0 := by
  have hu := (LinearMap.isUnit_iff_ker_eq_bot T).mpr (LinearMap.ker_eq_bot.mpr hT)
  exact ((hu.map LinearMap.det).map (algebraMap K F)).ne_zero

theorem compare [FiniteDimensional K V] {T U : Module.End K V}
    (hT : Function.Injective T) (hU : Function.Injective U)
    (hn : n ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (he : T ^ d = U ^ n) :
    (f:ℚ) * ν.val (algebraMap K F (LinearMap.det T)) / (↑(f*n) : ℚ) =
      (f:ℚ) * ν.val (algebraMap K F (LinearMap.det U)) / (↑(f*d) : ℚ) := by
  have h := congrArg (fun P ↦ ν.val (algebraMap K F (LinearMap.det P))) he
  dsimp only at h
  rw [map_pow,map_pow,map_pow,map_pow,Period.power_rule _ (det_nonzero hT),
    Period.power_rule _ (det_nonzero hU)] at h
  rw [Nat.cast_mul,Nat.cast_mul,div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (f:ℚ)^2 * h

end Newton
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ContributingLocal
section


/-! # Deducing principal-series support on a nonzero contribution -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F : Type u} [Field F]
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)]
    {D : Frame (L k) ι n} {w ξ : F} {z x d : ι → F}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 145000

variable [CharZero F] {V W Z : Type u} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype Z] [DecidableEq Z]
    {r : localGL L ι k →* Module.End F V} {s₀ : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {v : Z → F}

variable [TopologicalSpace (L k).Fˣ] [IsTopologicalGroup (L k).Fˣ]
    {ψ : ι → (L k).Fˣ →* F} (B : BorelModel S k D w)

include B
omit [IsTopologicalGroup (L k).Fˣ] [CharZero F] [Fact p.Prime] [Fintype J] [DecidableEq J] in
theorem BorelModel.embedding (h : D.PrincipalCriterion B.ord B.ne)
    (hr : Frame.IrreducibleSmooth (P := L k) r)
    (hn : Nontrivial (D.quotient r)) :
    ∃ ψ, Nonempty (D.PrincipalEmbedding B.ord B.ne r ψ) :=
  h V r hr hn

omit [IsTopologicalGroup (L k).Fˣ] in
theorem BorelModel.support (hj : 0 < j) (h : D.PrincipalCriterion B.ord B.ne)
    (A : Copies r s₀) (hr : Frame.IrreducibleSmooth (P := L k) r)
    (hb : FixedChart (s₀.comp (S.localLevel k).subtype) b) (hv : v ≠ 0) :
    ∃ ψ, Nonempty (D.PrincipalEmbedding B.ord B.ne r ψ) :=
  B.embedding h hr (nonzero_jacquet D hj A (hr.on_compact D.N B.compactN) hb hv)

omit [Fact p.Prime] [Fintype J] [DecidableEq J] [IsTopologicalGroup (L k).Fˣ] in
theorem BorelModel.principal (hξ : ξ ≠ 0) (hx : ∀ i, x i ≠ 0)
    (A : Copies r s₀) (E : D.PrincipalEmbedding B.ord B.ne r ψ)
    (he : ∀ i, ψ i (L k).uniformizer = (ξ / w^(n-1)) / x i) :
    Nonempty ((B.model hξ ψ).FromPrincipal hx s₀) := by
  let M := B.model hξ ψ
  exact M.of_embedding hx A _ (D.specialize B.ord B.ne M.gamma_ne hx B.iwasawa ψ he)
    E.map E.inj E.equiv

end BUFM.Control.Panel

end
end


-- Positive.ArithmeticConvention
section


/-! # Arithmetic Frobenius for the normalized local parameters -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

variable {H : Type u} [Group H] (d : P.Valuation) (hw : w ≠ 0)
    (recip : H →* P.Fˣ) (tw : H →* F)

/-- Pullback by inverse Artin, followed by the Galois normalization
and the chosen unramified twist. -/
def galoisCharacter (n : ℕ) (ψ : P.Fˣ →* F) : H →* F :=
  tw * ((ψ * (d.unramified (pow_ne_zero (n-1) hw))).comp recip)

theorem galois_uniformizer (n : ℕ) (ψ : P.Fˣ →* F) (f : H)
    (hf : recip f = P.uniformizer⁻¹) :
    ψ P.uniformizer = (tw f / w^(n-1)) / galoisCharacter d hw recip tw n ψ f := by
  have hψ := ((Group.isUnit P.uniformizer).map ψ).ne_zero
  have ht := ((Group.isUnit f).map tw).ne_zero
  simp only [galoisCharacter,MonoidHom.mul_apply,MonoidHom.comp_apply,hf,
    map_inv₀,map_inv,d.unramified_value]
  field_simp
  ring

theorem galois_unit (n : ℕ) (ψ : P.Fˣ →* F) (u : H) (x : P.Oˣ)
    (hu : recip u = P.unitEmbed x) (ht : tw u = 1) :
    ψ (P.unitEmbed x) = galoisCharacter d hw recip tw n ψ u := by
  simp only [galoisCharacter,MonoidHom.mul_apply,MonoidHom.comp_apply,hu,ht,
    d.unramified_unit,one_mul,mul_one]

end BUFM.Control.Panel

end
end


-- Positive.OldEmbedding
section



/-! # A nonzero diagonal eigenvector in an irreducible local factor -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F : Type u} [Field F]
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)]
    {D : Frame (L k) ι n} {w ξ : F} {z x d : ι → F}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 145000

variable [CharZero F] {V W Z : Type u} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype Z] [DecidableEq Z]
    {r : localGL L ι k →* Module.End F V} {s₀ : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {v : Z → F}

variable [TopologicalSpace (L k).Fˣ] [IsTopologicalGroup (L k).Fˣ]
    {ψ : ι → (L k).Fˣ →* F} (B : BorelModel S k D w)

variable {a : ι → F} {y₀ : V}

omit [Fact p.Prime] [Fintype J] [DecidableEq J] [CharZero F]
    [IsTopologicalGroup (L k).Fˣ] [TopologicalSpace (L k).Fˣ]
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)] in
def singleCopy (r : localGL L ι k →* Module.End F V) : Copies r r where
  indices := ULift.{u} Unit
  map _ := LinearMap.id
  intertwine _ _ _ := rfl
  gen := top_unique fun y _ ↦ Submodule.subset_span ⟨⟨()⟩,y,rfl⟩

omit [IsTopologicalGroup (L k).Fˣ] in
theorem BorelModel.old_support (hj : 0 < j) (h : D.PrincipalCriterion B.ord B.ne)
    (hr : Frame.IrreducibleSmooth (P := L k) r)
    (ha : Module.Finite F (FixSpace (r.comp (S.localLevel k).subtype)))
    (hy : y₀ ≠ 0) (hf : ∀ g : S.localLevel k, r g.val y₀ = y₀) :
    ∃ ψ, Nonempty (D.PrincipalEmbedding B.ord B.ne r ψ) := by
  classical
  obtain ⟨X,fX,c,hc⟩ := FixedChart.exists_chart ha
  obtain ⟨y,rfl⟩ := hc.onto (v := y₀) hf
  exact B.support hj h (singleCopy r) hr hc (v := y) (fun e ↦ hy (by rw [e,map_zero]))

omit [TopologicalSpace (L k).Fˣ] [IsTopologicalGroup (L k).Fˣ] in
theorem InductionDatum.old_vector (M : InductionDatum S k D w ξ) (hj : 0 < j)
    (h : M.Graded d) (hx : ∀ i, x i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (η : M.B →* F) (he : M.χ hx = η)
    (f : V →ₗ[F] Series.induced η) (hi : Function.Injective f)
    (hm : ∀ g v, f (r g v) = Series.action η g (f v))
    (hy : y₀ ≠ 0) (hf : ∀ g : S.localLevel k, r g.val y₀ = y₀)
    (hu : ∀ i, r (D.δ i) y₀ = a i • y₀) :
    ∃ (Z : Type u) (_ : Fintype Z) (_ : DecidableEq Z) (_ : Nonempty Z)
      (T : ι → Matrix Z Z F), Nonempty (Isotypic T (fun i ↦ a i • 1) x d) := by
  subst η
  apply M.from_vector hj h hx hd (f y₀)
  · exact fun e ↦ hy (hi (e.trans (map_zero _).symm))
  · intro g
    rw [rep,← hm,hf g]
  · intro i
    rw [rep,← hm,hu,map_smul]

end BUFM.Control.Panel

end
end


-- Positive.OldCompatibility
section



/-! # Local-global compatibility for a contributing diagonal vector -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F G : Type u} [Field F] [Group G]
    {ρ : G →* Matrix ι ι F} {τ : G} {a : ι → F}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 190000

/-- There is no requirement here on the eigenvalues of translations
or on the characteristic polynomial of inertia.  The vector can have
any nonzero multiplicity in a finite level. -/
structure OldCompatibility (S : Levels P L ι) (k : J)
    (ρ : G →* Matrix ι ι F) (τ : G) (a : ι → F) where
  [zero : CharZero F]
  [top : TopologicalSpace (localGL L ι k)]
  [group : IsTopologicalGroup (localGL L ι k)]
  [ut : TopologicalSpace (L k).Fˣ]
  [ug : IsTopologicalGroup (L k).Fˣ]
  depth : 0 < j
  n : ℕ
  D : Frame (L k) ι n
  w : F
  B : BorelModel S k D w
  support : D.PrincipalCriterion B.ord B.ne
  V : Type u
  [add : AddCommGroup V]
  [mod : Module F V]
  r : localGL L ι k →* Module.End F V
  irr : Frame.IrreducibleSmooth (P := L k) r
  adm : Module.Finite F (FixSpace (r.comp (S.localLevel k).subtype))
  v : V
  nonzero : v ≠ 0
  fixed : ∀ g : S.localLevel k, r g.val v = v
  eigen : ∀ i, r (D.δ i) v = a i • v
  Weil : Type u
  [gw : Group Weil]
  π : Weil →* G
  recip : Weil →* (L k).Fˣ
  tw : Weil →* F
  f : Weil
  u : Weil
  inertia : π u = τ
  uniformizer : recip f = (L k).uniformizer⁻¹
  value : recip u = (L k).unitEmbed D.unit
  unramified : tw u = 1
  comparison : ∀ ψ, D.PrincipalEmbedding B.ord B.ne r ψ →
    Nonempty (Monodromy.Data ρ π (fun i ↦ galoisCharacter B.ord B.ne recip tw n (ψ i)))

attribute [instance] OldCompatibility.add OldCompatibility.mod OldCompatibility.gw

end BUFM.Control.Panel

end
end


-- Positive.InertiaAtOld
section


/-! # Obtaining the old inertia comparison from one eigenvector -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F G : Type u} [Field F] [Group G]
    {ρ : G →* Matrix ι ι F} {τ : G} {a : ι → F}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 190000

theorem OldCompatibility.old (C : OldCompatibility S k ρ τ a) : OldAt ρ τ a := by
  letI := C.zero
  letI := C.top
  letI := C.group
  letI := C.ut
  letI := C.ug
  obtain ⟨ψ,⟨E⟩⟩ := C.B.old_support C.depth C.support C.irr C.adm C.nonzero C.fixed
  let χ := fun i ↦ galoisCharacter C.B.ord C.B.ne C.recip C.tw C.n (ψ i)
  have hn (g : C.Weil) (i : ι) : χ i g ≠ 0 := ((Group.isUnit g).map (χ i)).ne_zero
  have hξ : C.tw C.f ≠ 0 := ((Group.isUnit C.f).map C.tw).ne_zero
  let M := C.B.model hξ ψ
  have he (i : ι) : ψ i (L k).uniformizer = M.gamma i / χ i C.f :=
    galois_uniformizer _ _ _ _ _ _ _ C.uniformizer
  have hd (i : ι) : ψ i ((L k).unitEmbed C.D.unit) = χ i C.u :=
    galois_unit _ _ _ _ _ _ _ _ C.value C.unramified
  have hχ := C.D.specialize C.B.ord C.B.ne M.gamma_ne
    (z := fun i ↦ χ i C.f) (hn _) C.B.iwasawa ψ he
  obtain ⟨Z,fZ,dZ,nZ,T,hT⟩ := M.old_vector C.depth
    (C.B.graded hξ E.smooth (d := fun i ↦ χ i C.u) hd) (hn _) (hn _) _
    hχ E.map E.inj E.equiv C.nonzero C.fixed C.eigen
  exact ⟨C.Weil,Z,C.gw,fZ,dZ,nZ,C.π,χ,C.f,C.u,T,fun i ↦ a i • 1,
    C.inertia,C.comparison ψ E,fun _ ↦ rfl,hT⟩

end BUFM.Control.Panel

end
end


-- Positive.OldRealization
section


/-! # Forgetting auxiliary choices of order and local coordinates -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F G : Type u} [Field F] [Group G]
    {ρ : G →* Matrix ι ι F} {τ : G} {a : ι → F}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 190000

def OrderedOld {I G F : Type u} [Fintype I] [d : DecidableEq I]
    [Group G] [Field F] (ρ : G →* Matrix I I F) (τ : G) (a : I → F)
    {J O : Type u} [Fintype J] [DecidableEq J] [CommRing O] {p j : ℕ}
    [Fact p.Prime] (o : LinearOrder I) {P : Parameters J O p j} {L : J → Place.{u}}
    (S : Levels P L I) (k : J) : Prop := by
  have h : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  exact Nonempty (OldCompatibility S k ρ τ a)

/-- The level and its auxiliary depth can vary with the old place. -/
inductive OldRealization {I G F : Type u} [Fintype I] [d : DecidableEq I]
    [Group G] [Field F] (ρ : G →* Matrix I I F) (τ : G) (a : I → F) : Prop where
  | localFactor {J O : Type u} [Fintype J] [DecidableEq J] [CommRing O] {p j : ℕ}
      [Fact p.Prime] (o : LinearOrder I) {P : Parameters J O p j} {L : J → Place.{u}}
      {S : Levels P L I} {k : J} (C : @OrderedOld I G F _ d _ _ ρ τ a J O _ _ _ p j _ o P L S k) :
      OldRealization ρ τ a

section AnyOrder
variable {I : Type u} [Fintype I] [d : DecidableEq I] {M : G →* Matrix I I F}
    {b : I → F}

omit [Fintype J] [DecidableEq J] [Fact p.Prime] [Fintype ι] [LinearOrder ι] in
theorem OldRealization.old (h : OldRealization M τ b) : OldAt M τ b := by
  cases h with
  | localFactor o C =>
    have he : d = o.toDecidableEq := Subsingleton.elim _ _
    subst d
    exact OldCompatibility.old (Classical.choice C)

end AnyOrder

end BUFM.Control.Panel

end
end


-- Positive.AllPreimages
section


/-! # The ordinary projector fixes vectors divisible by all operator powers -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {O I M N J J' : Type u} [CommRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {b : Basis J O M} {b' : Basis J' O N} {c : Module.End O M} {c' : Module.End O N}

open Patch
variable {m : Ideal O} [IsHausdorff m O] {D : Module.End O M}

theorem OrdinaryPart.all_preimages (h : OrdinaryPart m b D c)
    (x : M) (hx : ∀ n : ℕ, ∃ y, (D^n) y = x) : c x = x := by
  apply b.ext_elem
  intro i
  let L := b.coord i
  change L (c x) = L x
  apply eq_of_precisions m
  intro k
  obtain ⟨n,hn⟩ := (h.limit k).exists
  obtain ⟨y,hy⟩ := hx n.factorial
  let R := D^n.factorial
  have hc : ∀ z, c (R z) = R (c z) := by
    have hh (r : ℕ) (z : M) : c ((D^r) z) = (D^r) (c z) := by
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ',Module.End.mul_apply,← h.commutes,ih,Module.End.mul_apply]
    exact hh _
  have hf : L ((R-c) (c y-y)) ∈ m^k := by
    apply functional_small b L (show m^k ≤ Ideal.comap (algebraMap O O) (m^k) from le_rfl)
    rw [map_sub,map_sub,sub_eq_zero]
    change proj _ (toMatrixAlgEquiv b (D^n.factorial)) = _
    rw [map_pow]
    exact hn
  change R y = x at hy
  rw [LinearMap.sub_apply,map_sub R,map_sub c,h.idem,sub_self,sub_zero,← hc,hy,map_sub] at hf
  exact Ideal.Quotient.eq.mpr hf

end BUFM.Control

end
end
