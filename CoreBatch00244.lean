import CoreBatch00118
import BUFM.BruhatProjection
import BUFM.PositiveNormalization
import BUFM.SeriesModel
import BUFM.PeriodRealization
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


-- Positive.PrefixValues
section




/-! # The joint parameters of the normalized Jacquet module -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {ι F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {n q j l : ℕ} {w ξ : F} {x ψ d : ι → F} [LinearOrder ι] {e : ι ≃o Fin n}

namespace Marked

def coordinates (e : ι ≃o Fin n) (σ : Equiv.Perm ι) (ψ : ι → F) (i : ℕ) :=
  if h : i < n then ψ (σ (e.symm ⟨i,h⟩)) else 1

def markValue (e : ι ≃o Fin n) (σ : Equiv.Perm ι) (ξ : F) (x : ι → F) (l : ℕ) :=
  ∏ i ∈ range l, coordinates e σ (fun a ↦ ξ / x a) i

def weight (F : Type u) [Field F] (q n l : ℕ) :=
  (q : F)^triangles l * (q : F)^(l*(n-l))

theorem mark_eq {σ : Equiv.Perm ι}
    (hw : w^2 = (q : F)) (hw₀ : w ≠ 0) (hl : l ≤ n)
    (ha : ∀ i, ξ / x i = w^(n-1) * ψ i) :
    markValue e σ ξ x l = weight F q n l *
      ((w^(l*(n-l)))⁻¹ * ∏ i ∈ range l, coordinates e σ ψ i) := by
  rw [weight,mul_assoc]
  apply twisted hw hl _ (normalized hw hw₀ rfl)
  intro i hi
  rw [coordinates,dif_pos hi,coordinates,dif_pos hi,ha]

theorem mark_unit (e : ι ≃o Fin n) (σ : Equiv.Perm ι) (hl : l ≤ n)
    (hξ : ξ ≠ 0) (hx : ∀ i, x i ≠ 0) : markValue e σ ξ x l ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [coordinates,dif_pos ((mem_range.mp hi).trans_le hl)]
  exact div_ne_zero hξ (hx _)

theorem mark_next (e : ι ≃o Fin n) (σ : Equiv.Perm ι) (ξ : F) (x : ι → F) (a : ι) :
    markValue e σ ξ x ((e a).val+1) = ξ * markValue e σ ξ x (e a).val / x (σ a) := by
  rw [markValue,prod_range_succ,coordinates,dif_pos (e a).isLt,
    e.symm_apply_apply,markValue]
  ring

end Marked

end BUFM.Jacquet

end
end


-- Positive.MarkedFiltration
section


/-! # Restriction of the normalized geometric lemma to finitely many diagonal matrices -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {ι F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {n q j l : ℕ} {w ξ : F} {x ψ d : ι → F} [LinearOrder ι] {e : ι ≃o Fin n}

namespace Marked

abbrev Axis (ι : Type u) (n : ℕ) := Fin (n+1) ⊕ ι

def next (e : ι ≃o Fin n) (a : ι) : Axis ι n := Sum.inl (e a).succ
def prev (e : ι ≃o Fin n) (a : ι) : Axis ι n := Sum.inl (e a).castSucc

def scale (F : Type u) [Field F] (q : ℕ) : Axis ι n → F :=
  Sum.elim (fun l ↦ weight F q n l.val) (fun _ ↦ 1)

def target (e : ι ≃o Fin n) (σ : Equiv.Perm ι) (ξ : F) (x d : ι → F) :
    Axis ι n → F :=
  Sum.elim (fun l ↦ markValue e σ ξ x l.val) (fun a ↦ d (σ a))

def component (e : ι ≃o Fin n) (σ : Equiv.Perm ι) (w : F) (ψ d : ι → F) :
    Axis ι n → F :=
  Sum.elim (fun l ↦ (w^(l.val*(n-l.val)))⁻¹ *
    ∏ i ∈ range l.val, coordinates e σ ψ i) (fun a ↦ d (σ a))

variable {A : Axis ι n → Module.End F V}

/-- The ordinary (unnormalized) action is used on the quotient, so that
the value on each layer includes the square root of the Borel modulus. -/
structure Filtration (e : ι ≃o Fin n) (A : Axis ι n → Module.End F V)
    (w : F) (ψ d : ι → F) where
  sub : ℕ → Submodule F V
  count : ℕ
  σ : ℕ → Equiv.Perm ι
  no_rep : ∀ i j, i < j → j < count → σ i ≠ σ j
  zero : sub 0 = ⊥
  full : sub count = ⊤
  layers : ∀ i < count, ∀ a, ∀ v ∈ sub (i+1),
    A a v - component e (σ i) w ψ d a • v ∈ sub i

def twist (q : ℕ) (A : Axis ι n → Module.End F V) (a : Axis ι n) :=
  scale F q a • A a

theorem scale_target (σ : Equiv.Perm ι) (hw : w^2 = (q : F)) (hw₀ : w ≠ 0)
    (ha : ∀ i, ξ / x i = w^(n-1) * ψ i) (d : ι → F) (a : Axis ι n) :
    scale F q a * component e σ w ψ d a = target e σ ξ x d a := by
  cases a with
  | inl l => exact (mark_eq hw hw₀ (Nat.le_of_lt_succ l.isLt) ha).symm
  | inr i => exact one_mul _

theorem Filtration.bruhat (D : Filtration e A w ψ d)
    (hc : ∀ a b, Commute (A a) (A b))
    (hw : w^2 = (q : F)) (hw₀ : w ≠ 0)
    (hξ : ξ ≠ 0) (hx : ∀ i, x i ≠ 0)
    (ha : ∀ i, ξ / x i = w^(n-1) * ψ i) :
    Bruhat D.sub D.count (twist q A) (fun i ↦ target e (D.σ i) ξ x d)
      D.σ (next e) (prev e) Sum.inr ξ x d := by
  refine ⟨D.zero,D.full,?_,?_,D.no_rep,?_⟩
  · intro a b v
    have hh : Commute (twist q A a) (twist q A b) :=
      ((hc a b).smul_left _).smul_right _
    exact LinearMap.congr_fun hh.eq v
  · intro i hi a v hv
    rw [← scale_target _ hw hw₀ ha,twist,LinearMap.smul_apply,MulAction.mul_smul,← smul_sub]
    exact (D.sub i).smul_mem _ (D.layers i hi a v hv)
  · intro i _ a
    exact ⟨mark_unit e _ (e a).isLt.le hξ hx,mark_next e _ _ _ a,rfl⟩

end Marked

end BUFM.Jacquet

end
end


-- Positive.TorusOperators
section


/-! # Commuting actions on the quotient by the full upper unipotent -/
noncomputable section
namespace BUFM.Jacquet
open Module Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F W B : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup B] [Module F B] {r : G →* Module.End F W} {b : B →ₗ[F] W}
    {s t : G} {N H : Subgroup G} {n : ℕ}

namespace Torus

def action (r : G →* Module.End F W) (H : Subgroup G) (s : G) (hs : s ∈ H.normalizer) :
    Module.End F (W ⧸ coinvKer r H) :=
  (coinvKer r H).mapQ (coinvKer r H) (r s) fun _ hx ↦ stable hs hx

theorem action_image (hs : s ∈ H.normalizer) (x : W) :
    action r H s hs (image r H x) = image r H (r s x) := rfl

theorem commute (hs : s ∈ H.normalizer) (ht : t ∈ H.normalizer)
    (hc : Commute s t) : Commute (action r H s hs) (action r H t ht) := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (coinvKer r H).mkQ_surjective v
  change image r H (r s (r t x)) = image r H (r t (r s x))
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,hc.eq]

theorem id_action (hs : (1 : G) ∈ H.normalizer) : action r H 1 hs = 1 := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (coinvKer r H).mkQ_surjective v
  change image r H (r 1 x) = image r H x
  rw [map_one,Module.End.one_apply]

end Torus

end BUFM.Jacquet

end
end


-- Positive.ProjectedGeometric
section



/-! # From Jacquet injectivity and the geometric lemma to separated characters -/
noncomputable section
namespace BUFM.Jacquet
open Module Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F W B : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup B] [Module F B] {r : G →* Module.End F W} {b : B →ₗ[F] W}
    {s t : G} {N H : Subgroup G} {n : ℕ}

open Matrix
variable {ι Y A : Type u} [Fintype Y] [DecidableEq Y]
    {c : (Y → F) →ₗ[F] W} {a : A → Module.End F (W ⧸ coinvKer r H)}
    {χ : ℕ → A → F} {σ : ℕ → Equiv.Perm ι} {x d : ι → F} {ξ : F}
    {t₀ t₁ t₂ : ι → A} {U V D : ι → Matrix Y Y F}
    {Z : ℕ → Submodule F (W ⧸ coinvKer r H)}

/-- Once injectivity has been proved, choose a retraction through the
coinvariants. This kills all differences and fixes the given space. -/
theorem geometric_of_jacquet (hi : Function.Injective ((Torus.image r H).comp c))
    (h : Bruhat Z n a χ σ t₀ t₁ t₂ ξ x d)
    (he : Projection ((Torus.image r H).comp c) a t₀ t₁ t₂ U V D) :
    Geometric U V D ξ x d := by
  let q := Torus.image r H
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  let P := c.comp (g.comp q)
  have inv (v) : g (q (c v)) = v := LinearMap.congr_fun hg v
  have ha : Averages (r.comp H.subtype) (fun _ ↦ P) c q (fun _ ↦ 1) := by
    refine ⟨fun _ _ e ↦ hi (congrArg q e),?_,?_,?_,fun _ ↦ isUnit_one⟩
    · exact le_of_eq (Submodule.ker_mkQ _)
    · intro h v
      exact ⟨0,fun _ _ ↦ congrArg (fun y ↦ c (g y)) (Torus.fixed r h.prop v)⟩
    · intro i v
      change c (g (q (c v))) = _
      rw [inv,one_mulVec]
  exact ⟨A,H,_,W,_,_,_,_,n,Z,a,χ,σ,t₀,t₁,t₂,_,_,c,q,_,ha,h,he⟩


end BUFM.Jacquet

end
end


-- Positive.WeilCoordinate
section


/-! # The linear support condition on a coordinate subspace -/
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

theorem single_in (F : Type u) [Field F] {i : Fin n} (hi : i ∈ A) :
    Pi.single i (1 : F) ∈ coordinate F A := by
  apply Submodule.subset_span
  exact ⟨⟨i,hi⟩,Pi.basisFun_apply _ _ _⟩

theorem supported_iff {x : Fin n → F} :
    x ∈ coordinate F A ↔ ∀ i ∉ A, x i = 0 := by
  constructor
  · intro hx i hi
    induction hx using Submodule.span_induction with
    | mem y h =>
      obtain ⟨j,rfl⟩ := h
      change Pi.basisFun F (Fin n) j.val i = 0
      rw [Pi.basisFun_apply,Pi.single_eq_of_ne (show i ≠ j.val from fun he ↦ hi (he.symm ▸ j.prop))]
    | zero => rfl
    | add y z _ _ hy hz => rw [Pi.add_apply,hy,hz,zero_add]
    | smul c y _ hy => rw [Pi.smul_apply,hy,smul_zero]
  intro hx
  rw [← (Pi.basisFun F (Fin n)).sum_repr x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ A
  · rw [Pi.basisFun_apply]
    exact Submodule.smul_mem _ _ (single_in F hi)
  rw [Pi.basisFun_repr,hx i hi,zero_smul]
  exact Submodule.zero_mem _

theorem coordinate_le (F : Type u) [Field F] (h : A ⊆ C) :
    coordinate F A ≤ coordinate F C := by
  intro x hx
  exact supported_iff.mpr (fun i hi ↦ supported_iff.mp hx i (fun hm ↦ hi (h hm)))

end BUFM.Periods

end
end


-- Positive.WeilInvariant
section


/-! # Invariance of Weil subspaces under the three operators -/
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

def ClosedFor (M : Matrix (Fin n) (Fin n) F) (U : Submodule F (Fin n → F)) :=
  ∀ x ∈ U, M *ᵥ x ∈ U

def inertiaMatrix (θ : Fin n → I → F) (t : I) := Matrix.diagonal (fun i ↦ θ i t)

structure Invariant (Φ M : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F)
    (U : Submodule F (Fin n → F)) : Prop where
  frob : ClosedFor Φ U
  nil : ClosedFor M U
  units : ∀ t, ClosedFor (inertiaMatrix θ t) U

theorem closed (h : Preserves M A) : ClosedFor M (coordinate F A) := by
  intro x hx
  refine supported_iff.mpr fun i hi ↦ ?_
  change ∑ j, M i j * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ A
  · exact mul_eq_zero_of_left (h i hi j hj) _
  exact mul_eq_zero_of_right _ (supported_iff.mp hx j hj)

theorem closed_diagonal (x : Fin n → F) (A : Finset (Fin n)) :
    ClosedFor (diagonal x) (coordinate F A) :=
  closed (fun i hi j hj ↦ diagonal_apply_ne _ (by intro h; subst j; exact hi hj))

omit [Group I] in
theorem invariant (h : Preserves M A) (a : ℕ → F) (θ : Fin n → I → F) :
    Invariant (diag n a) M θ (coordinate F A) :=
  ⟨closed_diagonal _ _,closed h,fun _ ↦ closed_diagonal _ _⟩

def restriction (h : ClosedFor Φ U) : Module.End F U :=
  (Matrix.toLin' Φ).restrict (p := U) (q := U) h

def basis (A : Finset (Fin n)) (F : Type u) [Field F] : Basis A F (coordinate F A) :=
  Basis.span ((Pi.basisFun F (Fin n)).linearIndependent.comp
    (fun i : A ↦ i.val) Subtype.val_injective)

theorem basis_value (i : A) :
    (basis A F i).val = Pi.single i.val (1 : F) :=
  (Basis.span_apply _ _).trans (Pi.basisFun_apply _ _ _)

end Weil

end BUFM.Periods

end
end


-- Positive.WeilRestrictedDet
section


/-! # The determinant of Frobenius on the selected coordinate space -/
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

variable (a : ℕ → F) (h : ClosedFor (diag n a) (coordinate F A))

include h

theorem restriction_eigen (i : A) :
    restriction h (basis A F i) = a i.val.val • basis A F i := by
  apply Subtype.ext
  change diag n a *ᵥ (basis A F i).val = a i.val.val • (basis A F i).val
  rw [basis_value,diag,diagonal_mulVec_single,mul_one]
  funext j
  by_cases hj : j = i.val
  · subst j
    simp
  rw [Pi.single_eq_of_ne hj, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]

theorem restriction_matrix :
    LinearMap.toMatrix (basis A F) (basis A F) (restriction h) =
      diagonal (fun i : A ↦ a i.val.val) := by
  ext i j
  rw [LinearMap.toMatrix_apply,restriction_eigen a h,map_smul,Basis.repr_self,
    Finsupp.smul_apply,Finsupp.single_apply]
  by_cases hij : i = j
  · subst j
    simp
  rw [diagonal_apply_ne _ hij,if_neg (Ne.symm hij),smul_zero]

theorem determinant :
    LinearMap.det (restriction h) = ∏ i ∈ A, a i.val := by
  rw [← LinearMap.det_toMatrix (basis A F),restriction_matrix a h,det_diagonal]
  exact (Finset.prod_subtype A (fun _ ↦ Iff.rfl) (fun i ↦ a i.val)).symm

end Weil

end BUFM.Periods

end
end


-- Positive.WeilNumbers
section


/-! # Hodge and Newton numbers of a stable subobject -/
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

def depth (B : Filtration F n) (U : Submodule F (Fin n → F)) (j : ℕ) :=
  finrank F (U ⊓ B.D j : Submodule F _)

def hodge (B : S → Filtration F n) (U : Submodule F (Fin n → F)) : ℚ :=
  ∑ s, ((∑ i ∈ range n, depth (B s) U (i+1)) : ℕ)

def newtonNumber (S : Type u) [Fintype S] (ν : Slope F q) (h : ClosedFor Φ U) : ℚ :=
  (Fintype.card S : ℚ) * ν.val (LinearMap.det (restriction h))

theorem valuation_product (ν : Slope F q) (a : ℕ → F) (ha : ∀ i : Fin n, a i.val ≠ 0)
    (A : Finset (Fin n)) :
    ν.val (∏ i ∈ A, a i.val) = newton ν a A := by
  unfold newton
  induction A using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,ν.trivial]
  | @insert i A hi ih =>
    rw [prod_insert hi,sum_insert hi,ν.product _ _ (ha i)
      (Finset.prod_ne_zero_iff.mpr (fun t _ ↦ ha t)),ih]

theorem hodge_value (B : S → Filtration F n) (A : Finset (Fin n)) :
    hodge B (coordinate F A) = total B A := rfl

theorem newton_value (S : Type u) [Fintype S] (ν : Slope F q)
    (a : ℕ → F) (ha : ∀ i : Fin n, a i.val ≠ 0)
    (h : ClosedFor (diag n a) (coordinate F A)) :
    newtonNumber S ν h = expected S ν a A := by
  rw [newtonNumber,determinant a,valuation_product ν a ha,expected]

omit [Group I] in
def balanced (B : S → Filtration F n) (ν : Slope F q)
    (Φ M : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F)
    (U : Submodule F (Fin n → F)) :=
  ∃ h : Invariant Φ M θ U, hodge B U = newtonNumber S ν h.frob

end Weil

end BUFM.Periods

end
end


-- Positive.DimensionAfterExtension
section





/-! # Dimension of a subspace after extension of the ground field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped TensorProduct
variable {K L V W F : Type u} [Field K] [Field L] [Field F]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]


variable (F) [Algebra K F]

theorem scalar_range (U : Submodule K V) :
    U.baseChange F = LinearMap.range (U.subtype.baseChange F) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨1 ⊗ₜ[K] (⟨x,hx⟩ : U),LinearMap.baseChange_tmul _ _ _⟩
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a b =>
      rw [LinearMap.baseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem a b.property
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem scalar_dim (U : Submodule K V) :
    finrank F (U.baseChange F) = finrank K U := by
  have hi : Function.Injective (U.subtype.baseChange F) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Flat.lTensor_preserves_injective_linearMap _ U.subtype_injective
  rw [scalar_range F,LinearMap.finrank_range_of_inj hi,Module.finrank_baseChange]

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.DeterminantAfterExtension
section



/-! # Determinants of scalar extensions and conjugate linear blocks -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped TensorProduct
variable {K L V W F : Type u} [Field K] [Field L] [Field F]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]
variable [Algebra K F] [FiniteDimensional K V] {I : Type u}
    [DecidableEq I] [Fintype I] {d : ℕ}


theorem change_det (t : V →ₗ[K] V) :
    LinearMap.det (t.baseChange F) = algebraMap K F (LinearMap.det t) := by
  let b := Module.finBasis K V
  rw [← LinearMap.det_toMatrix (Algebra.TensorProduct.basis F b),
    LinearMap.toMatrix_baseChange,← LinearMap.det_toMatrix b,
    RingHom.map_det]
  rfl

def conjugate_blocks (τ : I → F ≃+* F) (f : W →ₗ[F] W)
    (b : Basis (Fin d) F W) (k : ℕ) :=
  Matrix.blockDiagonal (fun i ↦ ((LinearMap.toMatrix b b f)^k).map (τ i))

theorem blocks_det (τ : I → F ≃+* F) (f : W →ₗ[F] W)
    (b : Basis (Fin d) F W) (k : ℕ) :
    (conjugate_blocks τ f b k).det = ∏ i, τ i ((LinearMap.det f)^k) := by
  rw [conjugate_blocks,Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change ((τ i).toRingHom.mapMatrix _).det = _
  rw [← RingHom.map_det,Matrix.det_pow,LinearMap.det_toMatrix]
  rfl

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ExtendedIntersection
section



/-! # Intersection dimensions over a splitting field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped TensorProduct
variable {K L V W F : Type u} [Field K] [Field L] [Field F]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]


variable (F) [Algebra K F]

theorem scalar_join (U D : Submodule K V) :
    (U ⊔ D).baseChange F = U.baseChange F ⊔ D.baseChange F := by
  conv_lhs => rw [← Submodule.span_eq U,← Submodule.span_eq D,← Submodule.span_union]
  rw [Submodule.baseChange_span,Set.image_union,Submodule.span_union]
  rfl

theorem intersection_dim [FiniteDimensional K V] (U D : Submodule K V) :
    finrank K (U ⊓ D : Submodule K V) =
      finrank F (U.baseChange F ⊓ D.baseChange F : Submodule F _) := by
  apply Nat.add_left_cancel (n := finrank K (U ⊔ D : Submodule K V))
  rw [Submodule.finrank_sup_add_finrank_inf_eq,← scalar_dim F (U ⊔ D),scalar_join,
    Submodule.finrank_sup_add_finrank_inf_eq,scalar_dim,scalar_dim]

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ConjugateDimension
section


/-! # Preservation of dimensions under coefficient conjugation -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] {V W : Type u} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]


attribute [local instance] RingHomInvPair.of_ringEquiv

def onEntries {ι : Type v} (σ : F ≃+* F) :
    (ι → F) ≃ₛₗ[(σ : F →+* F)] (ι → F) where
  toFun x i := σ (x i)
  invFun x i := σ.symm (x i)
  left_inv x := by ext i; exact σ.symm_apply_apply _
  right_inv x := by ext i; exact σ.apply_symm_apply _
  map_add' x y := by ext i; exact map_add σ _ _
  map_smul' c x := by ext i; exact map_mul σ _ _

theorem semi_rank (σ : F ≃+* F) [FiniteDimensional F V] (e : V ≃ₛₗ[(σ : F →+* F)] W) :
    finrank F W = finrank F V := by
  let b := (Module.finBasis F V).equivFun
  let d : W ≃ₗ[F] Fin (finrank F V) → F := (e.symm.trans b).trans (onEntries σ)
  rw [d.finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem semi_intersection (σ : F ≃+* F) [FiniteDimensional F V] (e : V ≃ₛₗ[(σ : F →+* F)] W)
    (U D : Submodule F V) :
    finrank F (U.map e.toLinearMap ⊓ D.map e.toLinearMap : Submodule F W) =
      finrank F (U ⊓ D : Submodule F V) := by
  rw [← Submodule.map_inf e.toLinearMap e.injective]
  exact semi_rank σ (Submodule.equivMapOfInjective e.toLinearMap e.injective _)

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ValuationOnFrobeniusBlocks
section


/-! # Valuations of the conjugate blocks of an iterated Frobenius -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Jacquet
variable {F I : Type u} [Field F] [Fintype I] {q : ℕ} (ν : Slope F q)


omit [Fintype I] in
theorem val_prod (a : I → F) (h : ∀ i, a i ≠ 0) (s : Finset I) :
    ν.val (∏ i ∈ s, a i) = ∑ i ∈ s, ν.val (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,ν.trivial]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ν.product _ _ (h i)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h j),ih]

theorem val_pow {x : F} (h : x ≠ 0) (k : ℕ) :
    ν.val (x^k) = k * ν.val x := by
  induction k with
  | zero => simp [ν.trivial]
  | succ k ih =>
    rw [pow_succ,ν.product _ _ (pow_ne_zero _ h) h,ih,Nat.cast_succ,add_mul,one_mul]

theorem val_conjugates (τ : I → F ≃+* F) (hτ : ∀ i x, ν.val (τ i x) = ν.val x)
    {x : F} (h : x ≠ 0) (k : ℕ) :
    ν.val (∏ i, τ i (x^k)) = Fintype.card I * (k * ν.val x) := by
  rw [val_prod ν (fun i ↦ τ i (x^k)) (fun i ↦ (map_ne_zero (τ i)).mpr (pow_ne_zero _ h))]
  simp only [hτ,val_pow ν h,sum_const,card_univ,nsmul_eq_mul]

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.DimensionsOfComponents
section


/-! # Dimensions in products of independently conjugated coefficient spaces -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {F I : Type u} [Field F] {n : ℕ}
attribute [local instance] RingHomInvPair.of_ringEquiv


variable {V : Type u} [AddCommGroup V] [Module F V]
def pieces (A : I → Submodule F V) :
    (Submodule.pi Set.univ A) ≃ₗ[F] (∀ i, A i) where
  toFun x i := ⟨x.val i,x.property i (Set.mem_univ i)⟩
  invFun y := ⟨fun i ↦ (y i).val,fun i _ ↦ (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem product_dim [Fintype I] [FiniteDimensional F V] (A B : I → Submodule F V) :
    finrank F (Submodule.pi Set.univ A ⊓ Submodule.pi Set.univ B : Submodule F _) =
      ∑ i, finrank F (A i ⊓ B i : Submodule F V) := by
  have he : Submodule.pi Set.univ A ⊓ Submodule.pi Set.univ B =
      Submodule.pi Set.univ (fun i ↦ A i ⊓ B i) := by
    ext v
    exact ⟨fun h i hi ↦ ⟨h.1 i hi,h.2 i hi⟩,fun h ↦
      ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩
  rw [he,(pieces _).finrank_eq,Module.finrank_pi_fintype]

def transported (τ : I → F ≃+* F) (A : I → Submodule F (Fin n → F)) :=
  Submodule.pi Set.univ (fun i ↦ (A i).map (onEntries (τ i)).toLinearMap)

theorem transported_dim [Fintype I] (τ : I → F ≃+* F)
    (A B : I → Submodule F (Fin n → F)) :
    finrank F (transported τ A ⊓ transported τ B : Submodule F _) =
      ∑ i, finrank F (A i ⊓ B i : Submodule F _) := by
  rw [transported,transported,product_dim]
  exact Finset.sum_congr rfl fun i _ ↦ semi_intersection _ _ _ _

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.LinearFrobeniusSplitting
section


/-! # Splitting the linear power of Frobenius over the coefficient embeddings -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped TensorProduct
variable {K L V W F : Type u} [Field K] [Field L] [Field F]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]
open Jacquet
open scoped Classical
variable [Algebra K F] [FiniteDimensional K V] {I S J : Type u} [Fintype I] [Fintype S]
    [Fintype J] {q k : ℕ} {ν : Slope F q}


/-- The blocks after splitting are conjugate over the coefficient
embeddings. The bases on the underlying and labelled spaces may be
different. The single integer k is used on all blocks. -/
structure Blocks (ν : Slope F q) (I : Type u) [Fintype I] (k : ℕ)
    (t : V →ₗ[K] V) (f : W →ₗ[F] W) where
  τ : I → F ≃+* F
  isometric : ∀ i x, ν.val (τ i x) = ν.val x
  d : ℕ
  b : Basis (Fin d) F W
  c : Basis (Fin d × I) F (F ⊗[K] V)
  split : LinearMap.toMatrix c c (t.baseChange F) = conjugate_blocks τ f b k

namespace Blocks
variable {t : V →ₗ[K] V} {f : W →ₗ[F] W} (D : Blocks ν I k t f)

include D in
theorem det : algebraMap K F (LinearMap.det t) = ∏ i, D.τ i ((LinearMap.det f)^k) := by
  rw [← change_det,← LinearMap.det_toMatrix D.c,D.split,blocks_det]

include D in
theorem nonzero [Nonempty I] (hk : k ≠ 0) (ht : Function.Injective t) : LinearMap.det f ≠ 0 := by
  have hn : LinearMap.det t ≠ 0 := by
    intro h
    exact (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.mpr ht)
  intro h
  apply (map_ne_zero (algebraMap K F)).mpr hn
  rw [D.det,h]
  simp [zero_pow hk]

end Blocks

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ConjugateFactors
section



/-! # Bases for a product of scalar conjugates -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {F I V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype I] {τ : I → F ≃+* F} {d : ℕ}
set_option maxHeartbeats 2700000


structure Factors (F I V W : Type u) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (τ : I → F ≃+* F) where
  e : V ≃ (I → W)
  add : ∀ x y i, e (x+y) i = e x i + e y i
  smul : ∀ (a : F) x i, e (a • x) i = (τ i).symm a • e x i

namespace Factors
variable (D : Factors F I V W τ) (b : Basis (Fin d) F W)

def coords : V ≃ₗ[F] Fin d × I → F where
  toFun x z := τ z.2 (b.equivFun (D.e x z.2) z.1)
  invFun y := D.e.symm fun i ↦ b.equivFun.symm (fun j ↦ (τ i).symm (y (j,i)))
  left_inv x := by
    simp only [RingEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,Equiv.symm_apply_apply]
  right_inv y := by
    funext z
    simp only [Equiv.apply_symm_apply,LinearEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  map_add' x y := by
    funext z
    simp only [D.add,map_add,Pi.add_apply]
  map_smul' a x := by
    funext z
    simp only [D.smul,map_smul,Pi.smul_apply,smul_eq_mul,map_mul,RingEquiv.apply_symm_apply,
      RingHom.id_apply]

def frame : Basis (Fin d × I) F V := Basis.ofEquivFun (D.coords b)

theorem entry (x : V) (a : Fin d) (i : I) :
    (D.frame b).equivFun x (a,i) = τ i (b.equivFun (D.e x i) a) := by
  rw [frame,Basis.equivFun_ofEquivFun]
  rfl

end Factors

end BUFM.Periods.Weil.Splitting

end
end
