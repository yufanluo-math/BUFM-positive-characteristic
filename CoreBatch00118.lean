import CoreBatch00113
import CoreBatch00110
import CoreBatch00112
import CoreBatch00109
import BUFM.JacquetExhaustion
import BUFM.UnipotentTrace
import BUFM.MatrixDensity


-- Positive.LocalGrid
section




/-! # The matrix levels at all places above the coefficient prime -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

open Matrix

/-- Local diagonal and upper-unipotent data. The depth and the diagonal
subgroups are allowed to vary. -/
structure Grid where
  V : Type u
  ι : Type u
  [order : LinearOrder ι]
  [fin : Fintype ι]
  F : V → Type u
  [fields : ∀ v, Field (F v)]
  O : ∀ v, Subring (F v)
  N : ∀ v, Subgroup (Matrix ι ι (F v))ˣ
  π : ∀ v, F v
  s : ∀ v, (Matrix ι ι (F v))ˣ
  regular : ∀ v, Strict (O v) (π v) (s v)
  positive : ∀ v j, 0 < (regular v).r j

attribute [instance] Grid.fields Grid.order Grid.fin

abbrev Grid.GroupAt (C : Grid.{u}) := ∀ v, (Matrix C.ι C.ι (C.F v))ˣ

structure Grid.Shape (C : Grid.{u}) where
  K : ∀ v, Subgroup (Matrix C.ι C.ι (C.F v))ˣ
  b : C.V → ℕ
  D : ∀ v, C.ι → Set (C.F v)
  atPlace : ∀ v, OrdinaryShape (C.O v) (C.N v) (K v) (C.π v) (b v) (D v)


namespace Grid
variable {C : Grid.{u}} [MulAction C.GroupAt A] {Δ : Type u}
    [CommGroup Δ] [MulAction Δ X] {U₀ : J → Translates A}

structure AtLevel (W : C.Shape) (R : Representatives A I) (P : Level A X) : Prop where
  here : RightLevel P (allFactors W.K)
  good : ∀ i j, AtGood P (R.good i j)

def Columns (C : Grid.{u}) [MulAction C.GroupAt A] (U₀ : J → Translates A) : Prop :=
  ∃ u : J → C.GroupAt, (∀ i v, Nonempty (Column (C.π v) (u i v))) ∧
    ∀ i, Lists (allFactors C.N) (u i) (U₀ i)

variable {W W' : C.Shape}

theorem Shape.step (W : C.Shape) :
    PositiveAt (allFactors C.N) (allFactors W.K) C.s :=
  PositiveAt.family fun i ↦ (C.regular i).positiveAt (W.atPlace i)

theorem AtLevel.effective (h : AtLevel W R P) (d : Lists (allFactors C.N) C.s R.positive) :
    Effective R P := d.all W.step h.here h.good

theorem AtLevel.operators (h : AtLevel W R P) (d : Lists (allFactors C.N) C.s R.positive)
    (k : C.Columns U₀) : PositiveFamily P R.positive U₀ := by
  obtain ⟨u,t,hu⟩ := k
  exact (fundamental_at_p W.atPlace C.regular C.positive
    (fun i v ↦ Classical.choice (t i v))).positiveFamily h.here d hu

end Grid

end Adeles


end BUFM.Control

end
end


-- Positive.CrossRectangle
section



/-! # The rectangular coordinates of a fundamental translation -/
noncomputable section
namespace BUFM.Control
open Matrix
universe u v w
set_option maxHeartbeats 1200000

namespace Rectangle
variable {F ι k : Type u} [Field F] [Fintype ι] [LinearOrder ι] {O : Subring F}
    {M A B : Matrix ι ι F} {N H : Subgroup (Matrix ι ι F)ˣ}
    {s t : (Matrix ι ι F)ˣ} {π : F} {n j : ℕ} {e : ι ≃o Fin n}

abbrev Left (e : ι ≃o Fin n) (j : ℕ) := {i // (e i).val < j}
def initial (e : ι ≃o Fin n) (j : ℕ) : Set ι := {i | (e i).val < j}

def fineLeft (e : ι ≃o Fin n) (h : j ≤ n) : Left e j ≃ Fin j where
  toFun a := ⟨(e a.val).val,a.prop⟩
  invFun a := ⟨e.symm (Fin.castLE h a), by rw [e.apply_symm_apply];exact a.isLt⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv a := by apply Fin.ext; simp


omit [Fintype ι] in
theorem initial_lt (e : ι ≃o Fin n) (j : ℕ) :
    ∀ i ∈ initial e j, ∀ z, z ∉ initial e j → i < z := by
  intro i hi z hz
  exact (e.lt_iff_lt).mp (show (e i).val < (e z).val from
    lt_of_lt_of_le hi (le_of_not_gt hz))

theorem order_card [Fintype k] (e : ι ≃o Fin n) (h : j ≤ n)
    [DecidablePred (· ∈ initial e j)] :
    Fintype.card (Entries (initial e j) k) = (Fintype.card k)^(j*(n-j)) := by
  have hx : Fintype.card (initial e j) = j :=
    (Fintype.card_congr (α := ↥(initial e j)) (fineLeft e h)).trans (Fintype.card_fin _)
  have hu : Fintype.card ι = n := (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin _)
  rw [cardinal,hx,hu]

theorem index_of_initial {K : Subgroup (Matrix ι ι F)ˣ}
    [Fintype k] (d : Digits O π k) (Y : TriangularLevel O N K)
    (h : j ≤ n) (P : DiagonalForm s) (hd : ∀ i, P.d i = if (e i).val < j then π else 1)
    {I : Type u} [Fintype I] (R : OrdinaryReps N s I) :
    Fintype.card I = (Fintype.card k)^(j*(n-j)) := by
  letI : DecidablePred (· ∈ initial e j) := fun i ↦ inferInstanceAs (Decidable ((e i).val < j))
  let B := reps Y (initial_lt e j) P hd d
  obtain ⟨σ,_,_⟩ := R.reindex B
  exact (Fintype.card_congr σ).trans (order_card e h)

end Rectangle
end BUFM.Control

end
end


-- Positive.ProductRectangle
section



/-! # Strict contraction from the ordered elementary divisors -/
noncomputable section
namespace BUFM.Control
open Matrix
universe u v w
set_option maxHeartbeats 1200000

namespace Rectangle
variable {F ι k : Type u} [Field F] [Fintype ι] [LinearOrder ι] {O : Subring F}
    {M A B : Matrix ι ι F} {N H : Subgroup (Matrix ι ι F)ˣ}
    {s t : (Matrix ι ι F)ˣ} {π : F} {n j : ℕ} {e : ι ≃o Fin n}

open Jacquet
variable {K : Subgroup (Matrix ι ι F)ˣ} {g : ℕ → (Matrix ι ι F)ˣ}

def Shape (e : ι ≃o Fin n) (π : F) (g : ℕ → (Matrix ι ι F)ˣ) :=
  ∀ l : ℕ, 0 < l → l ≤ n →
    ∃ P : DiagonalForm (g l), ∀ i, P.d i = if (e i).val < l then π else 1

theorem Shape.diagonal (h : Shape e π g) (l : ℕ) (hl : l ≤ n) :
    (regularElement g l).val = Matrix.diagonal (fun i ↦ π^(l-(e i).val)) := by
  induction l with
  | zero =>
    simp [regularElement]
  | succ l ih =>
    obtain ⟨P,hP⟩ := h _ (Nat.succ_pos l) hl
    have hv : regularElement g (l+1) = regularElement g l * g (l+1) := by
      simp [regularElement,List.range_succ]
    rw [hv,Units.val_mul,ih (by omega),P.read,diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rw [hP]
    split
    · rw [show l+1-(e i).val = (l-(e i).val)+1 by omega,pow_succ]
    rw [mul_one,show l+1-(e i).val = l-(e i).val by omega]

theorem Shape.exhausts (h : Shape e π g)
    (Y : TriangularLevel O N K) (hu : ∀ x ∈ H, (∀ i z, z < i → x.val i z = 0) ∧
      ∀ i, x.val i i = 1)
    (hp : π ∈ O) (hn : π ≠ 0) (hc : ∀ x : F, ∃ m : ℕ, π^m*x ∈ O) :
    Exhausts N H (regularElement g n) := by
  let r := fun i ↦ n-(e i).val
  let P : DiagonalForm (regularElement g n) :=
    ⟨fun i ↦ π^(r i),fun i ↦ pow_ne_zero _ hn,h.diagonal n le_rfl⟩
  apply Y.exhausts (r := r) hu P hp hn (fun i ↦ rfl) _ hc
  intro i z hz
  have h₀ : (e i).val < (e z).val := e.strictMono hz
  unfold r
  omega

end Rectangle
end BUFM.Control

end
end


-- Positive.ResidueRectangle
section


/-! # Index and contraction for every local choice of representatives -/
noncomputable section
namespace BUFM.Control
open Matrix
universe u v w
set_option maxHeartbeats 1200000

namespace Rectangle
variable {F ι k : Type u} [Field F] [Fintype ι] [LinearOrder ι] {O : Subring F}
    {M A B : Matrix ι ι F} {N H : Subgroup (Matrix ι ι F)ˣ}
    {s t : (Matrix ι ι F)ˣ} {π : F} {n j : ℕ} {e : ι ≃o Fin n}

open Jacquet
variable {K : Subgroup (Matrix ι ι F)ˣ} {g : ℕ → (Matrix ι ι F)ˣ}

theorem Shape.contracts_index (h : Shape e π g) [Fintype k] (d : Digits O π k)
    (Y : TriangularLevel O N K) (hp : π ∈ O) (hn : π ≠ 0) (hj : 0 < j) (hl : j ≤ n)
    {I : Type u} [Fintype I] (R : OrdinaryReps N (g j) I) :
    Contracts N (g j) ∧ Fintype.card I = Fintype.card k ^ (j*(n-j)) := by
  obtain ⟨P,hP⟩ := h j hj hl
  refine ⟨Y.contracts P ?_,index_of_initial d Y hl P hP R⟩
  intro i z hz
  rw [hP,hP]
  have he : (e i).val < (e z).val := e.strictMono hz
  split <;> split
  · rw [div_self hn]
    exact O.one_mem
  · rw [div_one]
    exact hp
  · omega
  rw [div_one]
  exact O.one_mem

theorem upper_model (h : ∀ a, a ∈ N ↔ (∀ i j, a.val i j ∈ O) ∧
      (∀ i j, j < i → a.val i j = 0) ∧ ∀ i, a.val i i = 1) :
    TriangularLevel O N N := by
  refine ⟨h,le_rfl,fun a ha ↦ ((h a).mp ha).1,fun a ha i ↦ ?_⟩
  rw [((h a).mp ha).2.2,inv_one]
  exact ⟨one_ne_zero,O.one_mem⟩

end Rectangle
end BUFM.Control

end
end


-- Positive.TorusOnQuotient
section


/-! # The action on upper unipotent coinvariants -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module Control
universe u v w
set_option maxHeartbeats 1200000

namespace Torus
variable {G E W K : Type u} [Group G] [Field E] [AddCommGroup W] [Module E W]
    [Group K] {H : Subgroup G} {r : G →* Module.End E W}
    {s t : G} {v : W} {a b : E} {g : K →* G}

abbrev image (r : G →* Module.End E W) (H : Subgroup G) := (coinvKer r H).mkQ

theorem fixed (r : G →* Module.End E W) (hs : s ∈ H) (v : W) :
    image r H (r s v) = image r H v :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨⟨s,hs⟩,v,rfl⟩)

theorem stable (hs : s ∈ H.normalizer) (hv : v ∈ coinvKer r H) : r s v ∈ coinvKer r H := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,u,rfl⟩ := hx
    rw [map_sub]
    apply Submodule.subset_span
    refine ⟨⟨_,(Subgroup.mem_normalizer_iff.mp hs g.val).mp g.prop⟩,r s u,?_⟩
    change r s (r g.val u) - _ = r (s*g.val*s⁻¹) (r s u) - _
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right]
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx

theorem congruence (hs : s ∈ H.normalizer) {x y : W}
    (h : image r H x = image r H y) :
    image r H (r s x) = image r H (r s y) := by
  apply (Submodule.Quotient.eq _).mpr
  rw [← map_sub]
  exact stable hs ((Submodule.Quotient.eq _).mp h)

def Eigen (r : G →* Module.End E W) (H : Subgroup G) (v : W) (t : G) (a : E) :=
  image r H (r t v) = a • image r H v

theorem Eigen.one (r : G →* Module.End E W) (H : Subgroup G) (v : W) : Eigen r H v 1 1 := by
  rw [Eigen,map_one,one_smul];rfl

theorem Eigen.mul (h : Eigen r H v s a) (l : Eigen r H v t b) (hs : s ∈ H.normalizer) :
    Eigen r H v (s*t) (a*b) := by
  have e : image r H (r t v) = image r H (b • v) := by rw [map_smul];exact l
  rw [Eigen,map_mul,Module.End.mul_apply,congruence hs e,map_smul,map_smul,
    show image r H (r s v) = _ from h,smul_smul,mul_comm b a]

end Torus
end BUFM.Jacquet

end
end


-- Positive.LocalCopies
section



/-! # Jacquet nonvanishing can be tested before adding multiplicities -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W I : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {r : G →* Module.End F V} {s : G →* Module.End F W}
    {f : I → V →ₗ[F] W} {v : V} {w : W}

/-- A generating family of equivariant maps out of one component. -/
structure Copies (r : G →* Module.End F V) (s : G →* Module.End F W) where
  indices : Type u
  map : indices → V →ₗ[F] W
  intertwine : ∀ i g v, map i (r g v) = s g (map i v)
  gen : Generated map

namespace Copies
variable (A : Copies r s) (N : Subgroup G)
include A

theorem smooth (h : Smooth (r.comp N.subtype)) : Smooth (s.comp N.subtype) :=
  smooth_generated h A.gen (fun i g ↦ A.intertwine i g.val)

theorem trivial (h : Subsingleton (V ⧸ coinvKer r N)) (w : W) :
    Torus.image s N w = 0 := by
  have he : w ∈ Submodule.span F {y | ∃ i v, A.map i v = y} := by rw [A.gen];trivial
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  induction he using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,v,rfl⟩ := hy
    have hv : v ∈ coinvKer r N := (Submodule.Quotient.mk_eq_zero _).mp (h.elim _ _)
    exact maps_differences (A.map i) (fun g ↦ A.intertwine i g.val) hv
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ _ hx

theorem survives {w : W} (h : Torus.image s N w ≠ 0) : Nontrivial (V ⧸ coinvKer r N) := by
  by_contra he
  exact h (A.trivial N (not_nontrivial_iff_subsingleton.mp he) w)
end Copies

end BUFM.Jacquet

end
end


-- Positive.InvariantSupplement
section


/-! # Invariant complements for sums of simple representations -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}


def Preserved (s : G →* Module.End F W) (U : Submodule F W) : Prop :=
  ∀ g, ∀ w ∈ U, s g w ∈ U

namespace Preserved
variable {U D : Submodule F W}

theorem sup (hU : Preserved s U) (hD : Preserved s D) : Preserved s (U ⊔ D) := by
  intro g w hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add]
  exact Submodule.add_mem_sup (hU g _ hx) (hD g _ hy)

theorem largestDisjoint (s : G →* Module.End F W) (U : Submodule F W) :
    ∃ D : Submodule F W, Maximal (fun M ↦ Preserved s M ∧ Disjoint U M) D := by
  let S := {M | Preserved s M ∧ Disjoint U M}
  have h0 : (⊥ : Submodule F W) ∈ S :=
    ⟨fun g w hw ↦ by simp only [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero],
      disjoint_bot_right⟩
  suffices ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ a ∈ C, ∃ b ∈ S, ∀ z ∈ C, z ≤ b by
    obtain ⟨D,_,hD⟩ := zorn_le_nonempty₀ S this ⊥ h0
    exact ⟨D,hD⟩
  intro C hC hc a ha
  have he (x : W) := Submodule.mem_sSup_of_directed (z:=x) ⟨a,ha⟩ hc.directedOn
  refine ⟨sSup C, ⟨?_, Submodule.disjoint_def.mpr ?_⟩, fun _ hm ↦ le_sSup hm⟩
  · intro g w hw
    obtain ⟨M,hM,hm⟩ := (he w).mp hw
    exact le_sSup hM ((hC hM).1 g _ hm)
  · intro w hu hw
    obtain ⟨M,hM,hm⟩ := (he w).mp hw
    exact Submodule.disjoint_def.mp (hC hM).2 w hu hm

theorem range_of_map {f : V →ₗ[F] W} (hf : ∀ g v, f (r g v) = s g (f v)) :
    Preserved s (range f) := by
  rintro g _ ⟨v,rfl⟩
  exact ⟨r g v,hf g v⟩

theorem image_alternative (hU : Preserved s U)
    (hr : ∀ X, Preserved r X → X = ⊥ ∨ X = ⊤)
    {f : V →ₗ[F] W} (hf : ∀ g v, f (r g v) = s g (f v)) :
    Disjoint U (range f) ∨ range f ≤ U := by
  have hc : Preserved r (U.comap f) := by
    intro g v hv
    change f _ ∈ U
    rw [hf]
    exact hU g _ hv
  rcases hr _ hc with h|h
  · left
    apply Submodule.disjoint_def.mpr
    rintro _ hu ⟨x,rfl⟩
    have hx : x ∈ U.comap f := hu
    rw [h,Submodule.mem_bot] at hx
    rw [hx,map_zero]
  · right
    rintro _ ⟨x,rfl⟩
    exact (show x ∈ U.comap f by rw [h];trivial)

theorem supplement (hU : Preserved s U) (A : Copies r s)
    (hr : ∀ X, Preserved r X → X = ⊥ ∨ X = ⊤) :
    ∃ D, IsCompl U D ∧ Preserved s D := by
  obtain ⟨D,⟨hd,hud⟩,hM⟩ := largestDisjoint s U
  refine ⟨D, IsCompl.of_eq hud.eq_bot ?_, hd⟩
  refine top_unique ?_
  rw [← A.gen]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,v,rfl⟩
  have hf := A.intertwine i
  rcases (hU.sup hd).image_alternative hr hf with hs|hs
  · have h' := hM ⟨hd.sup (range_of_map hf),
      hud.disjoint_sup_right_of_disjoint_sup_left hs⟩ le_sup_left
    have hi : range (A.map i) ≤ U ⊔ D := le_sup_right.trans (h'.trans le_sup_right)
    exact hi (mem_range_self _ v)
  · exact hs (mem_range_self _ v)

end Preserved

end BUFM.Jacquet

end
end


-- Positive.CopiesInSubmodule
section


/-! # Restrictions of isotypic representations to invariant subspaces -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}


variable {e : Z →ₗ[F] W}

theorem Preserved.retract (hs : ∀ g z, e (t g z) = s g (e z))
    (hi : Function.Injective e)
    {D : Submodule F W} (hc : IsCompl (range e) D) (hd : Preserved s D) :
    ∃ q : W →ₗ[F] Z, (∀ z, q (e z) = z) ∧ (∀ g w, q (s g w) = t g (q w)) := by
  obtain ⟨l, hl⟩ := exists_leftInverse_of_injective e (ker_eq_bot.mpr hi)
  let P := (range e).linearProjOfIsCompl D hc
  let q := l ∘ₗ (range e).subtype ∘ₗ P
  have hq (z : Z) : q (e z) = z := by
    have hh : P (e z) = ⟨e z, mem_range_self _ _⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hc ⟨e z,mem_range_self _ _⟩
    change l (P (e z)) = z
    rw [hh]
    exact LinearMap.congr_fun hl z
  have h0 (y : W) (hy : y ∈ D) : q y = 0 := by
    have hh : P y = 0 := Submodule.linearProjOfIsCompl_apply_right hc ⟨y,hy⟩
    change l (P y) = 0
    rw [hh]
    exact map_zero _
  refine ⟨q,hq,?_⟩
  intro g w
  have h : w ∈ range e ⊔ D := by rw [hc.sup_eq_top];trivial
  obtain ⟨_,⟨z,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add, map_add, map_add, ← hs, hq, hq, h0 _ hy, h0 _ (hd g y hy),
    add_zero, add_zero]

theorem Generated.push {I : Type u} {f : I → V →ₗ[F] W} (h : Generated f)
    {q : W →ₗ[F] Z} (hq : Function.Surjective q) :
    Generated (fun i ↦ q ∘ₗ f i) := by
  unfold Generated
  apply Submodule.eq_top_iff'.mpr
  intro z
  obtain ⟨x,rfl⟩ := hq z
  have hx : x ∈ Submodule.span F {w | ∃ i v, f i v = w} := by rw [h];trivial
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,v,rfl⟩ := hw
    exact Submodule.subset_span ⟨i,v,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

namespace Copies
variable (A : Copies r s)
include A

theorem subrepresentation (hr : ∀ X, Preserved r X → X = ⊥ ∨ X = ⊤)
    (hi : Function.Injective e) (he : ∀ g z, e (t g z) = s g (e z)) :
    Nonempty (Copies r t) := by
  obtain ⟨D,hc,hd⟩ := (Preserved.range_of_map he).supplement A hr
  obtain ⟨q,hq,heq⟩ := Preserved.retract he hi hc hd
  refine ⟨⟨A.indices, fun i ↦ q ∘ₗ A.map i, ?_, A.gen.push (fun z ↦ ⟨e z,hq z⟩)⟩⟩
  intro i g v
  rw [comp_apply, A.intertwine, heq]
  rfl

end Copies

end BUFM.Jacquet

end
end


-- Positive.ColumnActions
section



/-! # Endomorphisms as a sum of copies of the original module -/
noncomputable section
namespace BUFM.Reduction.Density
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Jacquet LinearMap
variable {G K V : Type u} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {ρ : G →* Module.End K V}


def onTargets (ρ : G →* Module.End K V) : G →* Module.End K (Module.End K V) :=
  (Algebra.lmul K (Module.End K V)).toMonoidHom.comp ρ

theorem onTargets_apply (g : G) (A : Module.End K V) : onTargets ρ g A = ρ g * A := rfl

def column (f : V →ₗ[K] K) : V →ₗ[K] Module.End K V := LinearMap.smulRightₗ f

theorem move (f : V →ₗ[K] K) (x : V) (A : Module.End K V) :
    A * column f x = column f (A x) := by
  ext v
  change A (f v • x) = f v • A x
  exact map_smul _ _ _

variable [FiniteDimensional K V]

theorem generate : Generated (column (V := V) (K := K)) := by
  classical
  let b := Module.finBasis K V
  apply Submodule.eq_top_iff'.mpr
  intro A
  have decomp : (∑ i, column (b.coord i) (A (b i))) = A := by
    ext v
    rw [LinearMap.sum_apply]
    change (∑ i, b.repr v i • A (b i)) = A v
    simpa only [map_sum, map_smul] using congrArg A (b.sum_repr v)
  rw [← decomp]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨b.coord i, A (b i), rfl⟩

def copies (ρ : G →* Module.End K V) : Copies ρ (onTargets ρ) where
  indices := V →ₗ[K] K
  map := column
  intertwine f g v := (move f v (ρ g)).symm
  gen := generate

end BUFM.Reduction.Density

end
end


-- Positive.RightMultipliers
section


/-! # The commutant of the image acting on endomorphisms -/
noncomputable section
namespace BUFM.Reduction.Density
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Jacquet LinearMap
variable {G K V : Type u} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {ρ : G →* Module.End K V}


variable [FiniteDimensional K V] [IsAlgClosed K]
    (hr : ∀ X, Preserved ρ X → X = ⊥ ∨ X = ⊤)
include hr

theorem scalar (T : Module.End K V) (h : ∀ g x, T (ρ g x) = ρ g (T x)) :
    ∃ a : K, ∀ x, T x = a • x := by
  rcases subsingleton_or_nontrivial V with ht|ht
  · exact ⟨0,fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨a,ha⟩ := T.exists_eigenvalue
  have hv : Preserved ρ (T.eigenspace a) := by
    intro g x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [h,hx,map_smul]
  have ht := (hr _ hv).resolve_left ha
  exact ⟨a, fun x ↦ Module.End.mem_eigenspace_iff.mp (by rw [ht];trivial)⟩

variable {P : Module.End K (Module.End K V)}
    (hP : ∀ g B, P (ρ g * B) = ρ g * P B)
include hP

theorem on_column (f : V →ₗ[K] K) (x : V) (A : Module.End K V) :
    P (A * column f x) = A * P (column f x) := by
  ext v
  let T : Module.End K V := applyₗ v ∘ₗ P ∘ₗ column f
  have h : ∀ g z, T (ρ g z) = ρ g (T z) := by
    intro g z
    change P (column f (ρ g z)) v = ρ g (P (column f z) v)
    rw [← move, hP]
    rfl
  obtain ⟨c,hc⟩ := scalar hr T h
  rw [move]
  change T (A x) = A (T x)
  rw [hc,hc,map_smul]

theorem right (A : Module.End K V) : P A = A * P 1 := by
  have h : (1 : Module.End K V) ∈ Submodule.span K {B | ∃ f v, column f v = B} := by
    exact Submodule.eq_top_iff'.mp (generate (V := V) (K := K)) 1
  suffices ∀ B ∈ Submodule.span K {B | ∃ f v, column f v = B},
      P (A * B) = A * P B by simpa using this 1 h
  intro B hB
  induction hB using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨f,x,rfl⟩ := hb
    exact on_column hr hP f x A
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add,map_add,h₁,h₂,map_add,mul_add]
  | smul c _ _ hh => rw [mul_smul_comm,map_smul,hh,map_smul,mul_smul_comm]

end BUFM.Reduction.Density

end
end


-- Positive.ImageSpanning
section


/-! # Burnside density over any algebraically closed field -/
noncomputable section
namespace BUFM.Reduction.Density
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Jacquet LinearMap
variable {G K V : Type u} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {ρ : G →* Module.End K V}


theorem on_span (ρ : G →* Module.End K V) :
    Preserved (onTargets ρ) (Submodule.span K (Set.range ρ)) := by
  intro g A hA
  induction hA using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    exact Submodule.subset_span ⟨g*a,map_mul ρ g a⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

theorem image_spanning : EndDensity.{u,u,u} := by
  intro G _ K _ _ V _ _ _ ρ hr
  let U := Submodule.span K (Set.range ρ)
  obtain ⟨D,hc,hd⟩ := (on_span ρ).supplement (copies ρ) hr
  let P : Module.End K (Module.End K V) := U.subtype ∘ₗ U.linearProjOfIsCompl D hc
  have hU (A) (hA : A ∈ U) : P A = A := by
    exact congrArg U.subtype (Submodule.linearProjOfIsCompl_apply_left hc ⟨A,hA⟩)
  have hD (A) (hA : A ∈ D) : P A = 0 := by
    exact congrArg U.subtype (Submodule.linearProjOfIsCompl_apply_right hc ⟨A,hA⟩)
  have hp (g : G) (A : Module.End K V) : P (ρ g * A) = ρ g * P A := by
    have ht : A ∈ U ⊔ D := by rw [show U ⊔ D = ⊤ from hc.sup_eq_top]; trivial
    obtain ⟨B,hB,C,hC,rfl⟩ := Submodule.mem_sup.mp ht
    rw [mul_add,map_add,hU (ρ g * B) (on_span ρ g B hB),hD (ρ g * C) (hd g C hC),
      map_add,hU _ hB,hD _ hC,add_zero,add_zero]
  apply Submodule.eq_top_iff'.mpr
  intro A
  have he : P A = A := by
    rw [right (ρ := ρ) hr hp,hU _ (Submodule.subset_span ⟨1,map_one ρ⟩),mul_one]
  exact he ▸ (show P A ∈ U from (U.linearProjOfIsCompl D hc A).property)

end BUFM.Reduction.Density

end
end


-- Positive.DescendSpanning
section



/-! # Descent of matrix spanning to the field of definition -/
noncomputable section
namespace BUFM.Reduction.Density
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Jacquet LinearMap
variable {G K V : Type u} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {ρ : G →* Module.End K V}


variable {n : ℕ} {L : Type u} [Field L] [Algebra K L]

theorem lower (r : G →* GLn n K) (q : L →ₗ[K] K)
    {X : Matrix (Fin n) (Fin n) L}
    (hX : X ∈ matrixSpan (matrices (change (algebraMap K L) r))) :
    ∀ c : L, (c • X).map q ∈ matrixSpan (matrices r) := by
  unfold matrixSpan at hX
  induction hX using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,rfl⟩ := h
    intro c
    have he : (c • matrices (change (algebraMap K L) r) g).map q = q c • matrices r g := by
      ext i j
      change q (c * algebraMap K L ((r g).val i j)) = q c * (r g).val i j
      rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩)
  | zero =>
    intro c
    rw [smul_zero,Matrix.map_zero _ (map_zero q)]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro c
    rw [smul_add, Matrix.map_add _ (map_add q)]
    exact Submodule.add_mem _ (hx c) (hy c)
  | smul t x _ hx =>
    intro c
    rw [smul_smul]
    exact hx _

theorem descend (r : G →* GLn n K)
    (h : matrixSpan (matrices (change (algebraMap K L) r)) = ⊤) :
    matrixSpan (matrices r) = ⊤ := by
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (ker_eq_bot.mpr (algebraMap K L).injective)
  apply Submodule.eq_top_iff'.mpr
  intro X
  have hm := lower r q (X := X.map (algebraMap K L)) (by rw [h];trivial) 1
  rw [one_smul,show (X.map (algebraMap K L)).map q = X from
    Matrix.ext fun i j ↦ LinearMap.congr_fun hq (X i j)] at hm
  exact hm

end BUFM.Reduction.Density

end
end


-- Positive.AbsoluteMatrixSpan
section


/-! # Burnside's theorem for absolutely irreducible matrix representations -/
noncomputable section
namespace BUFM.Reduction.Density
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Jacquet LinearMap
variable {G K V : Type u} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {ρ : G →* Module.End K V}


theorem simple_span [IsAlgClosed K] {n : ℕ} (r : G →* GLn n K) (h : SimpleOver r) :
    matrixSpan (matrices r) = ⊤ := by
  let e := Matrix.toLinAlgEquiv' (R := K) (n := Fin n)
  let a := e.toMonoidHom.comp (matrices r)
  have he := image_spanning a h
  apply Submodule.eq_top_iff'.mpr
  intro X
  have hX : e X ∈ Submodule.span K (Set.range a) := by rw [he]; trivial
  suffices ∀ B ∈ Submodule.span K (Set.range a), e.symm B ∈ matrixSpan (matrices r) by
    simpa only [AlgEquiv.symm_apply_apply] using this (e X) hX
  intro B hb
  induction hb using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,rfl⟩ := h
    change e.symm (e (matrices r g)) ∈ _
    rw [AlgEquiv.symm_apply_apply]
    exact Submodule.subset_span ⟨g,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem absolute : Burnside.{u,u} := by
  intro H _ k _ n f hs
  exact descend f (simple_span _ hs)

end BUFM.Reduction.Density

end
end


-- Positive.TorusCharacter
section


/-! # A nonzero eigenline on generators defines a character -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module Control
universe u v w
set_option maxHeartbeats 1200000

namespace Torus
variable {G E W K : Type u} [Group G] [Field E] [AddCommGroup W] [Module E W]
    [Group K] {H : Subgroup G} {r : G →* Module.End E W}
    {s t : G} {v : W} {a b : E} {g : K →* G}

theorem Eigen.unique (h : Eigen r H v s a) (l : Eigen r H v s b)
    (hv : image r H v ≠ 0) : a = b := smul_left_injective E hv (h.symm.trans l)

theorem Eigen.reverse (h : Eigen r H v s a) (hs : s ∈ H.normalizer) :
    image r H v = a • image r H (r s⁻¹ v) := by
  have e : image r H (r s v) = image r H (a • v) := by rw [map_smul];exact h
  have hu := congruence (H.normalizer.inv_mem hs) e
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,
    map_smul,map_smul] at hu
  exact hu

theorem Eigen.ne (h : Eigen r H v s a) (hs : s ∈ H.normalizer) (hv : image r H v ≠ 0) :
    a ≠ 0 := fun hz ↦ hv (by rw [h.reverse hs,hz,zero_smul])

theorem Eigen.inverse (h : Eigen r H v s a) (hs : s ∈ H.normalizer) (ha : a ≠ 0) :
    Eigen r H v s⁻¹ a⁻¹ := by
  rw [Eigen,h.reverse hs,inv_smul_smul₀ ha]

def lines (r : G →* Module.End E W) (H : Subgroup G) (v : W) : Subgroup G where
  carrier := {s | s ∈ H.normalizer ∧ ∃ a, Eigen r H v s a ∧ a ≠ 0}
  one_mem' := ⟨H.normalizer.one_mem,1,Eigen.one _ _ _,one_ne_zero⟩
  mul_mem' := by
    rintro s t ⟨hs,a,h,ha⟩ ⟨ht,b,l,hb⟩
    exact ⟨H.normalizer.mul_mem hs ht,_,h.mul l hs,mul_ne_zero ha hb⟩
  inv_mem' := by
    rintro s ⟨hs,a,h,ha⟩
    exact ⟨H.normalizer.inv_mem hs,_,h.inverse hs ha,inv_ne_zero ha⟩

theorem of_lines (hv : image r H v ≠ 0) (h : ∀ x, g x ∈ lines r H v) :
    ∃ χ : K →* E, ∀ x, Eigen r H v (g x) (χ x) := by
  choose f he _ using fun x ↦ (h x).2
  refine ⟨⟨⟨f,?_⟩,?_⟩,he⟩
  · exact (he 1).unique (by rw [map_one];exact Eigen.one _ _ _) hv
  intro x y
  exact (he _).unique (by rw [map_mul];exact (he x).mul (he y) (h x).1) hv

end Torus
end BUFM.Jacquet

end
end


-- Positive.LocalDiagonal
section


/-! # The coordinate subtori and the fundamental diagonal translations -/
noncomputable section
namespace BUFM.Control
open Matrix
universe u v w
set_option maxHeartbeats 1200000

namespace Rectangle
variable {F ι k : Type u} [Field F] [Fintype ι] [LinearOrder ι] {O : Subring F}
    {M A B : Matrix ι ι F} {N H : Subgroup (Matrix ι ι F)ˣ}
    {s t : (Matrix ι ι F)ˣ} {π : F} {n j : ℕ} {e : ι ≃o Fin n}

open Jacquet Jacquet.Torus
variable {K : Subgroup (Matrix ι ι F)ˣ} {g : ℕ → (Matrix ι ι F)ˣ}

def entryAt (e : ι ≃o Fin n) (i : Fin n) (x : Fˣ) (z : ι) : F :=
  if e z = i then x.val else 1

def axis (e : ι ≃o Fin n) (i : Fin n) : Fˣ →* (Matrix ι ι F)ˣ where
  toFun x :=
    ⟨diagonal (entryAt e i x),diagonal (entryAt e i x⁻¹),by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := ι) (α := F) using 1
      apply congrArg Matrix.diagonal
      funext z
      unfold entryAt
      split <;> simp,by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := ι) (α := F) using 1
      apply congrArg Matrix.diagonal
      funext z
      unfold entryAt
      split <;> simp⟩
  map_one' := by
    apply Units.ext
    change Matrix.diagonal (entryAt e i (1 : Fˣ)) = 1
    convert diagonal_one (n := ι) (α := F) using 1
    apply congrArg Matrix.diagonal
    funext z
    simp [entryAt]
  map_mul' := by
    intro x y
    apply Units.ext
    change Matrix.diagonal (entryAt e i (x*y)) =
      Matrix.diagonal (entryAt e i x) * Matrix.diagonal (entryAt e i y)
    rw [diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext z
    simp only [entryAt,Units.val_mul]
    split <;> simp

def axisForm (e : ι ≃o Fin n) (i : Fin n) (x : Fˣ) : DiagonalForm (axis e i x) :=
  ⟨entryAt e i x,fun z ↦ by unfold entryAt;split;exact x.ne_zero;exact one_ne_zero,rfl⟩

def FullUpper (H : Subgroup (Matrix ι ι F)ˣ) : Prop :=
  ∀ x, x ∈ H ↔ (∀ i j, j < i → x.val i j = 0) ∧ ∀ i, x.val i i = 1

theorem FullUpper.norm (hu : FullUpper H) (P : DiagonalForm s) :
    s ∈ H.normalizer := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  rw [hu,hu]
  simp only [P.forward,div_self (P.nonzero _),one_mul,
    mul_eq_zero,div_eq_zero_iff,P.nonzero,false_or]


end Rectangle
end BUFM.Control

end
end


-- Positive.AxisModulus
section


/-! # The half-modulus along one coordinate of the ordered torus -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module Control
universe u v w
set_option maxHeartbeats 1200000

namespace Torus
variable {G E W K : Type u} [Group G] [Field E] [AddCommGroup W] [Module E W]
    [Group K] {H : Subgroup G} {r : G →* Module.End E W}
    {s t : G} {v : W} {a b : E} {g : K →* G}

variable {w : E} {ψ : ℕ → E} {n : ℕ}
def exponent {n : ℕ} (i : Fin n) : ℤ := (n : ℤ)-1-2*i.val

def value (n : ℕ) (w : E) (ψ : ℕ → E) (j : ℕ) :=
  (w^(j*(n-j)))⁻¹ * ∏ i ∈ Finset.range j, ψ i

theorem exponent_diff (i : Fin n) :
    (((i.val+1)*(n-(i.val+1)) : ℕ) : ℤ) - ((i.val*(n-i.val) : ℕ) : ℤ) = exponent i := by
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub i.isLt,Nat.cast_sub i.isLt.le,
    Nat.cast_add,Nat.cast_one,exponent]
  ring

theorem normalized (hw : w ≠ 0) (hψ : ∀ i < n, ψ i ≠ 0) (i : Fin n) :
    value n w ψ (i.val+1) / value n w ψ i.val * w^(exponent i) = ψ i.val := by
  have hu : ∏ z ∈ Finset.range i.val, ψ z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z hz ↦ hψ z ((Finset.mem_range.mp hz).trans i.isLt)
  rw [value,value,Finset.prod_range_succ,← exponent_diff,zpow_sub₀ hw,
    zpow_natCast,zpow_natCast]
  field_simp
  ring

structure Discrete (K : Type u) [Group K] (ϖ : K) where
  order : K → ℤ
  mul : ∀ x y, order (x*y) = order x + order y
  uniformizer : order ϖ = 1

namespace Discrete
variable {ϖ : K} (d : Discrete K ϖ)

theorem one : d.order 1 = 0 := by simpa using d.mul 1 1

def normalize (a : K →* E) (i : Fin n) (hw : w ≠ 0) : K →* E where
  toFun x := a x * w^(exponent i * d.order x)
  map_one' := by simp [d.one]
  map_mul' x y := by rw [map_mul,d.mul,mul_add,zpow_add₀ hw];ring

theorem unit (a : K →* E) (i : Fin n) (hw : w ≠ 0) {x : K} (hx : d.order x = 0) :
    d.normalize a i hw x = a x := by simp [normalize,hx]
end Discrete

end Torus
end BUFM.Jacquet

end
end
