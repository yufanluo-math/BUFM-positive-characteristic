import CoreBatch00118
import CoreBatch00258
import CoreBatch00244
import CoreBatch00270
import CoreBatch00121
import CoreBatch00178
import CoreBatch00248
import CoreBatch00103
import CoreBatch00106


-- Positive.ConsecutiveAxes
section


/-! # Isolating a single uniformizer on the torus -/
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

variable {ϖ : Fˣ} {E W : Type u} [Field E] [AddCommGroup W] [Module E W]
    {r : (Matrix ι ι F)ˣ →* Module.End E W} {v : W}

theorem Shape.at_zero (h : Shape e ϖ.val g) (hg : g 0 = 1) (l : ℕ) (hl : l ≤ n) :
    ∃ P : DiagonalForm (g l), ∀ i, P.d i = if (e i).val < l then ϖ.val else 1 := by
  cases l with
  | zero =>
    rw [hg]
    exact ⟨⟨fun _ ↦ 1,fun _ ↦ one_ne_zero,(diagonal_one (n := ι) (α := F)).symm⟩,fun i ↦ rfl⟩
  | succ l => exact h _ (Nat.succ_pos _) hl

theorem Shape.consecutive (h : Shape e ϖ.val g) (hg : g 0 = 1) (i : Fin n) :
    axis e i ϖ * g i.val = g (i.val+1) := by
  obtain ⟨P,hP⟩ := h.at_zero hg _ i.isLt.le
  obtain ⟨Q,hQ⟩ := h _ (Nat.succ_pos _) i.isLt
  apply Units.ext
  rw [Units.val_mul,(axisForm e i ϖ).read,P.read,Q.read,diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext z
  rw [hP,hQ]
  change (if e z = i then ϖ.val else 1) * _ = _
  by_cases hz : e z = i
  · simp [hz]
  rw [if_neg hz,one_mul]
  have hu : (e z).val ≠ i.val := fun he ↦ hz (Fin.ext he)
  split <;> split <;> first | rfl | omega

theorem Shape.eigen (h : Shape e ϖ.val g) (hg : g 0 = 1) (hu : FullUpper H)
    (hv : image r H v ≠ 0) {f : ℕ → E} (he : ∀ l ≤ n, Eigen r H v (g l) (f l)) (i : Fin n) :
    Eigen r H v (axis e i ϖ) (f (i.val+1) / f i.val) := by
  obtain ⟨P,_⟩ := h.at_zero hg _ i.isLt.le
  obtain ⟨Q,_⟩ := h _ (Nat.succ_pos _) i.isLt
  have x := (he _ i.isLt.le).inverse (hu.norm P) ((he _ i.isLt.le).ne (hu.norm P) hv)
  have y := (he _ i.isLt).mul x (hu.norm Q)
  rw [← h.consecutive hg i,mul_inv_cancel_right,← div_eq_mul_inv] at y
  exact y

end Rectangle
end BUFM.Control

end
end


-- Positive.JacquetAxes
section



/-! # Ordered normalized characters on the actual torus -/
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

variable {ϖ : Fˣ} {E W : Type u} [Field E] [AddCommGroup W] [Module E W]
    {r : (Matrix ι ι F)ˣ →* Module.End E W} {v : W}

variable {w : E} {ψ : ℕ → E} {ord : Discrete Fˣ ϖ}

/-- The normalization is the inverse square root of the upper Borel
modulus. It is trivial on all diagonal units. -/
def Occurs (e : ι ≃o Fin n) (ord : Discrete Fˣ ϖ) (H : Subgroup (Matrix ι ι F)ˣ)
    (r : (Matrix ι ι F)ˣ →* Module.End E W) (v : W) (w : E)
    (χ : Fin n → Fˣ →* E) : Prop :=
  image r H v ≠ 0 ∧ ∀ i x, w^(Torus.exponent i * ord.order x) • image r H (r (axis e i x) v) =
    χ i x • image r H v

def DiagonalEigen (e : ι ≃o Fin n) (ord : Discrete Fˣ ϖ)
    (r : (Matrix ι ι F)ˣ →* Module.End E W) (v : W) : Prop :=
  ∀ i x, ord.order x = 0 → ∃ a : E, r (axis e i x) v = a • v

theorem Shape.character (h : Shape e ϖ.val g) (hg : g 0 = 1) (hu : FullUpper H)
    (hv : image r H v ≠ 0) (hw : w ≠ 0) (hψ : ∀ i < n, ψ i ≠ 0)
    (he : ∀ l ≤ n, Eigen r H v (g l) (value n w ψ l))
    (hd : DiagonalEigen e ord r v) :
    ∃ χ : Fin n → Fˣ →* E, Occurs e ord H r v w χ ∧ ∀ i, χ i ϖ = ψ i.val := by
  have hz i := h.eigen hg hu hv he i
  have hu' (i x) (hx : ord.order x = 0) : ∃ c, Eigen r H v (axis e i x) c := by
    obtain ⟨c,hc⟩ := hd i x hx
    exact ⟨c,by rw [Eigen,hc,map_smul]⟩
  choose f hf using fun i ↦ ord.character (g := axis e i) hv
    (fun x ↦ hu.norm (axisForm e i x)) (hu' i) ⟨_,hz i⟩
  refine ⟨fun i ↦ ord.normalize (f i) i hw,⟨hv,fun i x ↦ ?_⟩,fun i ↦ ?_⟩
  · rw [show image r H (r (axis e i x) v) = _ from hf i x,smul_smul,mul_comm]
    rfl
  change f i ϖ * w^(Torus.exponent i * ord.order ϖ) = _
  rw [ord.uniformizer,mul_one,(hf i ϖ).unique (hz i) hv]
  exact Torus.normalized hw hψ i

theorem Occurs.unit {χ : Fin n → Fˣ →* E} (h : Occurs e ord H r v w χ)
    (i : Fin n) {x : Fˣ} (hx : ord.order x = 0) {a : E}
    (ha : r (axis e i x) v = a • v) : χ i x = a := by
  have hu := h.2 i x
  rw [hx,mul_zero,zpow_zero,one_smul,ha,map_smul] at hu
  exact smul_left_injective E h.1 hu.symm

end Rectangle
end BUFM.Control

end
end


-- Positive.SmoothPrincipal
section



/-! # A smooth local representation and its unipotent quotient -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Control Control.Rectangle Jacquet Jacquet.Torus
universe u v w
set_option maxHeartbeats 1200000

variable {E : Type u} [Field E] {n q : ℕ}

/-- All the unipotent groups and the elementary translations are subgroups
or elements of the general linear group in the same ordered basis. -/
structure SmoothPrincipal (E : Type u) [Field E] (n q : ℕ) where
  ι : Type u
  [finite : Fintype ι]
  [index : LinearOrder ι]
  e : ι ≃o Fin n
  F : Type u
  [field : Field F]
  O : Subring F
  ϖ : Fˣ
  mem : ϖ.val ∈ O
  clear : ∀ x : F, ∃ m : ℕ, ϖ.val^m * x ∈ O
  ord : Discrete Fˣ ϖ
  k : Type u
  [residue : Field k]
  [card : Fintype k]
  size : Fintype.card k = q
  red : O →+* k
  onto : Function.Surjective red
  ker : ∀ x, red x = 0 ↔ (⟨ϖ.val,mem⟩ : O) ∣ x
  N : Subgroup (Matrix ι ι F)ˣ
  H : Subgroup (Matrix ι ι F)ˣ
  small : ∀ a, a ∈ N ↔ (∀ i j, a.val i j ∈ O) ∧
      (∀ i j, j < i → a.val i j = 0) ∧ ∀ i, a.val i i = 1
  large : FullUpper H
  s : ℕ → (Matrix ι ι F)ˣ
  zero : s 0 = 1
  elem : Rectangle.Shape e ϖ.val s
  W : Type u
  [add : AddCommGroup W]
  [moduleW : Module E W]
  r : (Matrix ι ι F)ˣ →* Module.End E W
  [topN : TopologicalSpace N]
  [groupN : IsTopologicalGroup N]
  [compact : CompactSpace N]
  smooth : ∀ v : W, ∃ U : OpenSubgroup N, ∀ x ∈ U, r x.val v = v

attribute [instance] SmoothPrincipal.finite SmoothPrincipal.index SmoothPrincipal.field
  SmoothPrincipal.residue SmoothPrincipal.card SmoothPrincipal.add SmoothPrincipal.moduleW
  SmoothPrincipal.topN SmoothPrincipal.groupN SmoothPrincipal.compact

namespace SmoothPrincipal
variable (D : SmoothPrincipal E n q)

def space : JacquetSpace E where
  J := (Matrix D.ι D.ι D.F)ˣ
  W := D.W
  V := D.W ⧸ coinvKer D.r D.H
  r := D.r
  proj := (coinvKer D.r D.H).mkQ
  N := D.N
  H := D.H
  s := D.s

end SmoothPrincipal

end BUFM.Periods

end
end


-- Positive.SmoothEigen
section


/-! # The positive system from an eigenvector at an integral upper level -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Control Control.Rectangle Jacquet Jacquet.Torus
universe u v w
set_option maxHeartbeats 1200000

variable {E : Type u} [Field E] {n q : ℕ}

namespace SmoothPrincipal
variable {D : SmoothPrincipal E n q} {v : D.W} {U ψ : ℕ → E} {w : E}

structure AtPositive (D : SmoothPrincipal E n q) (v : D.W) (U : ℕ → E) : Prop where
  fixed : ∀ g : D.N, D.r g.val v = v
  empty : U 0 = 1
  eigen : ∀ j, 0 < j → j ≤ n →
    ∃ (I : Type u) (_ : Fintype I) (R : OrdinaryReps D.N (D.s j) I),
      positiveSum D.r R v = U j • v

theorem AtPositive.system (h : D.AtPositive v U) :
    PositiveSystem q n D.space.N D.space.H D.space.r v D.space.proj U D.space.s := by
  have Y := upper_model D.small
  refine ⟨smooth_of_open (D.r.comp D.N.subtype) D.smooth,h.fixed,?_,?_,h.empty,
    D.elem.exhausts Y (fun a ha ↦ (D.large a).mp ha) D.mem D.ϖ.ne_zero D.clear,?_⟩
  · exact le_of_eq (Submodule.ker_mkQ _)
  · intro a x
    have ha := (D.small _).mp a.prop
    exact Torus.fixed D.r ((D.large _).mpr ha.2) x
  intro j hj hl
  obtain ⟨I,f,R,hR⟩ := h.eigen j hj hl
  let d := of_residue (⟨D.ϖ.val,D.mem⟩ : D.O) D.ϖ.ne_zero D.red D.onto D.ker
  obtain ⟨h₁,h₂⟩ := D.elem.contracts_index d Y D.mem D.ϖ.ne_zero hj hl R
  rw [D.size] at h₂
  exact ⟨h₁,I,f,R,h₂,hR⟩

theorem ordered (h : D.space.Torus n w v ψ) (hw : w ≠ 0) (d : DiagonalEigen D.e D.ord D.r v) :
    ∃ χ : Fin n → D.Fˣ →* E, Occurs D.e D.ord D.H D.r v w χ ∧ ∀ i, χ i D.ϖ = ψ i.val := by
  apply D.elem.character D.zero D.large h.1 hw h.2.1 _ d
  intro l hl
  cases l with
  | zero =>
    rw [D.zero,show value n w ψ 0 = 1 by simp [value]]
    exact Eigen.one _ _ _
  | succ l => exact h.2.2 _ (Nat.succ_pos _) hl

end SmoothPrincipal

end BUFM.Periods

end
end


-- Positive.TorusSupport
section


/-! # Matching a torus eigencharacter with unordered Weil support -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Control Control.Rectangle Jacquet Jacquet.Torus
universe u v w
set_option maxHeartbeats 1200000

variable {E : Type u} [Field E] {n q : ℕ}

namespace SmoothPrincipal
variable {D : SmoothPrincipal E n q} {v : D.W} {U ψ : ℕ → E} {w : E}

variable {G I ι : Type u} [Group G] [Group I] [Fintype ι] [DecidableEq ι]
    {σ : I →* G} {R : G →* Matrix ι ι E} {ε : I → E} {θ : Fin n → I → E}
    {ν : Slope E q} {δ : I →* D.Fˣ}

/-- Joint pairs in the semisimple Weil parameter. A single permutation
orders both the uniformizer values and the inertia characters. -/
structure Support (I E : Type u) [Field E] (n : ℕ) where
  frob : Fin n → E
  inertia : Fin n → I → E

def OnJacquet (D : SmoothPrincipal E n q) (δ : I →* D.Fˣ) (w : E)
    (B : Support I E n) : Prop :=
  ∀ v : D.W, ∀ χ : Fin n → D.Fˣ →* E, Occurs D.e D.ord D.H D.r v w χ →
    ∃ τ : Equiv.Perm (Fin n), ∀ i,
      B.frob (τ i) = w^(n-1) * χ i D.ϖ ∧ ∀ t, B.inertia (τ i) t = χ i (δ t)

def HasPeriods (B : Support I E n) (R : G →* Matrix ι ι E) (σ : I →* G)
    (ε : I → E) (ν : Slope E q) : Prop :=
  ∀ (τ : Equiv.Perm (Fin n)) (a : ℕ → E), (∀ i, a i.val = B.frob (τ i)) →
    Split n ν a → Nonempty (FilteredParameter R σ (B.inertia ∘ τ) ε ν a)

structure UnitValues (D : SmoothPrincipal E n q) (δ : I →* D.Fˣ) (v : D.W)
    (θ : Fin n → I → E) : Prop where
  units : ∀ t, D.ord.order (δ t) = 0
  onto : ∀ x, D.ord.order x = 0 → ∃ t, δ t = x
  action : ∀ i t, D.r (axis D.e i (δ t)) v = θ i t • v

theorem UnitValues.eigen (h : D.UnitValues δ v θ) :
    DiagonalEigen D.e D.ord D.r v := by
  intro i x hx
  obtain ⟨t,rfl⟩ := h.onto _ hx
  exact ⟨_,h.action i t⟩

theorem UnitValues.parameter {B : Support I E n}
    (h : D.UnitValues δ v θ) (hl : D.OnJacquet δ w B) (hp : HasPeriods B R σ ε ν)
    (hw : w ≠ 0) (ht : D.space.Torus n w v ψ) (hs : Split n ν (fun i ↦ w^(n-1)*ψ i)) :
    Nonempty (FilteredParameter R σ θ ε ν (fun i ↦ w^(n-1)*ψ i)) := by
  obtain ⟨χ,ho,hχ⟩ := ordered ht hw h.eigen
  obtain ⟨τ,hτ⟩ := hl v χ ho
  have he : θ = B.inertia ∘ τ := by
    funext i t
    exact ((hτ i).2 t).trans (ho.unit _ (h.units t) (h.action i t)) |>.symm
  rw [he]
  exact hp τ _ (fun i ↦ by rw [(hτ i).1,hχ]) hs

end SmoothPrincipal

end BUFM.Periods

end
end


-- Positive.DoubleScalarExtension
section


/-! # Comparing subspaces in two coefficient splittings -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped TensorProduct
variable {K L V W F : Type u} [Field K] [Field L] [Field F]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]


variable [Algebra K L] [Algebra L F] [Algebra K F]

/-- Two coordinate systems agreeing on the original space give the
same images of every subspace after extending scalars in one or two
stages. -/
theorem same_images (a : (F ⊗[K] V) ≃ₗ[F] W)
    (b : (F ⊗[L] (L ⊗[K] V)) ≃ₗ[F] W)
    (h : ∀ x, b (1 ⊗ₜ[L] (1 ⊗ₜ[K] x)) = a (1 ⊗ₜ[K] x)) (A : Submodule K V) :
    ((A.baseChange L).baseChange F).map b.toLinearMap =
      (A.baseChange F).map a.toLinearMap := by
  rw [← Submodule.span_eq A]
  simp only [Submodule.baseChange_span,Submodule.map_span,Set.image_image]
  exact congrArg (fun f : V → W ↦ Submodule.span F (f '' (A : Set V))) (funext h)

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.SinglePeriodSplitting
section




/-! # The same coefficient coordinates on the isocrystal and on its filtered extension -/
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

/-- Use the same coefficient embeddings for the Frobenius calculation and
for the filtration. The comparison of the splittings is imposed only
on vectors of the original isocrystal. -/
structure Compatible (P : Period B ν) (Φ : Matrix (Fin n) (Fin n) F) where
  X : Splits ν (S × P.J) P.t Φ P.k
  same : P.H.τ = X.τ
  basis : ∀ x, P.H.split (1 ⊗ₜ[P.L] (1 ⊗ₜ[P.K] x)) = X.c (1 ⊗ₜ[P.K] x)

namespace Compatible
variable {P} (D : P.Compatible Φ)

omit [Fintype S] in
theorem filtration (h : D.X.corresponds A₀ U) :
    P.H.corresponds (A₀.baseChange P.L) U := by
  unfold Filtered.corresponds
  rw [same_images D.X.c P.H.split D.basis,D.same]
  exact h

theorem blocks (h : D.X.corresponds A₀ U) (ha : P.fixed A₀) (hu : ClosedFor Φ U) :
    Nonempty (Blocks ν (S × P.J) P.k (P.onPart A₀ ha) (restriction hu)) :=
  ⟨D.X.blocks h (fun x hx ↦ by rw [P.power]; exact P.repeated ha _ x hx) hu⟩

end Compatible

end Splitting.Period

end Weil

end BUFM.Periods

end
end


-- Positive.UnderlyingPeriods
section


/-! # Compatibility of the two degree computations with the underlying period functor -/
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


open Splitting
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

/-- Fix one semistable period module and the coefficient decompositions.
Only the subspaces in the specified finite diagram need to descend. -/
structure UnderlyingComparison (B : S → Filtration F n) (ν : Slope F q)
    (Φ M : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F) where
  P : Period B ν
  ambient : P.forget.WeaklyAdmissible ⊤
  sub : ∀ U, CoordinateStable Φ M θ U → Submodule P.K P.V
  coord : P.Compatible Φ
  stable : ∀ U hU, P.forget.Stable (sub U hU)
  descent : ∀ U hU, coord.X.corresponds (sub U hU) U

namespace UnderlyingComparison
variable (D : UnderlyingComparison B ν Φ M θ)

abbrev Y := D.P.forget

omit [Group I] [Fintype S] in
theorem full (hU : CoordinateStable Φ M θ ⊤) : D.sub ⊤ hU = ⊤ :=
  D.coord.X.full (D.descent _ hU)

omit [Group I] [Fintype S] in
theorem mono (U : Submodule F (Fin n → F)) (hU : CoordinateStable Φ M θ U)
    (V : Submodule F (Fin n → F)) (hV : CoordinateStable Φ M θ V)
    (h : U ≤ V) : D.sub U hU ≤ D.sub V hV :=
  D.coord.X.included (D.descent U hU) (D.descent V hV) h

omit [Group I] in
theorem hodge_eq (U : Submodule F (Fin n → F)) (hU : CoordinateStable Φ M θ U) :
    D.Y.tH (D.sub U hU) = hodge B U :=
  D.P.H.on_subobject (D.coord.filtration (D.descent U hU))

omit [Group I] in
theorem newton_eq (U : Submodule F (Fin n → F)) (hU : CoordinateStable Φ M θ U) :
    D.Y.tN (D.sub U hU) = newtonNumber S ν hU.frob := by
  haveI := D.P.labels
  obtain ⟨c⟩ := D.coord.blocks (D.descent U hU) (D.stable U hU).1 hU.frob
  exact (D.P.at_frob (D.stable U hU).1).trans
    (normalized c D.P.positive (D.P.part_injective _))

end UnderlyingComparison

end Weil

end BUFM.Periods

end
end


-- Positive.AmbientAdmissibility
section


/-! # From equality on the Weil subobject to the unrestricted admissibility test -/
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

namespace UnderlyingComparison
variable (D : UnderlyingComparison B ν Φ M θ)

omit [Group I] in
include D in
theorem necessary : WeakOnCoordinates B ν Φ M θ ⊤ := by
  have h := CoordinateStable.all Φ M θ
  refine ⟨⟨h.toInvariant,?_⟩,fun V _ hV ↦ ?_⟩
  · rw [← D.hodge_eq _ h,← D.newton_eq _ h,D.full]
    exact D.ambient.2.1
  rw [← D.hodge_eq _ hV,← D.newton_eq _ hV]
  exact D.ambient.2.2 _ le_top (D.stable _ hV)

omit [Group I] in
theorem subobject (hU : CoordinateStable Φ M θ U) (h : WeakOnCoordinates B ν Φ M θ U) :
    D.Y.WeaklyAdmissible (D.sub U hU) := by
  apply D.Y.from_ambient D.ambient (D.stable _ _)
  rw [D.hodge_eq,D.newton_eq]
  exact h.1.choose_spec

omit [Group I] in
theorem balanced_sub (D : UnderlyingComparison B ν (diag n a) M θ)
    (ha : ∀ i : Fin n, a i.val ≠ 0) (h : Eligible B M ν a A) :
    D.Y.WeaklyAdmissible (D.sub _ (CoordinateStable.of_preserves h.1 a θ)) :=
  D.subobject _ (isWeak ha D.necessary h)

end UnderlyingComparison

end Weil

end BUFM.Periods

end
end


-- Positive.SeparatedDiamonds
section



/-! # The diagonal actions at and away from the auxiliary places -/
noncomputable section
namespace BUFM.Control
open Module LinearMap Iwahori
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

namespace Adeles
variable {G D Δ A I M Y W O : Type u} [Group G] [CommGroup D] [CommGroup Δ]
    [MulAction D Y] [MulAction Δ Y] [MulAction G M] [CommRing O] [Group W]
    {U : Subgroup G} {χ : U →* D} {π : M → Y} {w : W →* G}
    {l : Length W} {t : W → Module.End O (Y → O)}
    {R : Representatives A I} {P : Level A Y} {H : RawHecke I O (Y → O)}

namespace Separated
variable (B : Separated R P π G) (E : IwahoriAction χ π w l t)
include B E

theorem lift_diamond (e : U) (a : A) :
    P.π (B.lift e.val⁻¹ a) = χ e • P.π a := by
  rw [← B.agrees,B.action,E.action,B.agrees]

theorem normalized : R.Normalized P D := by
  constructor
  · intro d a
    obtain ⟨e,rfl⟩ := E.quotient d
    refine ⟨_,B.lift_diamond E e a,Equiv.refl _,?_⟩
    intro i
    rw [B.positive,B.lift_diamond E]
    rfl
  intro d z k a
  obtain ⟨e,rfl⟩ := E.quotient d
  refine ⟨_,B.lift_diamond E e a,Equiv.refl _,?_⟩
  intro i
  rw [B.good,B.lift_diamond E]
  rfl

end Separated

def Independent (G Δ : Type u) [Group G] [CommGroup Δ] [MulAction G M] [MulAction Δ Y]
    (π : M → Y) : Prop :=
  ∀ d : Δ, ∃ v : M → M, (∀ a, π (v a) = d • π a) ∧
    ∀ (g : G) a, v (g • a) = g • v a

theorem Independent.equivariant (h : Independent G Δ π)
    (E : IwahoriAction χ π w l t) (g : W) : Equivariant Δ (t g) := by
  obtain ⟨J,j,C,_,_,hx⟩ := E.reps g
  intro d f
  obtain ⟨v,hv,hg⟩ := h d
  funext y
  obtain ⟨a,rfl⟩ := E.onto y
  change t g (fun x ↦ f (d • x)) (π a) = t g f (d • π a)
  rw [← hv a,hx,hx]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg f
    ((hv _).symm.trans (congrArg π (hg _ _)))

end Adeles
end BUFM.Control

end
end


-- Positive.AuxiliaryQuotient
section



/-! # Recovering the auxiliary and hyperspecial Hecke actions from a common quotient -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

variable {α : I → E → ℕ → K}


structure AuxiliaryQuotient (R₀ : Representatives M₀ I) (QY : Level M₀ Y)
    (C : Coweights p j l (J × ι) O)
    (t₀ : W → Module.End O (Y → O)) (r₁ : WeylGroup J ι →* W)
    (Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y)
    (L Z : Type u) [MulAction (Factors ιw Ω p a) L] where
  group : Type u
  [grp : Group group]
  M : Type u
  [act : MulAction group M]
  U : Subgroup group
  χ : U →* GroupOf (J × ι) (p^(2*j))
  m : W →* group
  π : M → Y
  operators : IwahoriAction χ π m l t₀
  coordinates : WeylCoordinates operators C r₁ Prod.fst
  sep : Adeles.Separated R₀ QY π group
  separate : Adeles.Independent group (Factors ιw Ω p a) π
  hyp : Subgroup group
  [action : MulAction hyp Z]
  level : FlagQuotient (Factors ιw Ω p a) hyp M L X Z
  maps : level.fine = Q.π ∘ π
  rel : Z → Z → WeylGroup J ι
  stable : ∀ (g : hyp) z u, rel (g • z) (g • u) = rel z u
  depth : level.AtDepth p
  cell : ∀ σ, ∃ y : hyp, y.val = m (r₁ σ) ∧
    Cell U hyp level.base y (fun z ↦ rel level.base z = σ)

attribute [instance] AuxiliaryQuotient.grp AuxiliaryQuotient.act AuxiliaryQuotient.action

namespace AuxiliaryQuotient
variable (B₁ : AuxiliaryQuotient R₀ QY C t₀ r₁ Q L Z) (top : Formulas R₀ QY H)

def affine (top : Formulas R₀ QY H) : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁ where
  group := B₁.group
  M := B₁.M
  U := B₁.U
  χ := B₁.χ
  m := B₁.m
  π := B₁.π
  operators := B₁.operators
  coordinates := B₁.coordinates
  away := B₁.sep.commute B₁.operators top
  independent := B₁.separate.equivariant B₁.operators

def hyperspecial : Hyperspecial (B₁.affine top) Q L Z where
  hyp := B₁.hyp
  action := B₁.action
  level := B₁.level
  maps := B₁.maps
  rel := B₁.rel
  stable := B₁.stable
  depth := B₁.depth
  cell := B₁.cell

end AuxiliaryQuotient

end Cover
end BUFM.Control

end
end


-- Positive.PanelQuotientFlags
section




/-! # From the two orbit quotients to the actual finite flag fibres -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Positions Positions.Variety

variable {δ : ∀ k, (L k).Kˣ →* Component p j}

open MulAction IsLocalRing Adeles
variable [Fact p.Prime] {M Y X W Δ : Type u} [MulAction (ProductGroup L ι) M]
    [CommGroup Δ] [MulAction Δ Y] [MulAction Δ X] [MulAction Δ W]
    [MulAction (GroupOf (J × ι) (p^(2*j))) Y]

variable {F : Level M Y} {D : Level M X} {B : Level M W}

def compatible (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι]
    [MulAction (ProductGroup L ι) M] (D : Level M X) (B : Level M W) (F : Level M Y) (Δ : Type u)
    [CommGroup Δ] [MulAction Δ Y] [MulAction Δ X] [MulAction Δ W] : Prop :=
  ∀ d : Δ, ∃ v : M → M, (∀ a, F.π (v a) = d • F.π a) ∧
    (∀ a, D.π (v a) = d • D.π a) ∧ (∀ a, B.π (v a) = d • B.π a) ∧
    ∀ (g : ProductGroup L ι) a, v (g • a) = g • v a

omit [Fact p.Prime] [MulAction (GroupOf (J × ι) (p^(2*j))) Y] in
theorem compatible.independent (h : compatible L ι D B F Δ) :
    Independent (ProductGroup L ι) Δ F.π := by
  intro d
  obtain ⟨v,hv,_,_,hg⟩ := h d
  exact ⟨v,hv,hg⟩

omit [Fact p.Prime] [MulAction (GroupOf (J × ι) (p^(2*j))) Y] in
theorem compatible.parallel (h : compatible L ι D B F Δ) : Parallel D F (iw L ι) Δ := by
  intro d
  obtain ⟨v,hv,hw,_,hg⟩ := h d
  exact ⟨v,hw,hv,fun g ↦ hg g.val⟩

omit [Fact p.Prime] in
theorem levels_by (u : D.By (iw L ι)) (a b : M) :
    D.π a = D.π b ↔ ∃ h : hyperspecial L ι, h • base L ι = base L ι ∧ h • a = b := by
  rw [u]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨Subgroup.inclusion (iw_le _ _) g,(preserves _).mpr ((iw_entry _).mp g.prop),rfl⟩
  rintro ⟨g,hg,rfl⟩
  exact ⟨⟨g.val,(iw_entry _).mpr ((preserves _).mp hg)⟩,rfl⟩

def quotient (u : D.By (iw L ι)) (v : B.By (hyperspecial L ι))
    (h : compatible L ι D B F Δ) :
    FlagQuotient Δ (hyperspecial L ι) M W X (Flags L ι) where
  base := base L ι
  s z := Classical.choose (trans z)
  rep z := Classical.choose_spec (trans z)
  coarse := B.π
  fine := D.π
  forget := B.π ∘ D.sectionAt
  compat := v.forget u (Subgroup.inclusion (iw_le _ _)) (fun _ _ ↦ rfl)
  lift := B.sectionAt
  section_eq := B.at_point
  full := D.onto
  coarse_orbit := v
  fine_orbit := levels_by u
  transport d := by
    obtain ⟨f,_,hx,hw,hg⟩ := h d
    exact ⟨f,hx,hw,fun g ↦ hg g.val⟩

end BUFM.Control.Panel

end
end


-- Positive.TowerFromQuotients
section



/-! # Construction of the tower from coset and ordinary eigenvector data -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

variable {α : I → E → ℕ → K}


theorem Tower.from_quotients [IsAlgClosed K]
    (A₀ : AuxiliaryQuotient R₀ QY C t₀ r₁ Q L Z)
    (R : Cover A₁ (Factors ιw Ω p a) L₀ L)
    (first : Formulas R₀ base H₄) (hY : Effective R₀ QY) (hg : R₀.Disjoint)
    (qx : QX.Compatible QY Q.π) (ql : QL.Compatible QX A₀.level.forget)
    (q₀ : QL₀.Compatible QL R.π)
    (ex : Effective R₀ QX) (el : Effective R₀ QL) (e₀ : Effective R₀ QL₀)
    (ep : R₀.Normalized QY (Factors ιw Ω p a))
    (d : Lowering R₀ base QL₀)
    (hd : ∀ x, (∀ i, V₀ i x = 0) → x = 0)
    (ht : ∀ z i k x, V₀ i ((R₀.good z k).op QY x) = α z i k • V₀ i x)
    {J₀ : Type u} {U₀ : J₀ → Translates M₀}
    (hu : PositiveFamily QY R₀.positive U₀) {B : ∀ i, J₀ → Module.End K (T i → K)}
    (hb : ∀ i k x, B i k (V₀ i x) = V₀ i ((U₀ k).op QY x))
    (ho : ∀ i, ∀ v ∈ Submodule.span K (Set.range (V₀ i)), v ≠ 0 →
      (∀ k, ∃ c : K, B i k v = c • v ∧ IntegralUnit O c) →
      Nonempty (OrdinarySummand D φ C t₀ V₀ α P At i)) :
    Tower p j a ιw Ω H₄ D φ P At := by
  obtain ⟨H,top,ht'⟩ := hY.operators hg hd ht
  exact Tower.from_ordinary (A₀.hyperspecial top) R top first qx ql q₀ ex el e₀ ep
    (A₀.sep.normalized A₀.operators) d hd ht' (hu.factors top hd ht' hb) hb ho

end Cover
end BUFM.Control

end
end


-- Positive.ClassicalColumn
section


/-! # Finite characters and the simultaneous system of positive eigenvalues -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

variable {α : I → E → ℕ → K}


variable {J₀ : Type u}
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}

/-- Data at an unprojected summand and a simultaneous system of
positive eigenvalues. The character belongs to the finite group. -/
structure ClassicalColumn (D : GoodLabels I O) (φ : I → G)
    (C : Coweights p j l (J × ι) O) (t₀ : W → Module.End O (Y → O))
    (V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)) (α : I → E → ℕ → K)
    (P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop)
    (At : J → G → G → Prop) (i : E) (u : J₀ → K) where
  z : Factors ιw Ω p a →* K
  r : G →* Matrix ι ι K
  weight : ∀ (g : Factors ιw Ω p a) f, V₀ i (shift g f) = z g • V₀ i f
  monomial : ∀ g, ∃ M : Module.End K (T i → K), ∀ x, V₀ i (t₀ g x) = M (V₀ i x)
  units : ∀ g : GroupOf (J × ι) (p^(2*j)), ∃ M : Module.End K (T i → K),
    ∀ x, V₀ i (shift g x) = M (V₀ i x)
  satake : ∀ i₀, Spherical.Parameter (D.q i₀) (r (φ i₀)) (α i₀ i) (algebraMap O K (D.u i₀).val)
  row : P₁ z r u
  localAt : ∀ z g v, At z g v →
    LocalOnFull C t₀ V₀ (fun _ ↦ r) i z g v

def FamilyOfColumns (D : GoodLabels I O) (φ : I → G)
    (C : Coweights p j l (J × ι) O) (t₀ : W → Module.End O (Y → O))
    (V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)) (α : I → E → ℕ → K)
    (P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop)
    (At : J → G → G → Prop) (B : ∀ i, J₀ → Module.End K (T i → K)) : Prop :=
  ∀ i, ∀ v ∈ Submodule.span K (Set.range (V₀ i)), v ≠ 0 →
    ∀ u : J₀ → K, (∀ k, B i k v = u k • v) → (∀ k, IntegralUnit O (u k)) →
      Nonempty (ClassicalColumn D φ C t₀ V₀ α P₁ At i u)

end Cover
end BUFM.Control

end
end
