import CoreBatch10513
import CoreBatch10515
import BUFM.FiniteComparison
import CoreBatch00648
import CoreBatch00703
import BUFM.GroupCoefficients
import CoreBatch10247


-- LaurentOnImage
section



/-! # The Laurent formula over an arbitrary coefficient ring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Matrix Diagonal RegularAction
universe u
variable {α ι κ A B C T W U : Type u} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing A] [CommRing B] [CommRing C] [Algebra B C] [CommRing T]
    [Group W] [Fintype W] [Ring U]
    {p j n N m : ℕ}


variable {L : Type u} [CommRing L] [NeZero (p^(2*j))]
    {q : B →+* A} {δ : GroupOf α (p^(2*j)) →* Mat (GroupOf α (p^(2*j))) ι B}
    {w : W →* Mat (GroupOf α (p^(2*j))) ι B}
    {a : L →+* Mat (GroupOf α (p^(2*j))) ι B}
    {φ : C →+* Mat (GroupOf α (p^(2*j))) ι B}
    {x : α → C} {b : α → Fin N → B} {g : B →+* T}
    {s : SplitImage (augment q (Weyl.norm w)) κ}



set_option maxHeartbeats 2700000

open Jacquet
variable {G : Type u}
variable [Group G] {ι₀ Λ K J₀ E : Type u} [Fintype ι₀] [DecidableEq ι₀]
    [CommRing Λ] [Field K] [Infinite K] [Fintype J₀] [DecidableEq J₀]
    {q₀ : E → L →+* K} {r : E → G →* Matrix ι₀ ι₀ K} {c : G → ℕ → L}
    {Y : E → Type u} [∀ e, Fintype (Y e)] [∀ e, DecidableEq (Y e)]
    {P₀ : ∀ e, Matrix (Y e) J₀ K} {w₀ : E → Λ →+* K}
    {a₀ : L →+* Matrix J₀ J₀ Λ} {X₀ D₀ : ι₀ → Matrix J₀ J₀ Λ}
    {f₀ t₀ : G}

/-- Neither finiteness nor a faithful presentation of the translation
algebra is needed. All translations are read in the actual image. -/
theorem GraphProjection.in_image
    {H : PolynomialData q δ w a φ x b} (D : GraphMatrices H s g)
    (π : GraphProjection D)
    (F : Lattice a₀ q₀ w₀ P₀) (E₀ : EigenValues q₀ r c)
    (he : ∀ e, LocalPiece (w₀ e) (P₀ e) X₀ D₀ (r e) f₀ t₀)
    (i : ι₀ → α) (τ : Matrix J₀ J₀ Λ →+* Mat (GroupOf α (p^(2*j))) ι B)
    (ha : ∀ y, a y = τ (a₀ y)) (hx : ∀ l, τ (X₀ l) = φ (x (i l)))
    (hd : ∀ l, τ (D₀ l) = δ (generator _ (i l)))
    (v : Fin N → B) (hb : ∀ k, b (i k) = v) (r₁ r₂ : ℤ) (k : ℕ)
    (P : MvPolynomial (Fin (Fintype.card ι₀)) B)
    (form : LaurentFormula ι₀ v r₁ (r₂ % ((p^(2*j) : ℕ) : ℤ)).toNat k P) :
    D.action (JointRing.right B (c (f₀^r₁*t₀^r₂) k)) =
      D.action (elementary_word ι₀
        (JointRing.right B ((-1 : L) ^ Fintype.card ι₀ * c f₀⁻¹ 0))
        (fun n ↦ JointRing.right B (c f₀ n)) r₁ P) := by
  obtain ⟨hX,hD⟩ := F.integral_units E₀ he
  let Q := RingHom.ker φ
  let ρ := RingHom.kerLift φ
  let bar := Ideal.Quotient.mk Q
  have base : OverBase φ := H.base
  have invert (l : ι₀) : IsUnit (bar (x (i l))) :=
    quotient_unit φ base (by rw [← hx l];exact (hX l).map τ)
  let z (l : ι₀) := (invert l).unit
  have hz (l : ι₀) : (z l : C ⧸ Q) = bar (x (i l)) := (invert l).unit_spec
  have him (l : ι₀) : ρ (z l : C ⧸ Q) = φ (x (i l)) := by rw [hz];rfl
  have hy (l : ι₀) : π.ζ (generator _ (i l)) = ρ (value v (z l : C ⧸ Q)) := by
    rw [π.generators,hb,hz]
    change _ = ρ (value v (Ideal.Quotient.mk Q (x (i l))))
    rw [quotient_value]
    rfl
  have h₀ (b₀ : B) :
      JointRing.act a (algebraMap B (JointRing B L) b₀) = ρ (algebraMap B (C ⧸ Q) b₀) :=
    (JointRing.on_left a b₀).trans (quotient_scalars φ base b₀).symm
  have hi : JointRing.right B ((-1 : L) ^ Fintype.card ι₀ * c f₀⁻¹ 0) *
      ((-1 : JointRing B L) ^ Fintype.card ι₀ * JointRing.right B (c f₀ 0)) = 1 := by
    simpa only [_root_.map_mul,map_pow,map_neg,map_one] using
      congrArg (JointRing.right B) (inverse_frobenius E₀ f₀)
  have hP := graph_word_of_formula (Δ := GroupOf α (p^(2*j))) (ι := ι) (J := J₀)
    (Λ := Λ) (R := C ⧸ Q) (V := JointRing B L) ι₀ (p^(2*j)) v r₁ r₂ k P form
  refine π.respect _ _ ?_
  rw [JointRing.on_right,ha,F.integer_polynomial E₀ he]
  apply hP δ π.ζ π.hc π.Q τ ρ (JointRing.act a) D₀ X₀ hD hX
    (fun l ↦ generator _ (i l)) (fun _ ↦ exponent_torus _) hd z
    (fun l ↦ by rw [him,hx]) hy (fun l d ↦ by rw [him];exact H.comm _ _)
    (fun l d ↦ by rw [him];exact π.comm _ _) h₀ _ _ hi
  intro n
  rw [JointRing.on_right,ha,frobenius_polynomial F E₀ he]

end BUFM.Patch
end

#print axioms BUFM.Patch.GraphProjection.in_image


end


-- SimultaneousGraph
section




/-! # A single graph for both characters, all marks and every coefficient

The matrix size is fixed before the graph is chosen. At any specialization
on which the parameter map factors through augmentation, the action on
the entire joint ring becomes the action in the prescribed split image.
-/

set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Matrix Diagonal RegularAction RawRing
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 550000

variable {p : ℕ} [Fact p.Prime] {n j : ℕ}
    {S G κ ι K J : Type u} [CommRing S] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {I : Ideal S}

namespace FiniteHecke
variable {D : FiniteHecke p n j S G κ ι K}

/-- The right hand side for the mixed word. Only the elementary
coefficients of the Frobenius polynomial and its inverse determinant
occur on the spherical side. -/
def expression (D : FiniteHecke p n j S G κ ι K) (f : G)
    (b : Fin (Fintype.card ι) → S) (r s : ℤ) (k : ℕ) : JointRing D.B D.L :=
  elementary_word ι (JointRing.right D.B ((-1 : D.L)^Fintype.card ι * D.c f⁻¹ 0))
    (fun i ↦ JointRing.right D.B (D.c f i)) r
    (commonPolynomial ι (D.l ∘ b) r (s % ((p^(2*j) : ℕ) : ℤ)).toNat k)

structure FullAction (M : D.Matrices) : Prop where
  projection : Nonempty (GraphProjection M)
  free : Module.Free D.T (κ → D.T)
  finite : Module.Finite D.T (κ → D.T)
  specialize : ∀ {R : Type u} [CommRing R] (u : D.T →+* R) (v : D.A →+* R),
    u.comp D.g = v.comp D.q → ∀ y : JointRing D.B D.L,
    u.mapMatrix (M.action y) =
      v.mapMatrix (D.split.L * augment D.q (JointRing.act D.a y) * D.split.P)
  formula : ∀ {f t : G} {b : Fin (Fintype.card ι) → S}, D.AtMark f t b →
    ∀ (r s : ℤ) (k : ℕ), M.action (JointRing.right D.B (D.c (f^r*t^s) k)) =
      M.action (D.expression f b r s k)

/-- A new existential choice, since the trace-only existence statement
does not prescribe a projection for an arbitrary chosen matrix action. -/
theorem fullAction [Infinite K] (D : FiniteHecke p n j S G κ ι K) (hn : 0 < n) :
    ∃ M : D.Matrices, FullAction M := by
  obtain ⟨M,⟨π⟩⟩ := full_graph hn D.size D.prec D.onto D.nil D.output D.H D.split D.g
  refine ⟨M,⟨π⟩,inferInstance,inferInstance,?_,?_⟩
  · intro R _ u v h y
    rw [M.formula, ← M.fixed]
    ext i k
    exact DFunLike.congr_fun h _
  intro f t b P r s k
  exact GraphProjection.in_image M π D.lattice D.eigen P.piece P.i D.reduction (fun _ ↦ rfl)
    P.hx P.hz (D.l ∘ b) P.hb r s k _
    (commonPolynomial_formula ι (D.l ∘ b) r (s % ((p^(2*j) : ℕ) : ℤ)).toNat k)

variable {M : D.Matrices}
theorem FullAction.evaluated (a : FullAction M) (U : D.Evaluation I)
    {f t : G} {b : Fin (Fintype.card ι) → S} (P : D.AtMark f t b) (r s : ℤ) (k : ℕ) :
    M.hecke U.ψ (D.c (f^r*t^s) k) =
      U.ψ.mapMatrix (M.action (D.expression f b r s k)) :=
  congrArg U.ψ.mapMatrix (a.formula P r s k)

theorem agree_on_graph (M : D.Matrices) (U V : D.Evaluation I)
    {R : Type u} [CommRing R] (u : S ⧸ I →+* R)
    (h : u.comp (U.ψ.comp D.g) = u.comp (V.ψ.comp D.g))
    (x : JointRing D.B D.L) :
    u.mapMatrix (U.ψ.mapMatrix (M.action x)) = u.mapMatrix (V.ψ.mapMatrix (M.action x)) := by
  rw [M.formula]
  ext i k
  exact DFunLike.congr_fun h _

end FiniteHecke
end BUFM.Patch
end

#print axioms BUFM.Patch.FiniteHecke.fullAction


end


-- SelectedGraphs
section



/-! # Two evaluations of the same simultaneous graph at each finite level -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 1160000
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ} [Nonempty ι]

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}

variable {l₀ : ℕ} {J₃ : Patch.FiniteHecke p n l₀ (N.WeightAlgebra X) D.Even κ ι K₂}
open Patch.FiniteHecke

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {F₀ : FixedAction N X κ}


/-- Keep each graph and its complete substitution rule together with the
two actions constructed from those very matrices. -/
structure HeckeLevels.Selected (Y : HeckeLevels π D S₀ d₂ I₂ F₀ K₂)
    (A : TraceInputs π D S₀ d₂ I₂ κ t₀ r₀ B₀) : Prop where
  identical : ∃ M : ∀ n, (Y.data n).Matrices, ∀ n,
    FullAction (M n) ∧
    A.T₂.act n = ((Y.pairs n).U.take (M n) (ι × ι)).act ∧
    A.T₃.act n = ((Y.pairs n).V.take (M n) (ι × ι)).act

theorem HeckeLevels.select_graphs [IsAlgClosed K₂] [Infinite K₂]
    (Y : HeckeLevels π D S₀ d₂ I₂ F₀ K₂) (hO : Coefficient p O)
    (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (he : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v) :
    ∃ A : TraceInputs π D S₀ d₂ I₂ κ t₀ r₀ B₀, Y.Selected A := by
  choose M hM using fun n ↦ fullAction (Y.data n) (Nat.succ_pos n)
  let t (n : ℕ) := (Y.pairs n).U.take (M n) (ι × ι)
  let z (n : ℕ) := (Y.pairs n).V.take (M n) (ι × ι)
  have ht (n : ℕ) : AtLevel S₀ .trivial (d₂ n) (t n) :=
    (Y.pairs n).P.atLevel _ _ (Y.pairs n).trivial
  have hz (n : ℕ) : AtLevel S₀ .distinct (d₂ n) (z n) :=
    (Y.pairs n).P.atLevel _ _ (Y.pairs n).distinct
  have hfixed (n : ℕ) : F₀.matchesAt n (d₂ n) (t n) :=
    fun g ↦ (Y.pairs n).U.tests (M n) (Y.pairs n).f (Y.pairs n).f'
      (Y.pairs n).hf (Y.pairs n).comm g _ ((Y.pairs n).fixed g)
  let A : TraceInputs π D S₀ d₂ I₂ κ t₀ r₀ B₀ := {
    diagonal := Y.hd
    T₂ := Patch.Sample.system t Y.hc
    T₃ := Patch.Sample.system z Y.hc
    first := assemble Y.hc ht hO
    second := assemble Y.hc hz hO
    same := fun g ↦ Eventually.of_forall (fun n ↦
      (Y.pairs n).U.compare (M n) (Y.pairs n).V _ (Y.pairs n).same g)
    fixed := F₀.fixed Y.hc Y.hd h₀ he hfixed }
  exact ⟨A,⟨M,fun n ↦ ⟨hM n,rfl,rfl⟩⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes
end

#print axioms BUFM.Primes.Marking.Ambient.Projection.HeckeLevels.select_graphs


end


-- FullTowers
section



/-! # The diagonal sequence with all mixed operators on each graph -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}


variable {l₀ : ℕ} [DecidableEq N.J] {F₀ : FixedAction N X κ}
    {J₄ : Patch.IntegralHecke p (n+1) l₀ O D.Even κ ι K₂ N.J X.WeightIndex}
open Patch.IntegralHecke Patch.Truncated
set_option synthInstance.maxHeartbeats 1290000
set_option maxHeartbeats 6500000

variable [IsDomain O] [IsDiscreteValuationRing O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}


/-- The infinite family of graphs is selected only after the diagonal
subsequence of the classical levels has been fixed. Each of the two
types uses the same matrices at every index. -/
theorem exact_towers [IsAlgClosed K₂] [Infinite K₂] [Nonempty ι]
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (he : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v)
    (h : ∀ n, ∀ᶠ m in atTop, Realizable π D S₀ F₀ K₂ n m) :
    ∃ (d₂ : ℕ → ℕ) (Y : HeckeLevels π D S₀ d₂ (targetIdeal N X) F₀ K₂)
      (A : TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀), Y.Selected A := by
  haveI := hO.prime
  have hh (n : ℕ) : ∀ᶠ m in atTop, Available π D S₀ F₀ K₂ n m := by
    filter_upwards [h n] with m hm
    obtain ⟨j,J₄,P₀,f₄,g₄,U₄,V₄,E₀⟩ := hm
    exact E₀.available P₀ h₀.coeff h₀.mark
  obtain ⟨d₂,⟨Y₄⟩⟩ := select_levels hh
  haveI := hO.complete
  exact ⟨d₂,Y₄,Y₄.select_graphs hO h₀ he⟩

theorem towers_on_graphs [IsAlgClosed K₂] [Infinite K₂] [Nonempty ι]
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (he : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v)
    (h : ∀ n, ∀ᶠ m in atTop, Realizable π D S₀ F₀ K₂ n m) :
    ∃ d₂, Nonempty (TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀) := by
  obtain ⟨d₂,_,A,_⟩ := exact_towers hO h₀ he h
  exact ⟨d₂,⟨A⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
#print axioms BUFM.Primes.Marking.Ambient.Projection.towers_on_graphs

end


-- PatchScopeGraph
section



/-! A single graph over the entire truncated coefficient ring modulo the
output precision, before either old character is evaluated. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Patch.FiniteHecke
open Matrix Coefficients
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

variable {p : ℕ} [Fact p.Prime] {n j : ℕ}
    {S G κ ι K : Type u} [CommRing S] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (D : FiniteHecke p n j S G κ ι K)

/-- Forget the chosen output at finite level. Keep all variables at
precision n, including the old diagonal group. -/
def atPrecision : FiniteHecke p n j S G κ ι K :=
  { D with
    T := Coefficients.Cut D.B (p^n)
    rt := inferInstance
    g := Coefficients.mk D.B (p^n)
    output := by rw [← Nat.cast_pow,vanishes] }

abbrev evaluated : D.atPrecision.T →+* D.T := fromCut D.g D.output

/-- Evaluate the given action, preserving its original projection
matrices, without choosing a new graph. -/
def descendGraph (M : D.atPrecision.Matrices) : D.Matrices where
  action := D.evaluated.mapMatrix.comp M.action
  left := M.left
  right := M.right
  graph := by
    constructor
    · intro v t ht
      refine (congrArg D.evaluated.mapMatrix (M.graph.scalar v t ht)).trans ?_
      have h : D.evaluated.mapMatrix (1 : Matrix κ κ D.atPrecision.T) =
          (1 : Matrix κ κ D.T) := map_one _
      rw [← h]
      ext i l
      exact map_mul D.evaluated _ _
    · exact fun u v he ↦ congrArg D.evaluated.mapMatrix (M.graph.equal u v he)
    · exact fun i Z u v hu hv ↦ congrArg D.evaluated.mapMatrix (M.graph.mixed i Z u v hu hv)
  formula := by
    intro v
    exact congrArg D.evaluated.mapMatrix (M.formula v)
  fixed := M.fixed

theorem action_on_full_ring (M : D.atPrecision.Matrices) (y : JointRing D.B D.L) :
    (D.descendGraph M).action y = D.evaluated.mapMatrix (M.action y) := rfl

theorem full_after_evaluation {M : D.atPrecision.Matrices} (h : FullAction M) :
    FullAction (D.descendGraph M) := by
  obtain ⟨P⟩ := h.projection
  refine ⟨⟨⟨P.ζ,P.hc,P.Q,P.generators,P.comm,?_⟩⟩,inferInstance,inferInstance,?_,?_⟩
  · exact fun y z eq ↦ congrArg D.evaluated.mapMatrix (P.respect y z eq)
  · intro R _ u v he y
    rw [(D.descendGraph M).formula,← (D.descendGraph M).fixed]
    ext i l
    exact DFunLike.congr_fun he _
  intro f t b H r s k
  let H₀ : D.atPrecision.AtMark f t b := ⟨H.X,H.Z,H.i,H.piece,H.hx,H.hz,H.hb⟩
  exact congrArg D.evaluated.mapMatrix (h.formula H₀ r s k)

/-- One finite free module over B/p^n works for the entire joint algebra,
all marked places and all signed exponents, and its evaluation uses the
same projection at the actual output level. -/
theorem on_full_ring [Infinite K] (hn : 0 < n) :
    ∃ M : D.atPrecision.Matrices, FullAction M ∧ FullAction (D.descendGraph M) := by
  obtain ⟨M,hM⟩ := fullAction D.atPrecision hn
  exact ⟨M,hM,D.full_after_evaluation hM⟩

end BUFM.Patch.FiniteHecke

#print axioms BUFM.Patch.FiniteHecke.on_full_ring

end
end


-- PatchScopeSelection
section



/-! # The two trace systems from coefficients at full prime precision -/
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 520000
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 1160000
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ} [Nonempty ι]

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}

variable {l₀ : ℕ} {J₃ : Patch.FiniteHecke p n l₀ (N.WeightAlgebra X) D.Even κ ι K₂}
open Patch.FiniteHecke

variable [IsDomain O] [IsDiscreteValuationRing O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {F₀ : FixedAction N X κ}


/-- Both finite trace actions are evaluations of one graph over the
entire coefficient ring modulo the requested power of the prime. -/
def HeckeLevels.FullPrecision (Y : HeckeLevels π D S₀ d₂ I₂ F₀ K₂)
    (A : TraceInputs π D S₀ d₂ I₂ κ t₀ r₀ B₀) : Prop :=
  ∃ M : ∀ n, (Y.data n).atPrecision.Matrices, ∀ n,
    FullAction (M n) ∧
    A.T₂.act n = ((Y.pairs n).U.take ((Y.data n).descendGraph (M n)) (ι × ι)).act ∧
    A.T₃.act n = ((Y.pairs n).V.take ((Y.data n).descendGraph (M n)) (ι × ι)).act

theorem HeckeLevels.select_full_graphs [IsAlgClosed K₂] [Infinite K₂]
    (Y : HeckeLevels π D S₀ d₂ I₂ F₀ K₂) (hO : Coefficient p O)
    (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (he : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v) :
    ∃ A : TraceInputs π D S₀ d₂ I₂ κ t₀ r₀ B₀, Y.Selected A ∧ Y.FullPrecision A := by
  choose F hF using fun n ↦ on_full_ring (Y.data n) (Nat.succ_pos n)
  let M (n : ℕ) := (Y.data n).descendGraph (F n)
  let t (n : ℕ) := (Y.pairs n).U.take (M n) (ι × ι)
  let z (n : ℕ) := (Y.pairs n).V.take (M n) (ι × ι)
  have ht (n : ℕ) : AtLevel S₀ .trivial (d₂ n) (t n) :=
    (Y.pairs n).P.atLevel _ _ (Y.pairs n).trivial
  have hz (n : ℕ) : AtLevel S₀ .distinct (d₂ n) (z n) :=
    (Y.pairs n).P.atLevel _ _ (Y.pairs n).distinct
  have hfixed (n : ℕ) : F₀.matchesAt n (d₂ n) (t n) :=
    fun g ↦ (Y.pairs n).U.tests (M n) (Y.pairs n).f (Y.pairs n).f'
      (Y.pairs n).hf (Y.pairs n).comm g _ ((Y.pairs n).fixed g)
  let A : TraceInputs π D S₀ d₂ I₂ κ t₀ r₀ B₀ := {
    diagonal := Y.hd
    T₂ := Patch.Sample.system t Y.hc
    T₃ := Patch.Sample.system z Y.hc
    first := assemble Y.hc ht hO
    second := assemble Y.hc hz hO
    same := fun g ↦ Eventually.of_forall (fun n ↦
      (Y.pairs n).U.compare (M n) (Y.pairs n).V _ (Y.pairs n).same g)
    fixed := F₀.fixed Y.hc Y.hd h₀ he hfixed }
  exact ⟨A,⟨M,fun n ↦ ⟨(hF n).2,rfl,rfl⟩⟩,F,fun n ↦ ⟨(hF n).1,rfl,rfl⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes
end

#print axioms BUFM.Primes.Marking.Ambient.Projection.HeckeLevels.select_full_graphs


end


-- AnyFromSums
section



/-! # Reindexing the given sections by their geometric sums -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace BUFM.InverseBases
universe u

variable {A : Type u} [CommRing A]
    {R S : ℕ → Type u} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    {φ : ∀ i, R (i+1) →+* R i}

variable {M N : ℕ → Type u} [∀ i, AddCommGroup (M i)] [∀ j, AddCommGroup (N j)]
    [∀ i, Module (R i) (M i)] [∀ j, Module (S j) (N j)]
    {f : ∀ i, M (i+1) →ₛₗ[φ i] M i} {e : A ≃+* scalars φ}

open BUFM.Control.FixedDepth
theorem Over.from_sums (H : Over φ f e)
    (ψ : ∀ j, S (j+1) →+* S j) (β : ∀ j, A →+* S j)
    (u : ∀ j, sections φ f → N j)
    (P : ∀ j, (N (j+1) → N j) → Prop)
    (hβ : (∀ j a, ψ j (β (j+1) a) = β j a) ∧
      (∀ j, Function.Surjective (β j)) ∧
      (∀ i, ∃ j, RingHom.ker (β j) ≤ RingHom.ker ((atRing φ i).comp e.toRingHom)) ∧
      (∀ j, ∃ i, RingHom.ker ((atRing φ i).comp e.toRingHom) ≤ RingHom.ker (β j)))
    (hsum : ∃ G : ∀ j, N (j+1) →ₛₗ[ψ j] N j,
      (∀ j x, G j (u (j+1) x) = u j x) ∧
      (∀ j, P j (G j)) ∧ (∀ j, QuotientValue (W:=S (j+1)) (B:=S j) (M:=N (j+1)) (N:=N j) (α:=ψ j) (G j)))
    (hz : letI := Module.compHom (sections φ f) e.toRingHom
          ∃ z : ∀ j, sections φ f →ₛₗ[β j] N j,
           (∀ j x, z j x = u j x) ∧ (∀ j, QuotientValue (W:=A) (B:=S j) (M:=sections φ f) (N:=N j) (α:=β j) (z j))) :
    letI := Module.compHom (sections φ f) e.toRingHom
    ∃ ξ : A ≃+* scalars ψ, (∀ a j, (ξ a).1 j = β j a) ∧
      ∃ G : ∀ j, N (j+1) →ₛₗ[ψ j] N j,
       (∀ j, P j (G j)) ∧ (∀ j, QuotientValue (W:=S (j+1)) (B:=S j) (M:=N (j+1)) (N:=N j) (α:=ψ j) (G j)) ∧ Over ψ G ξ ∧
       (letI := Module.compHom (sections ψ G) ξ.toRingHom
        ∃ Φ : sections φ f ≃ₗ[A] sections ψ G, ∀ x j, (Φ x).1 j = u j x) := by
  obtain ⟨h₀,hs,h₁,h₂⟩ := hβ
  obtain ⟨G,t,hG,hG'⟩ := hsum
  letI := Module.compHom (sections φ f) e.toRingHom
  obtain ⟨z,eq,hz'⟩ := hz
  have he (j) (x : sections φ f) : G j (z (j+1) x) = z j x := by rw [eq,eq,t]
  have sur := fun j ↦ (hz' j).2.1
  have ker := fun j ↦ (hz' j).2.2.1
  exact ⟨cofinalPresentation e ψ β h₀ hs h₁ h₂,fun _ _ ↦ rfl,G,hG,hG',
    H.cofinal' ψ β h₀ hs h₁ h₂ G z he sur ker,
    H.cofinalSections ψ β h₀ hs h₁ h₂ G z he sur ker,fun x j ↦ eq j x⟩

end BUFM.InverseBases
end
#print axioms BUFM.InverseBases.Over.from_sums



end


-- AnyLowerTransport
section




/-! # A scalar quotient in the original source and target coordinates -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
noncomputable section
namespace BUFM.Control.FixedDepth
universe u

variable {A B P Q M N : Type u} [CommRing A] [CommRing B] {σ : A →+* B}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup M] [AddCommGroup N]
    [Module A P] [Module A M] [Module B Q] [Module B N]
    {f : M →ₛₗ[σ] N}

def down (E : P ≃ₗ[A] M) (F : Q ≃ₗ[B] N) (f : M →ₛₗ[σ] N) : P →ₛₗ[σ] Q where
  toFun x := F.symm (f (E x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' c x := by rw [map_smul,map_smulₛₗ,map_smul]

theorem down_apply (E : P ≃ₗ[A] M) (F : Q ≃ₗ[B] N) (f : M →ₛₗ[σ] N) (x : P) :
    F (down E F f x) = f (E x) := F.apply_symm_apply _

theorem QuotientValue.downstairs (h : QuotientValue f) (E : P ≃ₗ[A] M)
    (F : Q ≃ₗ[B] N) : QuotientValue (down E F f) := by
  obtain ⟨hσ,hf,ker,_,fin,free⟩ := h
  let g : M →ₛₗ[σ] Q := F.symm.toLinearMap.comp f
  have sur : Function.Surjective g := F.symm.surjective.comp hf
  have k : LinearMap.ker g = RingHom.ker σ • (⊤ : Submodule A M) := by
    rw [← ker]
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact map_eq_zero_iff F.symm F.symm.injective
  have s := InverseBases.specializationOfQuotient hσ sur k.le
  have e (x) : down E F f (E.symm x) = g x := by
    change F.symm (f (E (E.symm x))) = _
    rw [E.apply_symm_apply]
    rfl
  obtain ⟨hs,hsp,hk⟩ := InverseBases.Specialization.transfer E.symm e sur k s
  exact ⟨hσ,hs,hk,hsp,Module.Finite.of_surjective F.symm.toLinearMap F.symm.surjective,
    Module.Free.of_equiv F.symm⟩
end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.QuotientValue.downstairs

end


-- AnyLowerFibre
section


/-! # Summation at arbitrary lower triangular depths

The finite free coordinates can be taken at two unrelated sufficiently
deep levels. The formula descends to the original functions by pullback.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
namespace BUFM.Control.FixedDepth.Cut
open IsLocalRing MonoidAlgebra Adeles InverseBases
universe u

variable {A I O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {R : Representatives A I} (L : GoodLabels I O)
    {B C : Type u} [CommGroup B] [CommGroup C] [Finite B] [Finite C]
attribute [local instance] Cut.finKer

section
variable {G F X Y : Type u} [CommGroup G] [CommGroup F]
    [MulAction G X] [MulAction F Y] {u : G →* B} {v : F →* C}
    {T : Site R O G X} {T' : Site R O F Y} (c : B →* C)
    (U : Cut T u) (V : Cut T' v)

variable {X₀ Y₀ : Type u} [MulAction B X₀]
    {P : Level A X₀} {Q : Level A Y₀}
    {π : U.X → X₀} {τ : V.X → Y₀}
    {H : RawHecke I O (X₀ → O)} {K : RawHecke I O (Y₀ → O)}
    [Fintype X₀] [DecidableEq X₀] [Fintype Y₀] [DecidableEq Y₀]
    [Module (MonoidAlgebra O B) (Shallow.functions H L)]
    [Module (MonoidAlgebra O C) (Shallow.functions K L)]

theorem shallow_sum
    (f : U.site.M L →ₛₗ[mapDomainRingHom O c] V.site.M L)
    (hf : QuotientValue f) (hs : IsFibreSum L c U V f)
    (b : P.Compatible U.site.P π) (d : Q.Compatible V.site.P τ)
    (he : ∀ x : B, ∀ z, π (x • z) = x • π z)
    (E : Shallow.functions H L ≃ₗ[MonoidAlgebra O B] U.site.M L)
    (F : Shallow.functions K L ≃ₗ[MonoidAlgebra O C] V.site.M L)
    (hE : ∀ x, U.site.values L (E x) = pull O π x.val)
    (hF : ∀ x, V.site.values L (F x) = pull O τ x.val) :
    QuotientValue (down E F f) ∧
    ∀ x a, (down E F f x).val (Q.π a) =
      ∑ z : c.ker, x.val (z.val • P.π a) := by
  refine ⟨hf.downstairs E F,?_⟩
  intro x a
  have eq (y : Shallow.functions K L) :
      V.site.values L (F y) (V.site.P.π a) = y.val (Q.π a) := by
    rw [hF]
    exact congrArg y.val (d a)
  rw [← eq,down_apply,hs,hE]
  exact Finset.sum_congr rfl fun z _ ↦ congrArg x.val
    ((he z.val _).trans (congrArg (z.val • ·) (b a)))

end
end BUFM.Control.FixedDepth.Cut
end
#print axioms BUFM.Control.FixedDepth.Cut.shallow_sum

end
