import CoreBatch00565
import CoreBatch00581
import BUFM.MatrixAction
import Mathlib.LinearAlgebra.Isomorphisms
import CoreBatch00673
import BUFM.OperatorDimension
import CoreBatch00704
import Mathlib.RingTheory.TensorProduct.Basic
import CoreBatch10062


-- CommonLaurent
section


/-! # One polynomial for all realizations of a mixed coefficient -/
noncomputable section
namespace BUFM.Diagonal
open Polynomial Matrix RegularAction Jacquet
universe u
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {B R ι α Δ Λ J V : Type u} [CommRing B] [CommRing R] [CommRing Λ]
    [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι] [Fintype Δ]
    [DecidableEq Δ] [CommGroup Δ] [CommRing V] [Algebra B V] [Algebra B R]
    {m N : ℕ} [NeZero m]

/-- The polynomial represents the Laurent coefficient in all test
algebras. The only denominator is a power of the determinant. -/
def LaurentFormula (α : Type u) [Fintype α] (v : Fin N → B)
    (a : ℤ) (t k : ℕ) (P : MvPolynomial (Fin (Fintype.card α)) B) : Prop :=
      ∀ (R : Type u) [CommRing R] [Algebra B R] (x : α → Rˣ),
      (∏ i, (X - C (value v (x i : R) ^ t * ((x i ^ a : Rˣ) : R)))).coeff k =
        (((∏ i, x i)⁻¹ : Rˣ) : R) ^ (-a).toNat *
          MvPolynomial.aeval (signedAt (fun i ↦ (x i : R))) P

def commonPolynomial (α : Type u) [Fintype α] (v : Fin N → B) (a : ℤ) (t k : ℕ) :
    MvPolynomial (Fin (Fintype.card α)) B :=
  (show ∃ P, LaurentFormula α v a t k P from elementary_laurent α v a t k).choose

theorem commonPolynomial_formula (α : Type u) [Fintype α] (v : Fin N → B)
    (a : ℤ) (t k : ℕ) : LaurentFormula α v a t k (commonPolynomial α v a t k) :=
  (show ∃ P, LaurentFormula α v a t k P from elementary_laurent α v a t k).choose_spec

theorem graph_word_of_formula (α : Type u) [Fintype α] (m : ℕ) [NeZero m]
    (v : Fin N → B) (a b : ℤ) (k : ℕ)
    (P : MvPolynomial (Fin (Fintype.card α)) B)
    (hP : LaurentFormula α v a (b % (m : ℤ)).toNat k P) :
    ∀ (δ u : Δ →* Mat Δ ι B) (hc : ∀ g h, Commute (u g) (δ h))
      (Q : RegularAction.Quotient (twist δ u hc))
      (τ : Matrix J J Λ →+* Mat Δ ι B) (φ : R →+* Mat Δ ι B)
      (f : V →+* Mat Δ ι B)
      (D U : α → Matrix J J Λ) (_ : ∀ i, IsUnit (D i)) (_ : ∀ i, IsUnit (U i))
      (d : α → Δ) (_ : ∀ i, d i ^ m = 1) (_ : ∀ i, τ (D i) = δ (d i))
      (x : α → Rˣ) (_ : ∀ i, τ (U i) = φ (x i))
      (_ : ∀ i, u (d i) = φ (value v (x i : R)))
      (_ : ∀ i g, Commute (δ g) (φ (x i))) (_ : ∀ i g, Commute (u g) (φ (x i)))
      (_ : ∀ z, f (algebraMap B V z) = φ (algebraMap B R z))
      (e : V) (c : ℕ → V)
      (_ : e * ((-1 : V) ^ Fintype.card α * c 0) = 1)
      (_ : ∀ n, f (c n) = τ ((orderedPoly U Finset.univ.toList).map (fun p ↦ p.coeff n))),
    Q.π * τ ((orderedPoly (fun i ↦ ipow (D i) b * ipow (U i) a)
      Finset.univ.toList).map (fun p ↦ p.coeff k)) =
    Q.π * f (elementary_word α e c a P) := by
  unfold LaurentFormula at hP
  intro δ u hc Q τ φ f D U hD hU d hd hδ x hx hy h₁ h₂ h e c he hC
  have h' (n : ℕ) : f (c n) = φ ((∏ i, (X - C (x i : R))).coeff n) :=
    (hC n).trans (regular_coeff τ φ U (fun i ↦ (x i : R)) hx n)
  rw [graph_coefficients δ u hc Q τ φ D U hD hU d hd hδ x hx v hy h₁ h₂,
    hP R x,word_image f φ h e c x he h']

end BUFM.Diagonal

end


end


-- GraphByFormula
section



/-! # The same Laurent formula on every compatible graph module -/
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

/-- Any polynomial giving the required universal identity works on the
graph. In particular the polynomial can be fixed before the constituent,
the projection and the integral lattices are chosen. -/
theorem GraphProjection.by_formula [Finite B]
    {H : PolynomialData q δ w a φ x b} (D : GraphMatrices H s g)
    (π : GraphProjection D) (hφ : Function.Injective φ)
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
  let z (l : ι₀) := (translate_inside φ hφ τ (hX l) (hx l)).unit
  have hz (l : ι₀) : (z l : C) = x (i l) :=
    (translate_inside φ hφ τ (hX l) (hx l)).unit_spec
  have hy (l : ι₀) : π.ζ (generator _ (i l)) = φ (value v (z l : C)) := by
    rw [π.generators,hb,hz]
  have h₀ (b₀ : B) :
      JointRing.act a (algebraMap B (JointRing B L) b₀) = φ (algebraMap B C b₀) :=
    (JointRing.on_left a b₀).trans (H.base b₀).symm
  have hi : JointRing.right B ((-1 : L) ^ Fintype.card ι₀ * c f₀⁻¹ 0) *
      ((-1 : JointRing B L) ^ Fintype.card ι₀ * JointRing.right B (c f₀ 0)) = 1 := by
    simpa only [_root_.map_mul,map_pow,map_neg,map_one] using
      congrArg (JointRing.right B) (inverse_frobenius E₀ f₀)
  have hP := graph_word_of_formula (Δ := GroupOf α (p^(2*j))) (ι := ι) (J := J₀)
    (Λ := Λ) (R := C) (V := JointRing B L) ι₀ (p^(2*j)) v r₁ r₂ k P form
  refine π.respect _ _ ?_
  rw [JointRing.on_right,ha,F.integer_polynomial E₀ he]
  apply hP δ π.ζ π.hc π.Q τ φ (JointRing.act a) D₀ X₀ hD hX
    (fun l ↦ generator _ (i l)) (fun _ ↦ exponent_torus _) hd z
    (fun l ↦ by rw [hz,hx]) hy (fun l d ↦ by rw [hz];exact H.comm _ _)
    (fun l d ↦ by rw [hz];exact π.comm _ _) h₀ _ _ hi
  intro n
  rw [JointRing.on_right,ha,frobenius_polynomial F E₀ he]

end BUFM.Patch


end
end


-- ExactGraph
section


/-! # The full graph with its specialization and every mixed coefficient -/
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

/-- Specialization on every element of the joint algebra. -/
theorem GraphMatrices.specialization {H : PolynomialData q δ w a φ x b}
    (D : GraphMatrices H s g) (z : T →+* A) (hz : z.comp g = q) (u : JointRing B L) :
    z.mapMatrix (D.action u) = s.L * augment q (JointRing.act a u) * s.P := by
  rw [D.formula,← D.fixed]
  ext i j
  exact DFunLike.congr_fun hz _

/-- The graph and its projection are chosen before the lattice, the
place, the word, the two exponents, and the coefficient index. Only the
elementary polynomial and a power of the reciprocal determinant occur. -/
theorem full_graph_with_formula [Fact p.Prime] [Finite B]
    [Module (ZMod (p^j)) B] [Module.Free (ZMod (p^j)) B]
    (hn : 0 < n) (hs : n + (n-1)*padicValNat p (Fintype.card W) ≤ j)
    (hB : (p:B)^j = 0) (hq : Function.Surjective q) (hl : RingHom.ker q ^ n = ⊥)
    (hg : (p:T)^n = 0) (H : PolynomialData q δ w a φ x b)
    (s : SplitImage (augment q (Weyl.norm w)) κ) (g : B →+* T) :
    ∃ D : GraphMatrices H s g, Nonempty (GraphProjection D) ∧
      Module.Free T (κ → T) ∧ Module.Finite T (κ → T) ∧
      (∀ (z : T →+* A), z.comp g = q → ∀ u : JointRing B L,
        z.mapMatrix (D.action u) = s.L * augment q (JointRing.act a u) * s.P) ∧
      ∀ {G ι₀ Λ K J₀ E : Type u} [Group G] [Fintype ι₀] [DecidableEq ι₀]
        [CommRing Λ] [Field K] [Infinite K] [Fintype J₀] [DecidableEq J₀]
        {q₀ : E → L →+* K} {r : E → G →* Matrix ι₀ ι₀ K} {c : G → ℕ → L}
        {Y : E → Type u} [∀ e, Fintype (Y e)] [∀ e, DecidableEq (Y e)]
        {P₀ : ∀ e, Matrix (Y e) J₀ K} {w₀ : E → Λ →+* K}
        {a₀ : L →+* Matrix J₀ J₀ Λ} {X₀ D₀ : ι₀ → Matrix J₀ J₀ Λ}
        {f₀ t₀ : G} (hφ : Function.Injective φ)
        (F : Lattice a₀ q₀ w₀ P₀) (E₀ : EigenValues q₀ r c)
        (he : ∀ e, LocalPiece (w₀ e) (P₀ e) X₀ D₀ (r e) f₀ t₀)
        (i : ι₀ → α) (τ : Matrix J₀ J₀ Λ →+* Mat (GroupOf α (p^(2*j))) ι B)
        (ha : ∀ y, a y = τ (a₀ y)) (hx : ∀ l, τ (X₀ l) = φ (x (i l)))
        (hd : ∀ l, τ (D₀ l) = δ (generator _ (i l)))
        (v : Fin N → B) (hb : ∀ k, b (i k) = v) (r₁ r₂ : ℤ) (k : ℕ),
        let P := commonPolynomial ι₀ v r₁ (r₂ % ((p^(2*j) : ℕ) : ℤ)).toNat k
        LaurentFormula ι₀ v r₁ (r₂ % ((p^(2*j) : ℕ) : ℤ)).toNat k P ∧
        D.action (JointRing.right B (c (f₀^r₁*t₀^r₂) k)) =
          D.action (elementary_word ι₀
            (JointRing.right B ((-1 : L) ^ Fintype.card ι₀ * c f₀⁻¹ 0))
            (fun n ↦ JointRing.right B (c f₀ n)) r₁ P) := by
  obtain ⟨D,⟨π⟩⟩ := full_graph hn hs hB hq hl hg H s g
  refine ⟨D,⟨π⟩,inferInstance,inferInstance,D.specialization,?_⟩
  intro G ι₀ Λ K J₀ E _ _ _ _ _ _ _ _ q₀ r c Y _ _ P₀ w₀ a₀ X₀ D₀ f₀ t₀
  intro hφ F E₀ he i τ ha hx hd v hb r₁ r₂ k
  have form := commonPolynomial_formula ι₀ v r₁ (r₂ % ((p^(2*j) : ℕ) : ℤ)).toNat k
  exact ⟨form,GraphProjection.by_formula D π hφ F E₀ he i τ ha hx hd v hb r₁ r₂ k _ form⟩

end BUFM.Patch
end

#print axioms BUFM.Patch.full_graph_with_formula


end


-- OperatorReduction
section



/-! # The two representations modulo the coefficient parameter

Reduction is the quotient as a module over the acting ring. Reducing
the coordinates gives an equivariant isomorphism with the column
space with the reduced action. We use that isomorphism to compare
supports, without identifying the two characteristic zero actions.
-/
noncomputable section
namespace BUFM.Patch.Columns
open Matrix
open scoped Pointwise
universe u
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {V S R κ : Type u} [CommRing S] [CommRing V] [Algebra S V] [CommRing R]
    [Fintype κ] [DecidableEq κ]
    {a a' : V →+* Matrix κ κ S} {π : S}

/-- The column type remembers the action, so both module structures can
occur in the same linear equivalence. -/
def Space {A : Type u} [CommRing A] (_ : V →+* Matrix κ κ A) := κ → A

instance group {A : Type u} [CommRing A] (f : V →+* Matrix κ κ A) :
    AddCommGroup (Space f) := inferInstanceAs (AddCommGroup (κ → A))

instance action {A : Type u} [CommRing A] (f : V →+* Matrix κ κ A) :
    Module V (Space f) := matrixModule f

theorem finite (ha : OverBase a) : Module.Finite V (Space a) := by
  letI := matrixModule a
  letI := IsScalarTower.of_algebraMap_smul (overBase_smul a ha)
  exact Module.Finite.of_restrictScalars_finite S V (κ → S)

theorem annihilator (a : V →+* Matrix κ κ S) :
    Module.annihilator V (Space a) = RingHom.ker a := ann_matrix a

variable {b : V →+* Matrix κ κ (S ⧸ Ideal.span {π})}

/-- Reduction of the entries, with an identified residual action. -/
def coordinates (h : ∀ x, proj (Ideal.span {π}) (a x) = b x) :
    Space a →ₗ[V] Space b where
  toFun v := (Ideal.Quotient.mk (Ideal.span {π})) ∘ (show κ → S from v)
  map_add' v w := funext fun i ↦ map_add _ ((show κ → S from v) i) ((show κ → S from w) i)
  map_smul' x v := by
    change (Ideal.Quotient.mk _) ∘ (a x *ᵥ v) =
      b x *ᵥ ((Ideal.Quotient.mk _) ∘ v)
    rw [← h x]
    exact funext (RingHom.map_mulVec _ _ _)

theorem coordinates_onto (h : ∀ x, proj (Ideal.span {π}) (a x) = b x) :
    Function.Surjective (coordinates h) := by
  intro v
  change κ → S ⧸ Ideal.span {π} at v
  choose z hz using fun i ↦ Ideal.Quotient.mk_surjective (v i)
  exact ⟨z,funext hz⟩

theorem coordinates_kernel (ha : OverBase a)
    (h : ∀ x, proj (Ideal.span {π}) (a x) = b x) :
    (Ideal.span {algebraMap S V π} • ⊤ : Submodule V (Space a)) =
      LinearMap.ker (coordinates h) := by
  ext v
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
    LinearMap.mem_ker]
  simp only [Submodule.mem_top, true_and]
  constructor
  · rintro ⟨w,rfl⟩
    rw [map_smul]
    change b (algebraMap S V π) *ᵥ _ = (0 : κ → S ⧸ Ideal.span {π})
    rw [← h,ha]
    have hz : proj (Ideal.span {π}) (π • (1 : Matrix κ κ S)) = 0 := by
      apply (proj_eq_zero_iff _ _).mpr
      intro z
      exact ⟨z,by rw [smul_mulVec_assoc,one_mulVec]⟩
    rw [hz,zero_mulVec]
  intro hv
  have hd (i : κ) : π ∣ (show κ → S from v) i :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (congrFun (show ((Ideal.Quotient.mk (Ideal.span {π})) ∘ (show κ → S from v)) =
        (0 : κ → S ⧸ Ideal.span {π}) from hv) i))
  choose z hz using hd
  refine ⟨z,?_⟩
  change a (algebraMap S V π) *ᵥ z = v
  rw [ha,smul_mulVec_assoc,one_mulVec]
  exact funext fun i ↦ (hz i).symm

def identify (ha : OverBase a)
    (h : ∀ x, proj (Ideal.span {π}) (a x) = b x) :
    reduction (algebraMap S V π) (Space a) ≃ₗ[V] Space b :=
  (Submodule.quotEquivOfEq _ _ (coordinates_kernel ha h)).trans
    (LinearMap.quotKerEquivOfSurjective _ (coordinates_onto h))

def isomorphism (ha : OverBase a) (ha' : OverBase a')
    (h : ∀ x, proj (Ideal.span {π}) (a x) = proj (Ideal.span {π}) (a' x)) :
    reduction (algebraMap S V π) (Space a) ≃ₗ[V] reduction (algebraMap S V π) (Space a') :=
  (identify (b := (proj (Ideal.span {π})).comp a') ha h).trans
    (identify (b := (proj (Ideal.span {π})).comp a') ha' (fun _ ↦ rfl)).symm

theorem fibres (ha : OverBase a) (ha' : OverBase a')
    (e : reduction (algebraMap S V π) (Space a) ≃ₗ[V] reduction (algebraMap S V π) (Space a'))
    (j : V →+* R) (P : Ideal R) (hp : P.IsPrime) (hq : j (algebraMap S V π) ∈ P) :
    Ideal.map j (RingHom.ker a) ≤ P ↔ Ideal.map j (RingHom.ker a') ≤ P := by
  haveI := finite ha
  haveI := finite ha'
  rw [← annihilator a, ← annihilator a']
  exact equal_special_support j e P hp hq

end BUFM.Patch.Columns
end

#print axioms BUFM.Patch.Columns.isomorphism
#print axioms BUFM.Patch.Columns.fibres


end


-- QuotientOperators
section




/-! # Finiteness, torsion freeness and the two reductions -/
noncomputable section
namespace BUFM.Patch.System
open IsLocalRing MvPolynomial Filter Topology
universe u
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 550000
variable {G S κ R : Type u} [CommRing S] [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {T T' : System (MvPolynomial G S) κ I}

/-- The finite free module with its compatible action, and the algebra
defined as the polynomial ring modulo the kernel of this action. -/
structure Operators (T : System (MvPolynomial G S) κ I) : Prop where
  nonzero : Nontrivial (κ → S)
  finite : Module.Finite S (κ → S)
  free : Module.Free S (κ → S)
  scalars : OverBase T.op
  bounded : Module.Finite S (MvPolynomial G S ⧸ RingHom.ker T.op)
  torsion_free : NoZeroSMulDivisors S (MvPolynomial G S ⧸ RingHom.ker T.op)

theorem operators [IsDomain S] [Nonempty κ] (T : System (MvPolynomial G S) κ I) :
    Operators T := by
  refine ⟨inferInstance,inferInstance,inferInstance,T.over_base,T.finite_op,⟨?_⟩⟩
  intro c x h
  refine or_iff_not_imp_left.mpr fun hc ↦ ?_
  apply mem_nonZeroDivisors_iff.mp (operator_regular _ T.over_base hc)
  rw [mul_comm, ← Algebra.smul_def]
  exact h

abbrev reduced (T : System (MvPolynomial G S) κ I) (π : S) :=
  BUFM.reduction (C π : MvPolynomial G S) (Columns.Space T.op)

/-- At each target element we only need matching traces along some
convergent sequence of elements. These sequences can depend on the
target. The finite levels need not agree on the whole algebra. -/
def Approximating {G : Type u} [TopologicalSpace G] (L : Ideal S)
    (T T' : System (MvPolynomial G S) κ I) : Prop :=
  ∀ g : G, ∃ x : ℕ → G, Tendsto x atTop (𝓝 g) ∧
    ∀ᶠ l in atTop, descend (show I l ≤ I l ⊔ L from le_sup_left) (T.act l (X (x l))) =
      descend (show I l ≤ I l ⊔ L from le_sup_left) (T'.act l (X (x l)))

theorem approximating_of_congruent [TopologicalSpace G] {L : Ideal S}
    (h : Congruent L T.act T'.act) : Approximating L T T' :=
  fun g ↦ ⟨fun _ ↦ g,tendsto_const_nhds,h (X g)⟩

theorem JointLimit.agree [TopologicalSpace G] [Group G] {L : Ideal S} {a : ℕ → ℕ}
    (H : JointLimit T T' a) (h : Approximating L T T') :
    ∀ f, proj L (T.op f) = proj L (T'.op f) := by
  have he : (proj L).comp T.op = (proj L).comp T'.op := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change proj L (T.op (algebraMap S (MvPolynomial G S) c)) =
        proj L (T'.op (algebraMap S (MvPolynomial G S) c))
      rw [T.over_base,T'.over_base]
    intro g
    obtain ⟨x,hx,hm⟩ := h g
    change proj L (T.op (X g)) = proj L (T'.op (X g))
    ext i j
    apply Ideal.Quotient.eq.mpr
    apply ideal_closed L
    intro k
    have ht := H.grows.tendsto_atTop
    obtain ⟨l,⟨u,he,hf⟩,hc⟩ :=
      ((H.moving g (x ∘ a) (hx.comp ht) k).and (ht.eventually hm)).exists
    obtain ⟨A,hA⟩ := proj_surjective (I (a l)) (T.act (a l) (X (x (a l))))
    obtain ⟨B,hB⟩ := proj_surjective (I (a l)) (T'.act (a l) (X (x (a l))))
    simp only [Function.comp_apply] at he hf
    rw [← hA,descend_proj] at he
    rw [← hB,descend_proj] at hf
    rw [← hA,← hB,descend_proj,descend_proj] at hc
    have eq : proj (maximalIdeal S ^ k ⊔ L) (T.op (X g)) =
        proj (maximalIdeal S ^ k ⊔ L) (T'.op (X g)) :=
      (proj_eq_of_le le_sup_left he.symm).trans
        ((proj_eq_of_le (sup_le_sup_right u L) hc).trans (proj_eq_of_le le_sup_left hf))
    exact Ideal.Quotient.eq.mp (Matrix.ext_iff.mpr eq i j)
  exact fun f ↦ DFunLike.congr_fun he f

def JointLimit.equivalence [TopologicalSpace G] [Group G] {a : ℕ → ℕ}
    (H : JointLimit T T' a) (π : S) (h : Approximating (Ideal.span {π}) T T') :
    T.reduced π ≃ₗ[MvPolynomial G S] T'.reduced π :=
  Columns.isomorphism (π := π) T.over_base T'.over_base (H.agree h)

/-- An isomorphism of the actual reduced modules suffices for equality
of supports at each prime of the special fibre. -/
theorem same_fibre [CommRing R] {π : S}
    (e : T.reduced π ≃ₗ[MvPolynomial G S] T'.reduced π)
    (j : MvPolynomial G S →+* R) (P : Ideal R) (hp : P.IsPrime) (hq : j (C π) ∈ P) :
    T.support j ≤ P ↔ T'.support j ≤ P :=
  Columns.fibres (π := π) T.over_base T'.over_base e j P hp hq

end BUFM.Patch.System
end
#print axioms BUFM.Patch.System.operators
#print axioms BUFM.Patch.System.JointLimit.equivalence
#print axioms BUFM.Patch.System.same_fibre


end


-- PositiveActions
section



/-! # The first point and the special fibre after fixing the first frame -/
noncomputable section
namespace BUFM.Patch.FirstFrame
open MvPolynomial IsLocalRing
universe u
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 500000

variable {G J S κ R O : Type u} [CommRing R] [CommRing S]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {T T' : System (MvPolynomial (G ⊕ J) S) κ I}
    {j : MvPolynomial (G ⊕ J) S →+* R}

/-- The first point, in both the large ring and the quotient. The
specialization to the quotient need not be flat. -/
structure Initial [CommRing O] (T : System (MvPolynomial (G ⊕ J) S) κ I)
    (j : MvPolynomial (G ⊕ J) S →+* R) (u : R →+* O) : Prop where
  frame : entries j ≤ RingHom.ker u
  point : ∃ f : cutRing j →+* O, f.comp (cutMap j) = u ∧
    T.tracesOnly.support (positiveMap j) ≤ RingHom.ker f
  ambient : pulled T j ≤ RingHom.ker u

/-- Obtain both the frame condition and the trace condition directly
from the same nonzero vector in the module at the first point. -/
theorem first [CommRing O] [IsDomain O] {K : Ideal O} [IsHausdorff K O]
    {σ : S →+* O} {u : R →+* O}
    (hσ : maximalIdeal S ≤ Ideal.comap σ K)
    (hf : ∀ z, T.op (X (.inr z)) = 0)
    {A : MvPolynomial (G ⊕ J) S → Matrix κ κ O}
    (h : Specializes σ K T.act A)
    (v : κ → O) (hv : v ≠ 0) (he : ∀ x, (A x).mulVec v = u (j x) • v) :
    Initial T j u := by
  have hf' : entries j ≤ RingHom.ker u := by
    apply Ideal.span_le.mpr
    rintro _ ⟨z,rfl⟩
    have hz := he (X (.inr z))
    rw [← specialize_action hσ T.matches_op h,hf,map_zero,Matrix.zero_mulVec] at hz
    exact RingHom.mem_ker.mpr ((smul_eq_zero.mp hz.symm).resolve_right hv)
  let f := Ideal.Quotient.lift (entries j) u hf'
  have hh : Specializes σ K T.tracesOnly.act (A ∘ words S G J) :=
    fun x ↦ h (words S G J x)
  have ht : T.tracesOnly.support (positiveMap j) ≤ RingHom.ker f := by
    apply Ideal.map_le_iff_le_comap.mpr
    rw [RingHom.comap_ker]
    exact initial_point hσ T.tracesOnly.matches_op hh (f.comp (positiveMap j))
      v hv (fun x ↦ he (words S G J x))
  refine ⟨hf',⟨f,rfl,ht⟩,?_⟩
  exact Ideal.comap_mono ht

/-- Equality of the closed subsets in the special fibre of the actual
quotient ring, expressed by testing every prime of that fibre. -/
def SameFibre (T T' : System (MvPolynomial (G ⊕ J) S) κ I)
    (j : MvPolynomial (G ⊕ J) S →+* R) (π : S) : Prop :=
  ∀ P : Ideal (cutRing j), P.IsPrime → positiveMap j (C π) ∈ P →
    (T.tracesOnly.support (positiveMap j) ≤ P ↔ T'.tracesOnly.support (positiveMap j) ≤ P)

theorem same {π : S} (e : T.tracesOnly.reduced π ≃ₗ[MvPolynomial G S]
    T'.tracesOnly.reduced π) : SameFibre T T' j π :=
  System.same_fibre (T:=T.tracesOnly) (T':=T'.tracesOnly) e (positiveMap j)

variable [TopologicalSpace G] [Group G] [CommRing O]

/-- All clauses on the same two linear actions over the same weight ring. -/
structure TwoActions (T T' : System (MvPolynomial (G ⊕ J) S) κ I)
    (j : MvPolynomial (G ⊕ J) S →+* R) (π : S) (u : R →+* O) : Prop where
  left : T.tracesOnly.Operators
  right : T'.tracesOnly.Operators
  cont : T.tracesOnly.ContinuousTraces
  cont' : T'.tracesOnly.ContinuousTraces
  common : ∃ a, System.JointLimit T.tracesOnly T'.tracesOnly a
  equiv : Nonempty (T.tracesOnly.reduced π ≃ₗ[MvPolynomial G S] T'.tracesOnly.reduced π)
  special : SameFibre T T' j π
  start : Initial T j u

variable [IsDomain S] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {I₀ : Type u} [Finite I₀] {s : I₀ → G} {n : ℕ} {π : S} {u : R →+* O}

theorem assemble [Nonempty κ] (RB : RestrictedBurnside.{u}) (hs : Marked.Generates s)
    (h : T.tracesOnly.Traces X n) (h' : T'.tracesOnly.Traces X n)
    (hc : System.Approximating (Ideal.span {π}) T.tracesOnly T'.tracesOnly)
    (h₀ : Initial T j u) : TwoActions T T' j π u := by
  obtain ⟨a,ha⟩ := h.polynomials RB hs h'
  let e := ha.equivalence π hc
  exact ⟨T.tracesOnly.operators,T'.tracesOnly.operators,h.adic RB hs,h'.adic RB hs,
    ⟨a,ha⟩,⟨e⟩,same (π:=π) (T:=T) (T':=T') e,h₀⟩

end BUFM.Patch.FirstFrame
end

#print axioms BUFM.Patch.FirstFrame.first
#print axioms BUFM.Patch.FirstFrame.same

#print axioms BUFM.Patch.FirstFrame.assemble


end


-- LimitLayers
section



/-! # The two limiting actions on the actual Taylor--Wiles layers -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 1550000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π) (hc : Coefficient p (Space N X))
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    {C₀ C₁ : V.Label → Ideal (Space N X)} {Cχ : Ideal (Space N X)}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)


open Patch.FirstFrame


include RB hc

/-- Proposition 15.1. The finite systems are precisely those in the
two layers. Approximation along a converging sequence for each positive
element suffices. -/
theorem two_actions
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.System.Approximating (Ideal.span {weightC N X π})
      T₂.tracesOnly T₃.tracesOnly)
    (start : FirstVector M T₂ u') :
    TwoActions T₂ T₃ (read M) (weightC N X π) u' := by
  haveI : IsDomain (N.WeightAlgebra X) := NoZeroDivisors.to_isDomain _
  haveI := Coefficient.residue hc
  haveI := toward_finite W.base
  haveI : Finite (ResidueField O) := Finite.of_injective _
    (ResidueField.map W.base).injective
  haveI := toward_finite (u'.comp M.hom)
  have hσ : maximalIdeal _ ≤ Ideal.comap (u'.comp M.hom) (maximalIdeal O) :=
    Ideal.map_le_iff_le_comap.mp (Curves.map_local _)
  haveI : Nonempty κ := by
    by_contra he
    exact start.ne (funext (fun i ↦ (he ⟨i⟩).elim))
  have h₀ := Patch.FirstFrame.first (T:=T₂) (j:=read M) (u:=u') hσ ht.levels.anchor
    start.special start.v start.ne start.eigen
  letI : Fintype N.letters := Fintype.ofFinite _
  let τ := Point.tags.comp D.M.raw.t
  have he (x) : (D.M.raw.t x).tag = τ x := rfl
  have heven := Patch.sign_lc he D.M.raw.adic
  haveI : CompactSpace D.Even := Patch.compact_even he D.M.raw.adic
  obtain ⟨J₀,hJ,v,hv⟩ := Patch.finite_even (u := N.words.B.w) D.M.dense heven
  exact Patch.FirstFrame.assemble (T:=T₂) (T':=T₃) (s:=v) RB hv (T₂.words_traces (ht.H.traces ht.levels.lc))
    (T₃.words_traces (hz.H.traces hz.levels.lc)) cong h₀

/-- In particular, the finite-level relation entering the global
comparison implies all clauses with a single sequence. -/
theorem two_actions_from_levels
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.Congruent (Ideal.span {weightC N X π}) T₂.act T₃.act)
    (start : FirstVector M T₂ u') :
    TwoActions T₂ T₃ (read M) (weightC N X π) u' :=
  two_actions RB hc M ht hz
    (Patch.System.approximating_of_congruent (T:=T₂.tracesOnly) (T':=T₃.tracesOnly)
      (fun x ↦ cong (Patch.FirstFrame.words _ _ _ x))) start

end Projection
end Ambient
end Marking
end BUFM.Primes
end

#print axioms BUFM.Primes.Marking.Ambient.Projection.two_actions
#print axioms BUFM.Primes.Marking.Ambient.Projection.two_actions_from_levels

end


-- SpecialFibreComparison
section


/-! # Using equality on the normalized special fibre -/

noncomputable section
namespace BUFM.Patch.FirstFrame
open IsLocalRing MvPolynomial
universe u
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 540000

variable {G J S κ R : Type u} [CommRing R] [CommRing S]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {T T' : System (MvPolynomial (G ⊕ J) S) κ I}
    {j : MvPolynomial (G ⊕ J) S →+* R}


variable {Ω : Ideal R → Prop} {Z : Ideal R} {d : ℕ}

theorem SameFibre.upstairs {π : S} (h : SameFibre T T' j π)
    (P : Ideal R) (hp : P.IsPrime) (hπ : j (C π) ∈ P) :
    pulled T j ≤ P ↔ pulled T' j ≤ P := by
  let q := cutMap j
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  by_cases hE : entries j ≤ P
  · have hk : RingHom.ker q ≤ P := by
      rw [show RingHom.ker q = entries j from Ideal.mk_ker]
      exact hE
    have he : (P.map q).comap q = P := by
      rw [Ideal.comap_map_of_surjective' q hq,sup_eq_left.mpr hk]
    have hP : (P.map q).IsPrime := Ideal.map_isPrime_of_surjective hq hk
    have heval : positiveMap j (C π) ∈ P.map q := by
      rw [positive_C]
      exact Ideal.mem_map_of_mem q hπ
    have e := h (P.map q) hP heval
    rw [← Ideal.comap_le_comap_iff_of_surjective q hq,
      ← Ideal.comap_le_comap_iff_of_surjective q hq
        (T'.tracesOnly.support (positiveMap j)), he] at e
    exact e
  rw [pulled_eq,pulled_eq,sup_le_iff,sup_le_iff]
  simp only [hE, and_false]

/-- Both visits to the special fibre use this equality. There is
no open-locus condition on the final point. -/
theorem SameFibre.propagate {L : Type u} {i₀ : L} {Z₁ Zχ W₀ W₁ : Ideal R}
    {C₁ C₀ : L → Ideal R} {Cχ : Ideal R} (π : S)
    (hπ : SameFibre T T' j π)
    (geom : Comparison i₀ Z₁ Zχ W₀ W₁ C₁ C₀ Cχ (j (C π)) Ω d)
    (ht : ComparisonOnCut T j Z₁ Ω d) (hz : ComparisonOnCut T' j Zχ Ω d)
    (initial : W₀.IsPrime) (aut : pulled T j ≤ W₀) :
    T.tracesOnly.support (j.comp (words S G J)) ≤ W₁ := by
  have h : pulled T j ≤ W₁ := by
    apply transfer_support i₀ C₀ geom.up ht.pure hz.pure geom.z₁ geom.zχ ht.inc hz.inc
      hπ.upstairs geom.special initial geom.initial aut _ _ geom.path₁
    · intro P hp hw
      obtain ⟨i,rfl⟩ := geom.path₀ P hp hw
      exact ⟨i,geom.contained₁ i⟩
    · intro i P hp hc
      rw [geom.uniqueχ i P hp hc]
      exact geom.containedχ
  rw [pulled_eq] at h
  exact le_sup_left.trans h

end BUFM.Patch.FirstFrame
end

#print axioms BUFM.Patch.FirstFrame.SameFibre.propagate


end


-- LimitTerminal
section



/-! # Conclusion from the special fibre and the initial point in the limiting modules -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 1550000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π) (hc : Coefficient p (Space N X))
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    {C₀ C₁ : V.Label → Ideal (Space N X)} {Cχ : Ideal (Space N X)}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)


open Patch.FirstFrame

include CA CF RB hp hc

theorem finite_using_limits
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (moduleData : TwoActions T₂ T₃ (read M) (weightC N X π) u')
    (s : ι → Ξ) (last : LastBlock M u₁ s)
    (geom : Comparison V.first (Δ₀.image V.left) (Δ₀.single V.right)
      (RingHom.ker u') (RingHom.ker u₁) C₀ C₁ Cχ (W.base π) W.omega
      (N.weightDim X + N.frameDim)) :
    (Set.range (W.evalRep u₁)).Finite := by
  obtain ⟨left,right⟩ := normalized_supports CA CF RB hp hc M Δ₀ hd ht hz geom.z₁ geom.zχ
  have he : read M (MvPolynomial.C (weightC N X π)) = W.base π :=
    DFunLike.congr_fun (read_coords M).coeff π
  rw [← he] at geom
  have ys := SameFibre.propagate (weightC N X π) moduleData.special geom left right
    (RingHom.ker_isPrime u') moduleData.start.ambient
  refine finite_from_positive (j := read M) (T := T₂) u₁ M.hom (read_base M)
    last.base ys (W.evalRep u₁) ?_ s last.block last.col
  intro g
  exact (congrArg u₁ ((read_coords M).trace g)).trans (AddMonoidHom.map_trace u₁ (W.rep g))

theorem finite_along_sequences
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.System.Approximating (Ideal.span {weightC N X π}) T₂.tracesOnly T₃.tracesOnly)
    (first : FirstVector M T₂ u') (s : ι → Ξ) (last : LastBlock M u₁ s)
    (geom : Comparison V.first (Δ₀.image V.left) (Δ₀.single V.right)
      (RingHom.ker u') (RingHom.ker u₁) C₀ C₁ Cχ (W.base π) W.omega
      (N.weightDim X + N.frameDim)) :
    (Set.range (W.evalRep u₁)).Finite := by
  exact finite_using_limits CA CF RB hp hc M Δ₀ hd ht hz
    (two_actions RB hc M ht hz cong first) s last geom

theorem layer_limit_comparison
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.Congruent (Ideal.span {weightC N X π}) T₂.act T₃.act)
    (first : FirstVector M T₂ u') (s : ι → Ξ) (last : LastBlock M u₁ s)
    (geom : Comparison V.first (Δ₀.image V.left) (Δ₀.single V.right)
      (RingHom.ker u') (RingHom.ker u₁) C₀ C₁ Cχ (W.base π) W.omega
      (N.weightDim X + N.frameDim)) :
    (Set.range (W.evalRep u₁)).Finite := by
  exact finite_using_limits CA CF RB hp hc M Δ₀ hd ht hz
    (two_actions_from_levels RB hc M ht hz cong first) s last geom

end Projection
end Ambient
end Marking
end BUFM.Primes
end





#print axioms BUFM.Primes.Marking.Ambient.Projection.finite_along_sequences
#print axioms BUFM.Primes.Marking.Ambient.Projection.layer_limit_comparison


end


-- SequenceTowers
section



/-! # From the comparisons on trace generators to the word representation

The fixed trace at a group element is one admissible approximating
sequence. We pass directly to the reduced modules of the two positive
actions. Congruence on the polynomial algebra with frame variables
does not enter the proof.
-/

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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 7500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (DP : DepthCriteria.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})
    (LD : LocalDimensions.{u})
    (D₀ : N.FullSystem e χ G V i H.j)
open Incidence.FlagFamily

include CA CF RB hp DP norm QF EL LD D₀

set_option maxHeartbeats 7500000 in
theorem finite_of_matching_layers (hO : Coefficient p O) (hΔ : Δ₀.Functorial)
    (hD : D₀.Clear)
    (h₀ : AtZero H (W := W) S₀ u')
    (h₁ : (W.family S₀).Leads W.old V.first.val (selectedBasis V G) (RingHom.ker u₁))
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.System.Approximating (Ideal.span {weightC N X π})
      T₂.tracesOnly T₃.tracesOnly)
    (first : FirstVector M T₂ u') (s : ι → Ξ) (last : LastBlock M u₁ s) :
    (Set.range (W.evalRep u₁)).Finite := by
  obtain ⟨_,_,_,geom⟩ := comparison_points H DP CA norm QF EL LD Δ₀ D₀ hO hΔ hD h₀
    (RingHom.ker_isPrime u₁) h₁
  rw [← balance_weights H.degrees] at geom
  exact finite_along_sequences CA CF RB hp (W.space_coeff hO CA) M Δ₀ hd ht hz cong first s last geom

end Projection
end Ambient
end Marking
end BUFM.Primes

end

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
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ]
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 7500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (DP : DepthCriteria.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})
    (LD : LocalDimensions.{u})
    (D₀ : N.FullSystem e χ G V i H.j)
open Incidence.FlagFamily

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}
    [Fintype (Polar.Cells P₁)] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {J₁ : Type u} {D₂ : X.Division P₁ J₁}

include CA CF RB hp DP norm QF EL LD D₀

set_option maxHeartbeats 7500000 in
theorem finite_matching_word (hO : Coefficient p O) (hΔ : Δ₀.Functorial)
    (hD : D₀.Clear)
    (h₀ : AtZero H (W := W) S₀ u')
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.System.Approximating (Ideal.span {weightC N X π})
      T₂.tracesOnly T₃.tracesOnly)
    (first : FirstVector M T₂ u')
    (z : W.Recorded S₀ u t₁ Y₁ g₀ r B₀) (h : Refines e₁ e)
    (hc : N.CloseBlock D₂ t₁ r) (hu : (u.comp W.base) π = 0)
    (hg : ∀ k, g₀ k = 0) (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1)
    (label : ι → Ξ) (hl : ∀ i j, label i = label j ↔ P₁ i j)
    (h₁ : (W.family S₀).Leads W.old V.first.val (selectedBasis V G) (RingHom.ker u)) :
    (Set.range t₁).Finite := by
  let α := algebraMap Λ (FractionRing Λ)
  have ha : Function.Injective α := IsFractionRing.injective _ _
  have hb : maximalIdeal O ≤ RingHom.ker (u.comp W.base) := by
    rw [hp.maximalIdeal_eq]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hu
  obtain ⟨ys,hy,hy',_⟩ := hc
  have htarg := z.last h M hb hg hw ha hl ys hy hy'
  apply z.finite h ha
  refine finite_of_matching_layers H CA CF RB hp M Δ₀ DP norm QF EL LD D₀ hO hΔ hD h₀ ?_
    hd ht hz cong first label htarg
  rw [RingHom.ker_comp_of_injective _ ha]
  exact h₁

end Projection
end Ambient
end Marking
end BUFM.Primes

end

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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 7500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (DP : DepthCriteria.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})
    (LD : LocalDimensions.{u})
    (D₀ : N.FullSystem e χ G V i H.j)
open Incidence.FlagFamily

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}
    [Fintype (Polar.Cells P₁)] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {J₁ : Type u} {D₂ : X.Division P₁ J₁}

variable {t₀ : N.words.B.U →* Point e χ} {Y₀ : T → Point e χ}
    {r₀ : Reps L ι O} {U₀ : X.Frames O}
    (PF : ProjectiveFlags.{u}) (E : EtaleConstants.{u}) (NN : Normalizations.{u})
    (conn : Connectedness.{u}) (JN : Arc.NilpotentForm.{u})
    (Th : OldInputs.{u} p) (Prod : DomainProducts.{u})

include CA CF RB hp DP norm QF EL LD PF

set_option maxHeartbeats 7500000 in
theorem finite_from_exact_towers (hO : Coefficient p O)
    (hD : FullSystem.Admits N X e χ G π i H.j)
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : ∀ g, Patch.AgreeAt (Ideal.span {weightC N X π}) T₂.act T₃.act (symbol g))
    (B : ∀ (V : X.ProductAt π) (W : D.Projection V), InitialData H W S₀ t₀ Y₀ r₀ U₀)
    (F : FixedForm H S₀ T₂ t₀ r₀ U₀)
    (heq : Global N.words.m N.run.seq.kernels i t₁ Y₁ 0)
    (hn : N.Near χ D.M.c l t₁ Y₁ 0) (hr : N.fitted t₁ Y₁ r) (hs : X.Special r B₀)
    (h : Refines e₁ e) (hc : N.CloseBlock D₂ t₁ r) (hu : l π = 0)
    (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1)
    (label : ι → Ξ) (hl : ∀ i j, label i = label j ↔ P₁ i j)
    (h₁ : ∀ (V : X.ProductAt π) (W : D.Projection V) (u : Space N X →+* Λ),
      u.comp W.base = l → W.Recorded S₀ u t₁ Y₁ 0 r B₀ →
      (W.family S₀).Leads W.old V.first.val (selectedBasis V G) (RingHom.ker u)) :
    (Set.range t₁).Finite := by
  haveI := hO.residue
  haveI := hO.prime
  letI : Fintype N.letters := Fintype.ofFinite _
  obtain ⟨_,ha⟩ := CA.complete O N.coords
  obtain ⟨_,_⟩ := CA.complete O (N.Parameters X)
  haveI := residue_series (τ := N.Parameters X) (Λ := O)
  obtain ⟨V,D₀,hD⟩ := hD
  obtain ⟨W⟩ := project (D := D) V
  obtain ⟨M⟩ := W.weight_map CA DP
  obtain ⟨Δ₀,hΔ⟩ := PF (W.space_coeff hO CA) (W.family S₀) W.old
  obtain ⟨u',h₀,⟨first⟩⟩ := start_from_form H M (B V W) ht F
  obtain ⟨u,hb,z⟩ := record_at W S₀ heq hn hr hs.basis (fun _ ↦ hs.unram)
  have hg : Patch.System.Approximating (Ideal.span {weightC N X π})
      T₂.tracesOnly T₃.tracesOnly := by
    intro g
    refine ⟨fun _ ↦ g,tendsto_const_nhds,?_⟩
    have hword (T : Patch.System (D.Symbols X) κ I₂) (l : ℕ) :
        T.tracesOnly.act l (MvPolynomial.X g) = T.act l (symbol g) := by
      change T.act l (Patch.FirstFrame.words _ _ _ (MvPolynomial.X g)) = _
      rw [Patch.FirstFrame.words_X]; rfl
    simp only [hword]
    exact cong g
  exact finite_matching_word H CA CF RB hp M Δ₀ DP norm QF EL LD D₀ hO hΔ hD h₀ hd ht hz hg first
    z h hc (by rw [hb]; exact hu) (fun _ ↦ rfl) hw label hl (h₁ V W u hb z)

end Projection
end Ambient
end Marking
end BUFM.Primes

end

#print axioms BUFM.Primes.Marking.Ambient.Projection.finite_from_exact_towers

end


-- AnyDepthLimitTransport
section



/-! # A change of presentation respects the entire scalar extension -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace BUFM.InverseBases
universe u v w

open TensorProduct
open scoped TensorProduct
namespace Specialization
variable {A B : Type u} [CommRing A] [CommRing B] {α : A →+* B}
    {P Q N : Type v} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup N]
    [Module A P] [Module A Q] [Module B N]
    {p : P →ₛₗ[α] N} {q : Q →ₛₗ[α] N}

theorem transfer (E : P ≃ₗ[A] Q) (h : ∀ x, q (E x) = p x)
    (hp : Function.Surjective p)
    (hk : LinearMap.ker p = RingHom.ker α • (⊤ : Submodule A P))
    (hs : Specialization p) :
    Function.Surjective q ∧ Specialization q ∧
      LinearMap.ker q = RingHom.ker α • (⊤ : Submodule A Q) := by
  refine ⟨?_,?_,le_antisymm ?_ ?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hp x
    exact ⟨E y,h y⟩
  · letI := α.toAlgebra
    obtain ⟨a,ha⟩ := hs
    refine ⟨(LinearEquiv.baseChange A B _ _ E.symm).trans a,?_⟩
    intro b y
    change a (E.symm.toLinearMap.baseChange B (b ⊗ₜ[A] y)) = _
    rw [LinearMap.baseChange_tmul,ha,LinearEquiv.coe_coe,← h,E.apply_symm_apply]
  · intro y hy
    obtain ⟨x,rfl⟩ := E.surjective y
    have hx : x ∈ RingHom.ker α • (⊤ : Submodule A P) := by
      rw [← hk,LinearMap.mem_ker,← h]
      exact hy
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha z _
      rw [map_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    intro z w hz hw
    rw [map_add]
    exact Submodule.add_mem _ hz hw
  refine Submodule.smul_le.mpr ?_
  intro a ha x _
  rw [LinearMap.mem_ker,map_smulₛₗ,RingHom.mem_ker.mp ha,zero_smul]

/-- Both horizontal maps are fixed by the images of pure tensors. -/
theorem transfer_square (E : P ≃ₗ[A] Q) (h : ∀ x, q (E x) = p x) :
    letI := α.toAlgebra
    ∀ (u : B ⊗[A] P ≃ₗ[B] N) (v : B ⊗[A] Q ≃ₗ[B] N),
      (∀ b x, u (b ⊗ₜ[A] x) = b • p x) →
      (∀ b y, v (b ⊗ₜ[A] y) = b • q y) →
      (LinearEquiv.baseChange A B _ _ E).trans v = u := by
  letI := α.toAlgebra
  intro u v hu hv
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul b x =>
    change v (E.toLinearMap.baseChange B (b ⊗ₜ[A] x)) = _
    rw [LinearMap.baseChange_tmul,hv,hu,LinearEquiv.coe_coe,h]

end Specialization
end BUFM.InverseBases
end

end


-- AnyDepthLimitOver
section



/-! # Transfer all finite-stage control statements to the new depth tower -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace BUFM.InverseBases
universe u v w

variable {A : Type u} [CommRing A]
    {R S : ℕ → Type u} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    {φ : ∀ i, R (i+1) →+* R i}

variable {M N : ℕ → Type v} [∀ i, AddCommGroup (M i)] [∀ j, AddCommGroup (N j)]
    [∀ i, Module (R i) (M i)] [∀ j, Module (S j) (N j)]
    {f : ∀ i, M (i+1) →ₛₗ[φ i] M i} {e : A ≃+* scalars φ}

open Module TensorProduct
open scoped TensorProduct

/-- The new evaluation and the given specialization commute on tensors,
for any choices of equivalences with the specified pure-tensor formulas. -/
theorem Over.cofinal_square (H : Over φ f e)
    (ψ : ∀ j, S (j+1) →+* S j) (β : ∀ j, A →+* S j)
    (hc : ∀ j a, ψ j (β (j+1) a) = β j a) (hs : ∀ j, Function.Surjective (β j))
    (h₁ : ∀ i, ∃ j, RingHom.ker (β j) ≤ RingHom.ker ((atRing φ i).comp e.toRingHom))
    (h₂ : ∀ j, ∃ i, RingHom.ker ((atRing φ i).comp e.toRingHom) ≤ RingHom.ker (β j))
    (G : ∀ j, N (j+1) →ₛₗ[ψ j] N j) :
    letI := Module.compHom (sections φ f) e.toRingHom
    letI := Module.compHom (sections ψ G) (cofinalPresentation e ψ β hc hs h₁ h₂).toRingHom
    ∀ (p : ∀ j, sections φ f →ₛₗ[β j] N j)
      (hp : ∀ j x, G j (p (j+1) x) = p j x)
      (hsur : ∀ j, Function.Surjective (p j))
      (hk : ∀ j, LinearMap.ker (p j) =
        RingHom.ker (β j) • (⊤ : Submodule A (sections φ f))) (j : ℕ),
      letI := (β j).toAlgebra
      ∀ (u : S j ⊗[A] sections φ f ≃ₗ[S j] N j)
        (v : S j ⊗[A] sections ψ G ≃ₗ[S j] N j),
        (∀ b x, u (b ⊗ₜ[A] x) = b • p j x) →
        (∀ b y, v (b ⊗ₜ[A] y) = b •
          evaluate (f:=G) (cofinalPresentation e ψ β hc hs h₁ h₂) j y) →
        (LinearEquiv.baseChange A (S j) _ _
          (H.cofinalSections ψ β hc hs h₁ h₂ G p hp hsur hk)).trans v = u := by
  letI := Module.compHom (sections φ f) e.toRingHom
  letI := Module.compHom (sections ψ G) (cofinalPresentation e ψ β hc hs h₁ h₂).toRingHom
  intro p hp hsur hk
  intro j
  exact Specialization.transfer_square
    (α:=β j) (p:=p j) (q:=evaluate (f:=G) (cofinalPresentation e ψ β hc hs h₁ h₂) j)
    (H.cofinalSections ψ β hc hs h₁ h₂ G p hp hsur hk) (fun _ ↦ rfl)

theorem Over.cofinal (H : Over φ f e)
    (ψ : ∀ j, S (j+1) →+* S j) (β : ∀ j, A →+* S j)
    (hc : ∀ j a, ψ j (β (j+1) a) = β j a) (hs : ∀ j, Function.Surjective (β j))
    (h₁ : ∀ i, ∃ j, RingHom.ker (β j) ≤ RingHom.ker ((atRing φ i).comp e.toRingHom))
    (h₂ : ∀ j, ∃ i, RingHom.ker ((atRing φ i).comp e.toRingHom) ≤ RingHom.ker (β j))
    (G : ∀ j, N (j+1) →ₛₗ[ψ j] N j) :
    letI := Module.compHom (sections φ f) e.toRingHom
    letI := Module.compHom (sections ψ G) (cofinalPresentation e ψ β hc hs h₁ h₂).toRingHom
    ∀ (p : ∀ j, sections φ f →ₛₗ[β j] N j)
      (_hp : ∀ j x, G j (p (j+1) x) = p j x)
      (_hsur : ∀ j, Function.Surjective (p j))
      (_hk : ∀ j, LinearMap.ker (p j) =
        RingHom.ker (β j) • (⊤ : Submodule A (sections φ f))) (_hspec : ∀ j, Specialization (p j)),
      Over ψ G (cofinalPresentation e ψ β hc hs h₁ h₂) := by
  letI := Module.compHom (sections φ f) e.toRingHom
  letI := Module.compHom (sections ψ G) (cofinalPresentation e ψ β hc hs h₁ h₂).toRingHom
  intro p hp hsur hk
  intro hspec
  let E := H.cofinalSections ψ β hc hs h₁ h₂ G p hp hsur hk
  haveI : Module.Finite A (sections φ f) := H.1
  haveI : Module.Free A (sections φ f) := H.2.1
  refine ⟨Module.Finite.of_surjective E.toLinearMap E.surjective,
    Module.Free.of_equiv E,fun j ↦ ⟨hs j,?_⟩⟩
  exact Specialization.transfer
    (α:=β j) (p:=p j) (q:=evaluate (f:=G) (cofinalPresentation e ψ β hc hs h₁ h₂) j)
    E (fun _ ↦ rfl) (hsur j) (hk j) (hspec j)

/-- Tensor specialization also follows from surjectivity and the kernel
equalities, including a zero module or a trivial coefficient ring. -/
theorem Over.cofinal' (H : Over φ f e)
    (ψ : ∀ j, S (j+1) →+* S j) (β : ∀ j, A →+* S j)
    (hc : ∀ j a, ψ j (β (j+1) a) = β j a) (hs : ∀ j, Function.Surjective (β j))
    (h₁ : ∀ i, ∃ j, RingHom.ker (β j) ≤ RingHom.ker ((atRing φ i).comp e.toRingHom))
    (h₂ : ∀ j, ∃ i, RingHom.ker ((atRing φ i).comp e.toRingHom) ≤ RingHom.ker (β j))
    (G : ∀ j, N (j+1) →ₛₗ[ψ j] N j) :
    letI := Module.compHom (sections φ f) e.toRingHom
    letI := Module.compHom (sections ψ G) (cofinalPresentation e ψ β hc hs h₁ h₂).toRingHom
    ∀ (p : ∀ j, sections φ f →ₛₗ[β j] N j)
      (_hp : ∀ j x, G j (p (j+1) x) = p j x)
      (_hsur : ∀ j, Function.Surjective (p j))
      (_hk : ∀ j, LinearMap.ker (p j) =
        RingHom.ker (β j) • (⊤ : Submodule A (sections φ f))),
      Over ψ G (cofinalPresentation e ψ β hc hs h₁ h₂) := by
  letI := Module.compHom (sections φ f) e.toRingHom
  letI := Module.compHom (sections ψ G) (cofinalPresentation e ψ β hc hs h₁ h₂).toRingHom
  intro p hp hsur hk
  refine H.cofinal ψ β hc hs h₁ h₂ G p hp hsur hk ?_
  haveI : Module.Finite A (sections φ f) := H.1
  haveI : Module.Free A (sections φ f) := H.2.1
  obtain ⟨_,⟨b⟩⟩ := finiteBasisForQuotient A (sections φ f)
  intro j
  obtain ⟨c,hc'⟩ := projected (hsur j) (hs j) (hk j) b
  exact of_bases (b:=b) (c:=c) (fun i ↦ (hc' i).symm)

end BUFM.InverseBases
end
#print axioms BUFM.InverseBases.Over.cofinal
#print axioms BUFM.InverseBases.Over.cofinal'
#print axioms BUFM.InverseBases.Over.cofinal_square

end
