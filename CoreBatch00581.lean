import CoreBatch00565
import CoreBatch00569
import CoreBatch00566
import BUFM.RealizeWords
import BUFM.TraceHeight


-- Positive.TheSphericalCoordinatesOfTheFrobeniusOperator
section




/-! # The Frobenius coordinates and the inverse determinant -/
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

theorem frobenius_polynomial (F : Lattice a₀ q₀ w₀ P₀) (E₀ : EigenValues q₀ r c)
    (he : ∀ e, LocalPiece (w₀ e) (P₀ e) X₀ D₀ (r e) f₀ t₀) (k : ℕ) :
    a₀ (c f₀ k) =
      (orderedPoly X₀ Finset.univ.toList).map (fun p ↦ p.coeff k) := by
  have h := F.integer_polynomial E₀ he 1 0 k
  simpa only [zpow_zero,zpow_one,mul_one,ipow,pow_one,pow_zero,Matrix.one_mul,
    orderedPoly] using h

omit [Infinite K] in
theorem inverse_frobenius (E₀ : EigenValues q₀ r c) (f : G) :
    ((-1 : L)^Fintype.card ι₀ * c f⁻¹ 0) * ((-1 : L)^Fintype.card ι₀ * c f 0) = 1 := by
  apply E₀.separates
  intro e
  simp only [_root_.map_mul,map_pow,map_neg,map_one,E₀.coeff,
    ← Matrix.det_eq_sign_charpoly_coeff]
  rw [← Matrix.det_mul,← _root_.map_mul,inv_mul_cancel,map_one,Matrix.det_one]

end BUFM.Patch

end
end


-- Positive.TheFullCharacteristicPolynomialOnTheCommonGraphModule
section


/-! # Every signed mixed coefficient on the common graph module -/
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

/-- On the very same simultaneous graph, the full polynomial relation
holds for every integer pair, including all terms of higher degree in
the local graph parameters. -/
theorem GraphProjection.all_coefficients [Finite B]
    {H : PolynomialData q δ w a φ x b} (D : GraphMatrices H s g)
    (π : GraphProjection D) (hφ : Function.Injective φ)
    (F : Lattice a₀ q₀ w₀ P₀) (E₀ : EigenValues q₀ r c)
    (he : ∀ e, LocalPiece (w₀ e) (P₀ e) X₀ D₀ (r e) f₀ t₀)
    (i : ι₀ → α) (τ : Matrix J₀ J₀ Λ →+* Mat (GroupOf α (p^(2*j))) ι B)
    (ha : ∀ y, a y = τ (a₀ y)) (hx : ∀ l, τ (X₀ l) = φ (x (i l)))
    (hd : ∀ l, τ (D₀ l) = δ (generator _ (i l)))
    (v : Fin N → B) (hb : ∀ k, b (i k) = v) (r₁ r₂ : ℤ) (k : ℕ) :
    ∃ P : MvPolynomial (Fin (Fintype.card ι₀)) B,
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
  obtain ⟨P,hP⟩ := graph_word (Δ := GroupOf α (p^(2*j))) (ι := ι) (J := J₀)
    (Λ := Λ) (R := C) (V := JointRing B L) ι₀ (p^(2*j)) v r₁ r₂ k
  refine ⟨P,π.respect _ _ ?_⟩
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


-- Positive.LiftingAScaledTraceOnTheEntireGroupAlgebra
section




/-! # The scaled trace on the whole group algebra and the original basis -/

noncomputable section
namespace BUFM.Patch
open Matrix
universe u v w
variable {B : Type u} [CommRing B] {ι : Type w} [Fintype ι] [DecidableEq ι]

open IsLocalRing
variable [IsLocalRing B] {G : Type v} [Group G]
def underlying (r : G →* GL ι B) : G →* Matrix ι ι B :=
  (Units.coeHom _).comp r

theorem spans_mod_maximal {r : G →* Matrix ι ι B}
    (h : Submodule.span B (Set.range r) = ⊤) : Spans r := by
  rw [Spans,eq_top_iff]
  intro M _
  choose t ht using (residue_surjective (R := B))
  have he : (residue B).mapMatrix (M.map t) = M := Matrix.ext fun _ _ ↦ ht _
  rw [← he]
  have hx : M.map t ∈ Submodule.span B (Set.range r) := by rw [h]; exact Submodule.mem_top
  generalize M.map t = N at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g,rfl⟩ := h
    exact Submodule.subset_span ⟨g,rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [show (residue B).mapMatrix (a • x) = residue B a • (residue B).mapMatrix x from
      Matrix.ext fun i j ↦ map_mul (residue B) a (x i j)]
    exact Submodule.smul_mem _ _ hx

omit [IsLocalRing B] in
theorem cyclic_trace_extension (L : MonoidAlgebra B G →ₗ[B] B)
    (r : G →* GL ι B) (v : Bˣ)
    (h : ∀ g, L (MonoidAlgebra.of B G g) = v.val * (r g).val.trace)
    (x : MonoidAlgebra B G) : L x = v.val * (mat (underlying r) x).trace := by
  induction x using MonoidAlgebra.induction_on with
  | hM x => rw [mat,MonoidAlgebra.lift_of]; exact h x
  | hadd x y hx hy => rw [map_add,map_add,trace_add,mul_add,hx,hy]
  | hsmul a x hx =>
    rw [map_smul,map_smul,Matrix.trace_smul,hx,smul_eq_mul,smul_eq_mul,mul_left_comm]

end BUFM.Patch

end


noncomputable section
namespace BUFM.Patch
open Matrix
universe u v w
variable {B : Type u} [CommRing B] {ι : Type w} [Fintype ι] [DecidableEq ι]

open IsLocalRing
variable [IsLocalRing B] {G : Type v} [Group G]
/-- Lifting the scalar multiple of a trace over an arbitrary local ring.
The congruence and the conclusion both use the original lattice basis. -/
theorem lift_scaled_trace [Nonempty ι] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (r : G →* GL ι B) (hr : Submodule.span B (Set.range (underlying r)) = ⊤)
    (L : MonoidAlgebra B G →ₗ[B] B) (hc : ∀ x y, L (x*y) = L (y*x))
    (v : (B ⧸ I)ˣ)
    (he : ∀ g, Ideal.Quotient.mk I (L (MonoidAlgebra.of B G g)) =
      v.val * Ideal.Quotient.mk I (r g).val.trace)
    (hdet : MinorZero (fun g ↦ L (MonoidAlgebra.of B G g)) ι) :
    ∃ (M : G →* GL ι B) (v' : Bˣ),
      (∀ g, GeneralLinearGroup.map (Ideal.Quotient.mk I) (M g) =
        GeneralLinearGroup.map (Ideal.Quotient.mk I) (r g)) ∧
      Ideal.Quotient.mk I v'.val = v.val ∧
      ∀ x, L x = v'.val * (mat (underlying M) x).trace := by
  have hnt : I ≠ ⊤ := by
    intro h
    rw [h,Ideal.top_pow] at hI
    exact top_ne_bot hI
  haveI := Ideal.Quotient.nontrivial hnt
  let q := Ideal.Quotient.mk I
  haveI := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  obtain ⟨a,ha⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) v.val
  have hunit : IsUnit a := isUnit_of_map_unit q a (ha.symm ▸ v.isUnit)
  let w := hunit.unit
  have hw : q w.val = v.val := ha
  let t := fun g ↦ L (MonoidAlgebra.of B G g)
  have ht (x y : G) : t (x*y) = t (y*x) := by simp only [t,map_mul,hc]
  have hh (g : G) : q (t g) = q w.val * q (underlying r g).trace := by
    rw [hw]
    exact he g
  obtain ⟨s,u,_,hs,hu⟩ := (minorZero_iff_rankBound.mp hdet).adjust ht
    (spans_mod_maximal hr) (q := q) (by rw [show RingHom.ker q = I from Ideal.mk_ker,hI]) hh
  let M : G →* GL ι B := s.toHomUnits
  have ht' (g : G) : t g = (u⁻¹).val * (M g).val.trace := by
    change t g = (u⁻¹).val * (s g).trace
    rw [hu,← mul_assoc,Units.inv_mul,one_mul]
  have H := cyclic_trace_extension L M u⁻¹ ht'
  refine ⟨M,u⁻¹,fun g ↦ Units.ext (hs g),?_,H⟩
  obtain ⟨g,hg⟩ := (spans_mod_maximal hr).trace_unit
  have hg' := hg.map q
  apply hg'.mul_right_cancel
  have htr : q (s g).trace = q (underlying r g).trace := by
    rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace]
    exact congrArg Matrix.trace (hs g)
  change q (u⁻¹).val * q (underlying r g).trace = v.val * q (underlying r g).trace
  rw [← hw,← hh,ht',map_mul]
  change _ = _ * q (s g).trace
  rw [htr]

end BUFM.Patch

end
end
