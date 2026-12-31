import BUFM.ArithmeticFlags
import CoreBatch00178
import CoreBatch00128
import CoreBatch00127
import CoreBatch00190
import CoreBatch00105
import BUFM.IntegralFlag
import Mathlib.RingTheory.Valuation.ValuationRing
import BUFM.Cosets
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CoreBatch00122
import BUFM.OperatorSpaces
import BUFM.CompactDecomposition


-- Positive.FixedCell
section


/-! # Witnesses for integral summation at hyperspecial level -/
noncomputable section
namespace BUFM.Control
open MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {Δ H A X Y Z W O : Type u} [CommGroup Δ] [Group H] [MulAction H A] [MulAction H Z]
  [MulAction Δ X] [MulAction Δ Y] [Fintype Z] [DecidableEq W] [CommRing O]
  {rel : Z → Z → W}
namespace FlagQuotient
variable (Q : FlagQuotient Δ H A X Y Z)

inductive AtDepth (p : ℕ) [Fact p.Prime] (Q : FlagQuotient Δ H A X Y Z) : Prop
  | matrices {b : ℕ} {R ι J : Type u} [Fintype ι] [LinearOrder ι]
      [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
      [Finite (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) p]
      {K : J → Type u} [∀ j, Field (K j)] [∀ j, Fintype (K j)]
      (h : Q.Matrices p b R ι K) (hb : 2 + Fintype.card ι ≤ b)
      (hK : ∀ j, p^bound p R ι ∣ Nat.card (K j)-1)

omit [Fintype Z] in
theorem AtDepth.fixed_flags {p : ℕ} [Fact p.Prime] (h : Q.AtDepth p) : Q.fibres.FixedFlags p := by
  cases h with
  | matrices h hb hK => exact FlagQuotient.fixed h hb hK

end FlagQuotient

end BUFM.Control

end
end


-- Positive.ProjectedAffine
section


/-! # Descent of monomials and auxiliary units to each constituent -/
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

omit [CharP (ResidueField O) p] [∀ e, DecidableEq (T e)]
    [Fintype Ω] [Fintype ιw] [DecidableEq ιw]

include Z₀ in
theorem AffineLevel.operators_on_range (hj : 0 < j)
    (r : Pair Q d (H.projector D)) :
    Operators r C (A.restrict D) r₁ w (restrictRows H D V₀) := by
  refine ⟨hj,A.monomial hj r,Z₀.scalar,Z₀.transforms,Z₀.seen,Z₀.separates,?_,?_⟩
  · intro g i
    obtain ⟨M,hM⟩ := Z₀.monomial g i
    exact ⟨M,fun x ↦ (congrArg (V₀ i) (RawHecke.push_val (A.away g) x)).trans (hM _)⟩
  intro g i
  obtain ⟨M,hM⟩ := Z₀.units g i
  refine ⟨M,fun x ↦ ?_⟩
  have he : (push (H.projector D) (shift g) x).val = shift g x.val :=
    (r.shift g x.val).trans (congrArg (shift g) (r.second.fixed x))
  exact (congrArg (V₀ i) he).trans (hM x.val)

end Cover
end BUFM.Control

end
end


-- Positive.SemisimpleSums
section



/-! # Complete reducibility of the sum and its twists -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Submodule
variable {A B : Submodule F (Matrix ι ι F)}

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : G →* Matrix κ κ F} {U V : Submodule F (ι → F)}

theorem CompletelyReducible.surjective (h : CompletelyReducible s)
    (f : (κ → F) →ₗ[F] (ι → F)) (hf : ∀ g x, r g *ᵥ f x = f (s g *ᵥ x))
    (ho : Function.Surjective f) : CompletelyReducible r := by
  intro U hu
  have hb : StableSpace r ⊥ := by intro g x hx; rw [show x = 0 from hx,mulVec_zero]; rfl
  obtain ⟨V,hv,hd,_,hm⟩ := h.add_image hu hb disjoint_bot_right f hf
  refine ⟨V,⟨hd,codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩,hv⟩
  intro x _
  obtain ⟨y,rfl⟩ := ho x
  exact hm y

theorem CompletelyReducible.by_sum {J : Type*} [Fintype J] {k : J → Type*}
    [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
    {a : ∀ i, G →* Matrix (k i) (k i) F}
    (ha : ∀ i, CompletelyReducible (a i))
    (f : ∀ i, (k i → F) →ₗ[F] (ι → F))
    (hf : ∀ i g x, r g *ᵥ f i x = f i (a i g *ᵥ x))
    (ho : ∀ x, ∃ y : ∀ i, k i → F, ∑ i, f i (y i) = x) :
    CompletelyReducible r := by
  intro U hu
  classical
  have step (t : Finset J) : ∃ V, StableSpace r V ∧ Disjoint U V ∧
      ∀ i ∈ t, ∀ x, f i x ∈ U ⊔ V := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨⊥,by intro g x hx; rw [show x = 0 from hx,mulVec_zero]; rfl,
        disjoint_bot_right,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨V,hv,hd,ht⟩ := ih
      obtain ⟨W,hw,hD,hle,hi⟩ := (ha i).add_image hu hv hd (f i) (hf i)
      refine ⟨W,hw,hD,?_⟩
      intro j hj x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi x
      · exact (show U ⊔ V ≤ U ⊔ W from sup_le_sup_left hle U) (ht j hj x)
  obtain ⟨V,hv,hd,ht⟩ := step Finset.univ
  refine ⟨V,⟨hd,codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩,hv⟩
  intro x _
  obtain ⟨y,rfl⟩ := ho x
  exact sum_mem fun i hi ↦ ht i hi _

theorem CompletelyReducible.twist (h : CompletelyReducible r) (χ : G →* Fˣ) :
    CompletelyReducible (tensor (values χ) r) := by
  intro U hu
  have hs : StableSpace r U := by
    intro g x hx
    have hm := hu g x hx
    change ((χ g).val • r g) *ᵥ x ∈ U at hm
    rwa [smul_mulVec_assoc,U.smul_mem_iff (χ g).ne_zero] at hm
  obtain ⟨V,hv,hc⟩ := h U hs
  refine ⟨V,hv,?_⟩
  intro g x hx
  change ((χ g).val • r g) *ᵥ x ∈ V
  rw [smul_mulVec_assoc]
  exact V.smul_mem _ (hc _ _ hx)

end BUFM.Isobaric

end
end


-- Positive.SemisimpleBasis
section


/-! # Changing the indices and basis of a completely reducible representation -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Submodule
variable {A B : Submodule F (Matrix ι ι F)}

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : G →* Matrix κ κ F} {U V : Submodule F (ι → F)}

theorem CompletelyReducible.change (h : CompletelyReducible r) (U₀ : GL ι F) :
    CompletelyReducible (basis U₀ r) := by
  apply h.surjective U₀.val.mulVecLin
  · intro g x
    change (U₀.val * r g * U₀.inv) *ᵥ (U₀.val *ᵥ x) = U₀.val *ᵥ (r g *ᵥ x)
    rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,U₀.inv_val,Matrix.mul_one]
  intro y
  refine ⟨U₀.inv *ᵥ y,?_⟩
  change U₀.val *ᵥ U₀.inv *ᵥ y = y
  rw [mulVec_mulVec,U₀.val_inv,one_mulVec]

theorem CompletelyReducible.reorder (h : CompletelyReducible r) (e : ι ≃ κ) :
    CompletelyReducible (Isobaric.reorder e r) := by
  let f := LinearEquiv.piCongrLeft' F (fun _ : ι ↦ F) e
  apply h.surjective f.toLinearMap _ f.surjective
  intro g x
  change (r g).submatrix e.symm e.symm *ᵥ (x ∘ e.symm) = (r g *ᵥ x) ∘ e.symm
  rw [submatrix_mulVec_equiv]
  simp [Function.comp_def]

end BUFM.Isobaric

end
end


-- Positive.SemisimpleString
section


/-! # Complete reducibility along a Speh string -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Submodule
variable {A B : Submodule F (Matrix ι ι F)}

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : G →* Matrix κ κ F} {U V : Submodule F (ι → F)}

variable {b : ℕ}
def insertTerm (ι : Type w) (F : Type v) [Field F] (i : Fin b) :
    (ι → F) →ₗ[F] (ι × Fin b → F) where
  toFun x j := if j.2 = i then x j.1 else 0
  map_add' x y := by ext j; simp; split <;> simp
  map_smul' c x := by ext j; simp

omit [DecidableEq ι] in
theorem insertTerm_mul (M : Fin b → Matrix ι ι F) (i : Fin b) (x : ι → F) :
    blockDiagonal M *ᵥ insertTerm ι F i x = insertTerm ι F i (M i *ᵥ x) := by
  ext ⟨a,j⟩
  by_cases h : j = i
  · subst j
    simp [mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,insertTerm]
  · simp [mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,insertTerm,h]

theorem CompletelyReducible.string {q : Fin b → G →* Matrix ι ι F}
    (h : ∀ i, CompletelyReducible (q i)) : CompletelyReducible (Isobaric.string q) := by
  apply CompletelyReducible.by_sum h (insertTerm ι F)
  · exact fun i g x ↦ insertTerm_mul (fun j ↦ q j g) i x
  intro x
  refine ⟨fun i j ↦ x (j,i),?_⟩
  ext ⟨j,i⟩
  simp [Finset.sum_apply,insertTerm]

theorem CompletelyReducible.speh (h : CompletelyReducible r) (b : ℕ) (ε : G →* Fˣ) :
    CompletelyReducible (Isobaric.speh b ε r) :=
  CompletelyReducible.string fun _ ↦ h.twist _

end BUFM.Isobaric

end
end


-- Positive.SemisimpleIndex
section


/-! # Variable ranks in a discrete sum -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

open Submodule
variable {A B : Submodule F (Matrix ι ι F)}

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : G →* Matrix κ κ F} {U V : Submodule F (ι → F)}

variable {J : Type*} [Fintype J] [DecidableEq J] {d : J → ℕ}

def insertAt (F : Type v) [Field F] (d : J → ℕ) (i : J) :
    (Fin (d i) → F) →ₗ[F] (Index d → F) where
  toFun x j := if h : j.fst = i then x (Fin.cast (congrArg d h) j.snd) else 0
  map_add' x y := by ext j; simp; split <;> simp
  map_smul' c x := by ext j; simp

omit [Fintype J] in
theorem insertAt_apply (i : J) (x : Fin (d i) → F) (j : Fin (d i)) :
    insertAt F d i x ⟨i,j⟩ = x j := by simp [insertAt]

theorem insertAt_mul (M : Blocks d F) (i : J) (x : Fin (d i) → F) :
    blockDiagonal' M *ᵥ insertAt F d i x = insertAt F d i (M i *ᵥ x) := by
  ext ⟨j,l⟩
  by_cases h : j = i
  · subst j
    simp [mulVec,dotProduct,Fintype.sum_sigma,blockDiagonal'_apply,insertAt]
  · simp [mulVec,dotProduct,Fintype.sum_sigma,blockDiagonal'_apply,insertAt,h]

theorem CompletelyReducible.orthogonal {q : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) F}
    (h : ∀ i, CompletelyReducible (q i)) (e : ι ≃ Index d) :
    CompletelyReducible (Isobaric.orthogonal e q) := by
  have H : CompletelyReducible (Isobaric.orthogonal (Equiv.refl _) q) := by
    apply CompletelyReducible.by_sum h (insertAt F d)
    · exact fun i g x ↦ insertAt_mul (fun j ↦ q j g) i x
    intro x
    refine ⟨fun i j ↦ x ⟨i,j⟩,?_⟩
    ext ⟨i,j⟩
    simp [Finset.sum_apply,insertAt]
  exact H.reorder e.symm

end BUFM.Isobaric

end
end


-- Positive.SemisimpleDiscrete
section



/-! # From semisimple cusp forms to a semisimple packet -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ : G →* Fˣ} {ε ξ : G →* Fˣ}

theorem Spectrum.semisimple (D : Spectrum σ ε ξ r)
    (h : ∀ i, CompletelyReducible (D.s i)) : CompletelyReducible r := by
  rw [D.realization]
  apply CompletelyReducible.twist
  apply CompletelyReducible.change
  apply CompletelyReducible.orthogonal
  intro i
  exact (((h i).twist (D.ψ i)).speh (D.b i) ε).reorder finProdFinEquiv

end BUFM.Isobaric

end
end


-- Positive.ConjugationOfWeilMatrices
section



/-! # Change of basis in the exponential formula for a Weil representation -/
noncomputable section
namespace BUFM.Patch.Monodromy.Expansion
open Matrix Isobaric
universe u v w
set_option maxHeartbeats 1800000
variable {H : Type u} {F : Type u} {ι : Type w} [Group H] [Fintype ι] [DecidableEq ι] [Field F]
    {E : Expansion H F} {r : H →* Matrix ι ι F} {χ : ι → H →* F}

def change (B : GL ι F) : Matrix ι ι F →ₐ[F] Matrix ι ι F where
  toFun x := B.val * x * B.inv
  map_one' := by rw [Matrix.mul_one,B.val_inv]
  map_zero' := by rw [Matrix.mul_zero,Matrix.zero_mul]
  map_add' x y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_mul' x y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.inv B.val,B.inv_val,Matrix.one_mul]
  commutes' x := by
    rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,B.val_inv]

end BUFM.Patch.Monodromy.Expansion

end
end


-- Positive.TransportWeilComparison
section


/-! # Transport of the full Weil model, including the simultaneous diagonalization -/
noncomputable section
namespace BUFM.Patch.Monodromy.Expansion
open Matrix Isobaric
universe u v w
set_option maxHeartbeats 1800000
variable {H : Type u} {F : Type u} {ι : Type w} [Group H] [Fintype ι] [DecidableEq ι] [Field F]
    {E : Expansion H F} {r : H →* Matrix ι ι F} {χ : ι → H →* F}

def Model.rebase (D : Model E r χ) (B : GL ι F) : Model E (basis B r) χ where
  w := basis B D.w
  N := change B D.N
  nil := D.nil.map (change B)
  twist g := by
    have h := congrArg (change B) (D.twist g)
    rw [map_mul,map_smul,map_mul] at h
    exact h
  comparison g := by
    have h := congrArg (change B) (D.comparison g)
    simp only [map_mul,map_add,map_one,map_sum,map_smul,map_pow] at h
    exact h
  ss := basis B D.ss
  unip g := by
    obtain ⟨U,hu,hn,he⟩ := D.unip g
    refine ⟨change B U,hu.map (change B),?_,?_⟩
    · rw [← map_one (change B),← map_sub]
      exact hn.map (change B)
    · have h := congrArg (change B) he
      rw [map_mul] at h
      exact h
  frame := B * D.frame
  parameter g := by
    change B.val * D.ss g * B.inv = _
    rw [D.parameter,Units.val_mul,show (B * D.frame).inv = D.frame.inv * B.inv from rfl]
    simp only [Matrix.mul_assoc]

end BUFM.Patch.Monodromy.Expansion

end
end


-- Positive.CompleteReducibilityOfAnyListOfCharacters
section


/-! # Invariant complements in a sum of characters, allowing repeated characters -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Module
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 305000
variable {G : Type u} [Group G] {F : Type v} [Field F] {J : Type w} [Fintype J] [DecidableEq J]
    {n : ℕ} {r : G →* Matrix J J F}

def charSum (χ : J → G →* F) : G →* Matrix J J F where
  toFun g := diagonal (fun j ↦ χ j g)
  map_one' := by simp
  map_mul' g h := by simp [diagonal_mul_diagonal]

theorem charSum.scalar (χ : G →* F) :
    CompletelyReducible (charSum (fun _ : Unit ↦ χ)) := by
  intro U _
  obtain ⟨V,hV⟩ := Submodule.exists_isCompl U
  refine ⟨V,hV,fun g x hx ↦ ?_⟩
  have he : charSum (fun _ : Unit ↦ χ) g *ᵥ x = χ g • x := by
    ext j
    exact mulVec_diagonal _ _ _
  rw [he]
  exact V.smul_mem _ hx

theorem charSum.split (χ : J → G →* F) : CompletelyReducible (charSum χ) := by
  let f (i : J) : (Unit → F) →ₗ[F] J → F :=
    (LinearMap.single F (fun _ ↦ F) i).comp (LinearMap.proj ())
  apply CompletelyReducible.by_sum (k:=fun _ : J ↦ Unit) (fun i ↦ charSum.scalar (χ i)) f
  · intro i g x
    change diagonal _ *ᵥ Pi.single i (x ()) = Pi.single i ((diagonal _ *ᵥ x) ())
    ext j
    rw [mulVec_diagonal,mulVec_diagonal]
    by_cases e : j = i
    · subst j; simp
    simp [Pi.single_eq_of_ne e]
  intro x
  refine ⟨fun i _ ↦ x i,?_⟩
  change ∑ i : J, Pi.single i (x i) = x
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem CompletelyReducible.through_surjection {H : Type*} [Group H]
    (hr : CompletelyReducible r) (d : H →* G) (hd : Function.Surjective d) :
    CompletelyReducible (r.comp d) := by
  intro U hU
  obtain ⟨V,hc,hV⟩ := hr U (by rintro g; obtain ⟨x,rfl⟩ := hd g; exact hU x)
  exact ⟨V,hc,fun x ↦ hV (d x)⟩

end BUFM.Isobaric

end
end


-- Positive.IntegralPivot
section



/-! # A pivot for row operations over a valuation domain -/
noncomputable section
namespace BUFM.Reduction.IntegralFlags
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Finset
variable {A : Type u} [CommRing A] {F : Type v} [Field F] {ι : Type w}
    [Fintype ι] [LinearOrder ι]

variable [IsDomain A] [ValuationRing A] [Algebra A F] [IsFractionRing A F]

def divides (A : Type u) [CommRing A] [Algebra A F] (a b : F) :=
  ∃ x : A, b = algebraMap A F x * a

theorem comparable (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A]
    [Algebra A F] [IsFractionRing A F] (a b : F) :
    divides A a b ∨ divides A b a := by
  by_cases ha : a = 0
  · exact Or.inr ⟨0,by rw [ha,map_zero,zero_mul]⟩
  by_cases hb : b = 0
  · exact Or.inl ⟨0,by rw [hb,map_zero,zero_mul]⟩
  rcases ValuationRing.isInteger_or_isInteger A (b / a) with ⟨x,hx⟩|⟨x,hx⟩
  · exact Or.inl ⟨x,(div_eq_iff ha).mp hx.symm⟩
  rw [inv_div] at hx
  exact Or.inr ⟨x,(div_eq_iff hb).mp hx.symm⟩

omit [IsDomain A] [ValuationRing A] [IsFractionRing A F] in
theorem divides.trans {x y z : F} (hx : divides A x y) (hy : divides A y z) :
    divides A x z := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨b*a,by rw [map_mul,mul_assoc]⟩

omit [Fintype ι] in
theorem pivot (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A]
    [Algebra A F] [IsFractionRing A F] (v : ι → F) (s : Finset ι) (hs : s.Nonempty) :
    ∃ l ∈ s, ∀ i ∈ s, divides A (v l) (v i) := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert a s _ ih =>
    have ha : divides A (v a) (v a) := ⟨1,by rw [map_one,one_mul]⟩
    by_cases he : s.Nonempty
    · obtain ⟨b,hb,hb'⟩ := ih he
      rcases comparable A (v a) (v b) with h|h
      · refine ⟨a,mem_insert_self _ _,fun i hi ↦ ?_⟩
        rcases mem_insert.mp hi with rfl|hi
        · exact ha
        exact h.trans (hb' i hi)
      refine ⟨b,mem_insert_of_mem hb,fun i hi ↦ ?_⟩
      rcases mem_insert.mp hi with rfl|hi
      · exact h
      exact hb' i hi
    refine ⟨a,mem_insert_self _ _,fun i hi ↦ ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact ha
    exact (he ⟨i,hi⟩).elim

end BUFM.Reduction.IntegralFlags

end
end


-- Positive.IntegralRowChange
section



/-! # Elementary row operations before extending scalars -/
noncomputable section
namespace BUFM.Reduction.IntegralFlags
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Finset
variable {A : Type u} [CommRing A] {F : Type v} [Field F] {ι : Type w}
    [Fintype ι] [LinearOrder ι]

def adjust (l : ι) (c : ι → A) : Matrix ι ι A :=
  Matrix.of fun i j ↦ if j = l then c i else 0

theorem adjust_entry (l : ι) (c : ι → A) (X : Matrix ι ι A) (i j : ι) :
    (adjust l c * X) i j = c i * X l j := by
  simp [Matrix.mul_apply, adjust, ite_mul]

theorem squared (l : ι) (c : ι → A) (hc : c l = 0) :
    adjust l c * adjust l c = 0 := by
  ext i j
  simp [adjust_entry,show adjust l c l j = 0 from by simp [adjust,hc]]

def rows (l : ι) (c : ι → A) (hc : c l = 0) : GL ι A :=
  ⟨1-adjust l c,1+adjust l c,
    by rw [sub_mul,one_mul,mul_add,mul_one,squared l c hc,add_zero,add_sub_cancel_right],
    by rw [add_mul,one_mul,mul_sub,mul_one,squared l c hc,sub_zero,sub_add_cancel]⟩

def swapRows (A : Type u) [CommRing A] (σ : Equiv.Perm ι) : GL ι A :=
  ⟨Pattern.perm σ.symm,Pattern.perm σ,Pattern.perm_reverse σ.symm,Pattern.perm_reverse σ⟩

theorem row_value (f : A →+* F) (l : ι) (c : ι → A) (hc : c l = 0)
    (σ : Equiv.Perm ι) (X : GL ι F) (i j : ι) :
    (GeneralLinearGroup.map f (swapRows A σ * rows l c hc) * X).val i j =
      X.val (σ i) j - f (c (σ i)) * X.val l j := by
  have hp : f.mapMatrix (Pattern.perm σ.symm) = Pattern.perm σ.symm := by
    ext a b
    simp [RingHom.mapMatrix_apply, Pattern.perm]
  have hr : f.mapMatrix (adjust l c) = adjust l (f ∘ c) := by
    ext a b
    simp [RingHom.mapMatrix_apply,adjust,apply_ite f]
  have hm (Y : Matrix ι ι F) : ((Pattern.perm σ.symm : Matrix ι ι F) * Y) i j = Y (σ i) j := by
    simp [Matrix.mul_apply,Pattern.perm,← Equiv.apply_eq_iff_eq_symm_apply,ite_mul]
  change ((f.mapMatrix ((Pattern.perm σ.symm : Matrix ι ι A) * (1 - adjust l c)) : Matrix ι ι F) * X.val) i j = _
  rw [map_mul,hp,Matrix.mul_assoc,hm,map_sub,map_one,hr,
    Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,adjust_entry]
  rfl

end BUFM.Reduction.IntegralFlags

end
end


-- Positive.IntegralTriangularization
section



/-! # Integral triangularization by left multiplication -/
noncomputable section
namespace BUFM.Reduction.IntegralFlags
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Finset
variable {A : Type u} [CommRing A] {F : Type v} [Field F] {ι : Type w}
    [Fintype ι] [LinearOrder ι]

variable [IsDomain A] [ValuationRing A] [Algebra A F] [IsFractionRing A F]

omit [Fintype ι] in
theorem after_swap {i l b : ι} (hil : i ≤ l) (h : i ≤ b) :
    i ≤ Equiv.swap i l b := by
  rw [Equiv.swap_apply_def]
  split
  · exact hil
  split
  · exact le_rfl
  exact h

theorem at_column (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A]
    [Algebra A F] [IsFractionRing A F] (s : GL ι F) (i : ι) :
    ∃ g : GL ι A, (∀ b > i, (GeneralLinearGroup.map (algebraMap A F) g * s).val b i = 0) ∧
      ∀ a, a < i → (∀ b > a, s.val b a = 0) →
        ∀ b > a, (GeneralLinearGroup.map (algebraMap A F) g * s).val b a = 0 := by
  let T := univ.filter (i ≤ ·)
  obtain ⟨l,hl,hx⟩ := pivot A (fun m ↦ s.val m i) T
    ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have hil : i ≤ l := (mem_filter.mp hl).2
  have ex (m : ι) : ∃ x : A, (m = l → x = 0) ∧
      (i ≤ m → m ≠ l → s.val m i = algebraMap A F x * s.val l i) := by
    by_cases hm : i ≤ m ∧ m ≠ l
    · obtain ⟨x,h⟩ := hx m (mem_filter.mpr ⟨mem_univ _,hm.1⟩)
      exact ⟨x,fun e ↦ (hm.2 e).elim,fun _ _ ↦ h⟩
    exact ⟨0,fun _ ↦ rfl,fun h hn ↦ (hm ⟨h,hn⟩).elim⟩
  choose c hc using ex
  let σ := Equiv.swap i l
  refine ⟨swapRows A σ * rows l c ((hc l).1 rfl), fun b hb ↦ ?_,fun a ha h b hb ↦ ?_⟩
  · have hn : σ b ≠ l := fun he ↦ hb.ne' (σ.injective (he.trans (Equiv.swap_apply_left i l).symm))
    rw [row_value, sub_eq_zero]
    exact (hc _).2 (after_swap hil hb.le) hn
  have hs : a < σ b := by
    unfold σ
    rw [Equiv.swap_apply_def]
    split
    · exact lt_of_lt_of_le ha hil
    split
    · exact ha
    exact hb
  rw [row_value,h _ hs,h _ (lt_of_lt_of_le ha hil),mul_zero,sub_zero]

theorem triangularize (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A]
    [Algebra A F] [IsFractionRing A F] (s : GL ι F) (I : Finset ι) :
    ∃ g : GL ι A, ∀ a ∈ I, ∀ b > a,
      (GeneralLinearGroup.map (algebraMap A F) g * s).val b a = 0 := by
  induction I using Finset.induction_on_max with
  | h0 => exact ⟨1,by simp⟩
  | step i I hi ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨h,hh,ht⟩ := at_column A (GeneralLinearGroup.map (algebraMap A F) g*s) i
    refine ⟨h*g,fun a ha ↦ ?_⟩
    rw [map_mul,mul_assoc]
    rcases mem_insert.mp ha with rfl|ha
    · exact hh
    exact ht a (hi a ha) (hg _ ha)

theorem iwasawa (p : ℕ) : IwasawaGL.{u} p := by
  intro V m s
  letI : LinearOrder (Fin m) := {
    Fin.instLinearOrder with
    toDecidableEq := instDecidableEqFin m
    compare_eq_compareOfLessAndEq := by
      have e : instDecidableEqFin m = (Fin.instLinearOrder (n := m)).toDecidableEq :=
        Subsingleton.elim _ _
      intro a b
      rw [e]
      exact Fin.instLinearOrder.compare_eq_compareOfLessAndEq a b }
  obtain ⟨g,hg⟩ := triangularize (ι := Fin m) (F := FractionRing V.D) V.D s univ
  exact ⟨g⁻¹,GeneralLinearGroup.map (algebraMap V.D (FractionRing V.D)) g * s,
    fun i j h ↦ hg j (mem_univ j) i (lt_of_not_ge h),by rw [map_inv,inv_mul_cancel_left]⟩

end BUFM.Reduction.IntegralFlags

end
end


-- Positive.LiftNormalizedModel
section




/-! # Embedding a normalization into a prescribed algebraically closed field -/
noncomputable section
namespace BUFM.Reduction.FiniteDVR
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Geometry Curves
variable {R S L : Type u} [CommRing R] [CommRing S] [Field L]
    {p : ℕ} {f : R →+* S}

theorem over_normalization [IsDomain R] [IsAlgClosed L] (N : FiniteNormalization R)
    {b : R →+* L} (hb : Function.Injective b) :
    ∃ j : FractionRing N.A →+* L, ∀ x : R, j (algebraMap N.A _ (N.v x)) = b x := by
  letI := N.v.toAlgebra
  letI := b.toAlgebra
  haveI : FaithfulSMul R N.A := (faithfulSMul_iff_algebraMap_injective _ _).mpr N.birational.inj
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hb
  haveI : Algebra.IsIntegral R N.A := ⟨N.finite.to_isIntegral⟩
  let a : N.A →ₐ[R] L := IsAlgClosed.lift
  have ha : a.toRingHom.comp N.v = b := a.comp_algebraMap
  have hi := integral_injective N.finite.to_isIntegral
    (f := a.toRingHom) (show Function.Injective _ from ha.symm ▸ hb)
  refine ⟨IsFractionRing.lift hi,fun x ↦ ?_⟩
  rw [IsFractionRing.lift_algebraMap]
  exact a.commutes x

theorem dvr_above [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsLocalRing S]
    [IsNoetherianRing S] [IsIntegrallyClosed S] (hf : f.Finite)
    (hi : Function.Injective f) : IsDiscreteValuationRing S :=
  discrete (dim_finite hf) (not_field hi hf.to_isIntegral (IsDiscreteValuationRing.not_a_field _))

theorem model [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharP (ResidueField R) p] [IsDomain S]
    [IsAlgClosed L] (h₀ : Patch.CompleteFinite.{u}) (h₁ : Normalizations.{u})
    (hf : f.Finite) {b : S →+* L} (hb : Function.Injective b)
    (hi : Function.Injective f) :
    ∃ (W : Curves.Valuation.{u} p) (g : S →+* W.D) (j : FractionRing W.D →+* L),
      Function.Injective g ∧ IsLocalHom (g.comp f) ∧
        ∀ x : S, j (algebraMap W.D _ (g x)) = b x := by
  obtain ⟨hl,hc⟩ := h₀ _ hf
  haveI : IsNoetherianRing S := by
    letI := f.toAlgebra
    haveI : Module.Finite R S := hf
    exact IsNoetherianRing.of_finite R _
  haveI := finite_residue hf
  obtain ⟨N⟩ := h₁ S
  haveI := dvr_above (N.finite.comp hf) (N.birational.inj.comp hi)
  haveI := is_local (N.finite.comp hf).to_isIntegral
  haveI : CharP (ResidueField N.A) p :=
    charP_of_injective_ringHom (ResidueField.map (N.v.comp f)).injective p
  obtain ⟨j,hj⟩ := over_normalization N hb
  exact ⟨{ D := N.A },N.v,j,N.birational.inj,inferInstance,hj⟩

end BUFM.Reduction.FiniteDVR

end
end


-- Positive.AdjoinAlgebraicSet
section


/-! # Integral coefficient extensions without a separability assumption -/
noncomputable section
namespace BUFM.Reduction.FiniteDVR
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Geometry Curves
variable {R S L : Type u} [CommRing R] [CommRing S] [Field L]
    {p : ℕ} {f : R →+* S}

theorem extensions (h₀ : Patch.CompleteFinite.{u}) (h₁ : Normalizations.{u}) (p : ℕ) :
    FiniteExtensions.{u} p := by
  intro V T ht
  haveI : Algebra.IsAlgebraic V.D (closedField V) :=
    IsFractionRing.comap_isAlgebraic_iff (K := FractionRing V.D) |>.mpr inferInstance
  have hi : Function.Injective (algebraMap V.D (closedField V)) :=
    (algebraMap (FractionRing V.D) (closedField V)).injective.comp
      (IsFractionRing.injective V.D _)
  obtain ⟨B,hB,r,hr,h⟩ := integral_model (R := V.D) T ht
  have hb : Function.Injective B.val.toRingHom := Subtype.val_injective
  have hV : Function.Injective (algebraMap V.D B) := fun x y e ↦ hi (congrArg B.val e)
  obtain ⟨W,g,j,hg,hl,hj⟩ := model (p := p) h₀ h₁ hB hb hV
  refine ⟨W,g.comp (algebraMap V.D B),j,hg.comp hV,hl,?_,contains hi hr h g j hj⟩
  exact RingHom.ext fun x ↦ hj (algebraMap V.D B x)

end BUFM.Reduction.FiniteDVR

end
end


-- Positive.CompactInertia
section


/-! # Closedness and compactness of the arithmetic inertia groups -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
universe u
variable {K : Type u} [Field K]

theorem closed_inertia (w : RootIdeal K) : IsClosed (inertia w : Set (GK K)) := by
  apply isClosed_of_closure_subset
  intro g hg
  apply inert_eq.mpr
  intro x
  obtain ⟨U,hu,hm,he⟩ := open_apply g x
  obtain ⟨h,hh,hg'⟩ := mem_closure_iff.mp hg U hu hm
  rw [← he h hh]
  exact inert_eq.mp hg' x

theorem compact_inertia [CharZero K] (w : RootIdeal K) : CompactSpace (inertia w) := by
  haveI := Reduction.compact_galois (K := K)
  exact isCompact_iff_compactSpace.mp (closed_inertia w).isCompact

end BUFM.Primes

end
end
