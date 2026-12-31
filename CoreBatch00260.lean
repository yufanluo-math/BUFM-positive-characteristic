import CoreBatch00255
import CoreBatch00113
import CoreBatch00127
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import CoreBatch00243
import CoreBatch00195
import CoreBatch00190
import CoreBatch00105


-- Positive.KernelFactors
section


/-! # Splitting off a single local factor of the retained kernel -/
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

namespace Levels

def others (S : Levels P L ι) (k : J) : Subgroup (ProductGroup L ι) :=
  kernelGroup S.χ ⊓ (project L ι k).ker

theorem enter_level {g : localGL L ι k} (hg : g ∈ S.localLevel k) :
    enter L ι k g ∈ kernelGroup S.χ := by
  rcases hg with ⟨_,⟨u,hu,rfl⟩,rfl⟩
  change S.χ u = 1 at hu
  have hi : enter L ι k (project L ι k u.val) ∈ S.U := by
    apply (S.membership _).mpr
    intro i
    rw [enter,MonoidHom.mulSingle_apply]
    by_cases he : i = k
    · subst i
      rw [Pi.mulSingle_eq_same]
      exact entries u k
    rw [Pi.mulSingle_eq_of_ne he]
    exact Place.ordinary_one _
  apply kernel_mem (χ := S.χ) ⟨_,hi⟩
  funext ⟨i,a⟩
  by_cases he : i = k
  · subst i
    obtain ⟨x,hx⟩ := (entries u k).1 a
    have hd : (enter L ι k (project L ι k u.val) k).val a a = x.val.val := by
      rw [enter,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same]
      exact hx
    rw [S.read _ _ _ x hd,← S.read u _ _ x hx,hu]
  have hd : (enter L ι k (project L ι k u.val) i).val a a = 1 := by
    rw [enter,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_of_ne he,Units.val_one,Matrix.one_apply_eq]
  rw [S.read _ _ _ 1 hd,map_one,map_one]
  rfl

theorem other_commute (g : S.others k) (x : localGL L ι k) :
    Commute g.val (enter L ι k x) := by
  change g.val * enter L ι k x = _
  funext i
  rw [Pi.mul_apply,Pi.mul_apply,enter,MonoidHom.mulSingle_apply]
  by_cases he : i = k
  · subst i
    rw [show g.val k = 1 from g.prop.2,one_mul,mul_one]
  rw [Pi.mulSingle_eq_of_ne he,one_mul,mul_one]

theorem split_kernel (k : J) (g : kernelGroup S.χ) :
    ∃ (v : S.others k) (x : S.localLevel k), g.val = v.val * enter L ι k x.val := by
  let x : S.localLevel k := ⟨_,g.val,g.prop,rfl⟩
  refine ⟨⟨g.val * (enter L ι k x.val)⁻¹,
    (kernelGroup S.χ).mul_mem g.prop ((kernelGroup S.χ).inv_mem (enter_level x.prop)),?_⟩,
    x,(inv_mul_cancel_right _ _).symm⟩
  change project L ι k (g.val * (enter L ι k x.val)⁻¹) = 1
  rw [map_mul,map_inv,project_enter]
  exact mul_inv_cancel _
end Levels

end BUFM.Control.Panel

end
end


-- Positive.FixOtherLevels
section



/-! # The local representation with the other compact subgroups fixed -/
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


variable {F W Z : Type u} [Field F] [AddCommGroup W] [Module F W]
    (S : Levels P L ι) (k : J) (R : ProductGroup L ι →* Module.End F W)
    {b : (Z → F) →ₗ[F] W}
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 150000
namespace Levels

abbrev awaySpace := FixSpace (R.comp (S.others k).subtype)

theorem inside_stable (g : localGL L ι k) (v : S.awaySpace k R) :
    R (enter L ι k g) v.val ∈ S.awaySpace k R := by
  intro u
  change R u.val (R (enter L ι k g) v.val) = _
  rw [← Module.End.mul_apply,← map_mul,(other_commute u g).eq,map_mul,Module.End.mul_apply,
    show R u.val v.val = v.val from v.prop u]

def inside : localGL L ι k →* Module.End F (S.awaySpace k R) where
  toFun g := ((R (enter L ι k g)).comp (S.awaySpace k R).subtype).codRestrict _
    (S.inside_stable k R g)
  map_one' := by
    ext v
    change R (enter L ι k 1) v.val = v.val
    rw [map_one,map_one,Module.End.one_apply]
  map_mul' g h := by
    ext v
    change R (enter L ι k (g*h)) v.val = R (enter L ι k g) (R (enter L ι k h) v.val)
    rw [map_mul,map_mul,Module.End.mul_apply]

theorem inside_apply (g : localGL L ι k) (v : S.awaySpace k R) :
    (S.inside k R g v).val = R (enter L ι k g) v.val := rfl

variable {S R} (h : FixedChart (R.comp (kernelGroup S.χ).subtype) b)

def insideBasis (h : FixedChart (R.comp (kernelGroup S.χ).subtype) b) :
    (Z → F) →ₗ[F] S.awaySpace k R :=
  b.codRestrict _ fun v g ↦ h.fixed v ⟨_,g.prop.1⟩

include h in
theorem insideChart : FixedChart ((S.inside k R).comp (S.localLevel k).subtype)
    (insideBasis k h) := by
  refine ⟨fun _ _ he ↦ h.inj (congrArg Subtype.val he), le_antisymm ?_ ?_⟩
  · rintro _ ⟨v,rfl⟩ g
    exact Subtype.ext (h.fixed v ⟨_,enter_level g.prop⟩)
  · intro v hv
    have hall : v.val ∈ FixSpace (R.comp (kernelGroup S.χ).subtype) := by
      intro g
      obtain ⟨u,x,he⟩ := split_kernel k g
      have ht : R (enter L ι k x.val) v.val = v.val := congrArg Subtype.val (hv x)
      change R g.val v.val = v.val
      rw [he,map_mul,Module.End.mul_apply,ht]
      exact v.prop u
    obtain ⟨z,hz⟩ := h.onto hall
    exact ⟨z,Subtype.ext hz⟩

end Levels

end BUFM.Control.Panel

end
end


-- Positive.OddPolarization
section



/-! # Totally odd polarization in the bilinear and matrix conventions -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Polynomial
universe u v w
set_option maxHeartbeats 260000

variable {G : Type u} [Group G] {F : Type v} [Field F]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {a b N : ℕ}
    {r : G →* Matrix ι ι F} {σ : G →* G} {μ ν : G → F} {ε ξ χ : G →* Fˣ}

open LinearMap

/-- The bilinear relation of BLGGT, §2.1, at one real place of the
maximal totally real subfield. -/
structure SymmetricPolarization (σ : G →* G) (μ : G → F) (r : G →* Matrix ι ι F) where
  B : LinearMap.BilinForm F (ι → F)
  perfect : B.Nondegenerate
  symm : B.IsSymm
  relation : ∀ g x y, B (r g *ᵥ x) (r (σ g) *ᵥ y) = μ g * B x y

namespace SymmetricPolarization
variable (h : SymmetricPolarization σ μ r)

def gram : GL ι F :=
  GeneralLinearGroup.mkOfDetNeZero (BilinForm.toMatrix' h.B)
    (nondegenerate_iff_det_ne_zero.mp h.perfect.toMatrix')

theorem symmetric : h.gram.valᵀ = h.gram.val := by
  ext i j
  change BilinForm.toMatrix' h.B j i = BilinForm.toMatrix' h.B i j
  rw [BilinForm.toMatrix'_apply,BilinForm.toMatrix'_apply,h.symm.eq]

theorem formula (g : G) :
    (r g)ᵀ * h.gram.val * r (σ g) = μ g • h.gram.val := by
  apply Matrix.toBilin'.injective
  change toBilin' ((r g)ᵀ * BilinForm.toMatrix' h.B * r (σ g)) =
    toBilin' (μ g • BilinForm.toMatrix' h.B)
  rw [← toBilin'_comp,map_smul,toBilin'_toMatrix']
  exact LinearMap.ext₂ (h.relation g)

theorem inverse : h.gram.invᵀ = h.gram.inv := by
  apply h.gram.isUnit.mul_right_cancel
  calc
    _ = h.gram.invᵀ * h.gram.valᵀ := by rw [h.symmetric]
    _ = _ := by rw [← transpose_mul,h.gram.val_inv,transpose_one,h.gram.inv_val]

include h in
theorem form : Form σ μ r := by
  refine ⟨h.gram⁻¹,h.inverse,fun g ↦ ?_⟩
  change r (σ g) = h.gram.inv * (μ g • (r g⁻¹)ᵀ) * h.gram.val
  have w := congrArg (fun M ↦ (r g⁻¹)ᵀ * M) (h.formula g)
  dsimp only at w
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,← map_mul,mul_inv_cancel,
    map_one,transpose_one,one_mul] at w
  rw [Matrix.mul_assoc,Matrix.smul_mul,← Matrix.mul_smul,← w,← Matrix.mul_assoc,
      h.gram.inv_val,one_mul]

end SymmetricPolarization
end BUFM.Isobaric

end
end


-- Positive.DiscreteRanks
section





/-! # The shape of an isobaric sum and the two individual Galois inputs -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Polynomial
universe u v w
set_option maxHeartbeats 1200000


variable {G ι F : Type u} [Group G] [Field F] [Fintype ι] [DecidableEq ι]
    {σ : G →* G} {ε ξ : G →* Fˣ}

structure Ranks (ι : Type u) where
  A : Type u
  [finite : Fintype A]
  [dec : DecidableEq A]
  a : A → ℕ
  b : A → ℕ
  positive : ∀ i, 0 < a i
  length_pos : ∀ i, 0 < b i
  e : ι ≃ Index (fun i ↦ a i*b i)

attribute [instance] Ranks.finite Ranks.dec

variable [TopologicalSpace G] [TopologicalSpace F]

/-- The first factor is a regular algebraic cuspidal representation
after the angular twist. The second is the one-dimensional algebraic
correction. -/
structure Pair (σ : G →* G) (ε : G →* Fˣ) (a b N : ℕ) where
  s : G →* Matrix (Fin a) (Fin a) F
  ψ : G →* Fˣ
  rankOne : a = 1 → ∀ g, s (σ g) = s g⁻¹
  polarization : 1 < a → Nonempty (SymmetricPolarization σ (power ε (1-a)) s)
  norm : ∀ g, ψ (σ g)*ψ g = ε g ^ twiceShift a b N
  cusp : Continuous s
  character : Continuous (values ψ)
  simple : CompletelyReducible s

namespace Ranks

variable (D : Ranks ι)

abbrev Choices (σ : G →* G) (ε : G →* Fˣ) :=
  ∀ i : D.A, Pair σ ε (D.a i) (D.b i) (Fintype.card ι)

def packet (P : D.Choices σ ε) (ξ : G →* Fˣ) (U : GL ι F) :=
  tensor (values ξ)
    (basis U (discrete ε (fun i ↦ (P i).s) (fun i ↦ (P i).ψ) D.b D.e))

def realize (P : D.Choices σ ε) (ξ : G →* Fˣ) (U : GL ι F) :
    Spectrum σ ε ξ (D.packet P ξ U) where
  A := D.A
  a := D.a
  b := D.b
  positive := D.positive
  length_pos := D.length_pos
  s i := (P i).s
  ψ i := (P i).ψ
  rankOne i := (P i).rankOne
  sign i h := ((P i).polarization h).some.form
  norm i := (P i).norm
  e := D.e
  U := U
  realization := rfl

end Ranks

end BUFM.Isobaric

end
end


-- Positive.ArchimedeanExponents
section


/-! # Infinitesimal character of a full discrete sum -/
noncomputable section
namespace BUFM.Isobaric.Ranks
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {ι S : Type u} {D : Ranks ι} [Fintype ι]

def index (D : Ranks ι) (i : D.A) (k : Fin (D.a i)) (j : Fin (D.b i)) : ι :=
  D.e.symm ⟨i,finProdFinEquiv (k,j)⟩

def first (D : Ranks ι) (i : D.A) : Fin (D.b i) := ⟨0,D.length_pos i⟩

omit [Fintype ι] in
theorem index_injective (D : Ranks ι) (i : D.A) (j : Fin (D.b i)) :
    Function.Injective (fun k ↦ D.index i k j) := by
  intro a b he
  have h : finProdFinEquiv (a,j) = finProdFinEquiv (b,j) :=
    (Sigma.mk.inj (D.e.symm.injective he)).2.eq
  exact congrArg Prod.fst (finProdFinEquiv.injective h)

/-- Exponents are doubled. The infinitesimal character at each
embedding is that of the trivial algebraic representation. -/
structure InfinityType (D : Ranks ι) (S : Type u) where
  exponent : S → ∀ i, Fin (D.a i) → ℤ
  order : S → ι ≃ Fin (Fintype.card ι)
  regular : ∀ s i k (j : Fin (D.b i)),
    exponent s i k + 2*(j.val:ℤ) - (D.b i - 1 : ℤ) =
      (Fintype.card ι:ℤ) - 1 - 2*(order s (D.index i k j)).val
  sign : S → ℤ
  signed : ∀ s, sign s = 1 ∨ sign s = -1

end BUFM.Isobaric.Ranks

end
end


-- Positive.SegmentsAndPieces
section



/-! # The two block decompositions of a discrete parameter -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000

open Isobaric
variable {a b : ℕ} [DecidableEq A] {d : A → ℕ}

def pieces (F : Type u) [Field F] (e : ι ≃ Index d) :
    Packing (fun i ↦ Fin (d i)) ι F where
  block := (reindexAlgEquiv F F e.symm).toRingEquiv.toRingHom.comp
    (blockDiagonal'RingHom _ F)
  scalar x M := sum_scalar M x
  slot := e
  entries v := by
    change (blockDiagonal' (fun i ↦ diagonal (v i))).submatrix e e = _
    rw [blockDiagonal'_diagonal,submatrix_diagonal_equiv]
    rfl

def segmentMap (F : Type u) [Field F] (a b : ℕ) :
    Packing (fun _ : Fin b ↦ Fin a) (Fin (a*b)) F where
  block := (reindexAlgEquiv F F (finProdFinEquiv (m:=a) (n:=b))).toRingEquiv.toRingHom.comp
    (blockDiagonalRingHom (Fin a) (Fin b) F)
  scalar x M := by
    change (blockDiagonal (x • M)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm = _
    rw [blockDiagonal_smul]
    rfl
  slot k := ⟨(finProdFinEquiv.symm k).2,(finProdFinEquiv.symm k).1⟩
  entries v := by
    change (blockDiagonal (fun i ↦ diagonal (v i))).submatrix finProdFinEquiv.symm
      finProdFinEquiv.symm = _
    rw [blockDiagonal_diagonal,submatrix_diagonal_equiv]
    rfl

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.MembersOfStrings
section


/-! # Indexing the direct sum by the individual twists -/
noncomputable section
namespace BUFM.Isobaric.Ranks
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {ι S : Type u} {D : Ranks ι} [Fintype ι]

abbrev Members (D : Ranks ι) := Σ i : D.A, Fin (D.b i)
abbrev width (D : Ranks ι) (u : D.Members) := D.a u.1

omit [Fintype ι]
theorem index_surjective (D : Ranks ι) (x : ι) :
    ∃ i k j, D.index i k j = x := by
  obtain ⟨⟨i,a⟩,rfl⟩ := D.e.symm.surjective x
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  exact ⟨i,k,j,rfl⟩

def unroll (D : Ranks ι) (x : Index (fun i ↦ D.a i * D.b i)) : Index D.width :=
  let i := x.1
  let y : Fin (D.a i) × Fin (D.b i) := finProdFinEquiv.symm x.2
  ⟨⟨i,y.2⟩,y.1⟩

def readIndex (D : Ranks ι) (x : ι) : Index D.width := D.unroll (D.e x)

theorem read_index (D : Ranks ι) (i : D.A) (k : Fin (D.a i)) (j : Fin (D.b i)) :
    D.readIndex (D.index i k j) = ⟨⟨i,j⟩,k⟩ := by
  rw [readIndex,index,Equiv.apply_symm_apply]
  exact congrArg (fun y : Fin (D.a i) × Fin (D.b i) ↦
    (⟨⟨i,y.2⟩,y.1⟩ : Index D.width)) (finProdFinEquiv.symm_apply_apply (k,j))

def spread (D : Ranks ι) : ι ≃ Index D.width where
  toFun := D.readIndex
  invFun x := D.index x.1.1 x.2 x.1.2
  left_inv x := by
    obtain ⟨i,k,j,rfl⟩ := D.index_surjective x
    rw [D.read_index]
  right_inv x := by
    rcases x with ⟨⟨i,j⟩,k⟩
    exact D.read_index i k j

theorem spread_index (D : Ranks ι) (i : D.A) (k : Fin (D.a i)) (j : Fin (D.b i)) :
    D.spread (D.index i k j) = ⟨⟨i,j⟩,k⟩ := D.read_index i k j

end BUFM.Isobaric.Ranks

end
end


-- Positive.WeilOfDiscreteSum
section



/-! # Local monodromy of every member of a discrete string -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000

open Isobaric
variable {d l : A → ℕ} {a b : ℕ} (π : H →* G) (ε : G →* Fˣ)

def shifted (ψ : G →* Fˣ) (χ : Fin a → H →* F) (j : Fin b) (k : Fin a) : H →* F :=
  (values (ε^j.val)).comp π * ((values ψ).comp π * χ k)

def segmentModel (b : ℕ) (ψ : G →* Fˣ)
    {s : G →* Matrix (Fin a) (Fin a) F} {χ : Fin a → H →* F}
    (D : Model E (s.comp π) χ) :
    Model E ((reorder finProdFinEquiv (speh b ε (tensor (values ψ) s))).comp π)
      (segment (b:=b) (shifted π ε ψ χ)) :=
  (segmentMap F a b).sum (fun j ↦
    (D.character ((values ψ).comp π)).character ((values (ε^j.val)).comp π))

variable [DecidableEq A] {s₀ : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) F}
    {c₀ : ∀ i, Fin (d i) → H →* F}

def discreteModel (ψ : A → G →* Fˣ) (e : ι ≃ Index (fun i ↦ d i * l i))
    (D : ∀ i, Model E ((s₀ i).comp π) (c₀ i)) :
    Model E ((discrete ε s₀ ψ l e).comp π)
      (arrange e (fun i ↦ shifted π ε (ψ i) (c₀ i))) :=
  (pieces F e).sum (fun i ↦ segmentModel π ε (l i) (ψ i) (D i))

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.WeilNormalization
section


/-! # Cancellation of the angular twist on each element of the local Weil group -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000

open Isobaric
variable {d l : A → ℕ} {a b n : ℕ} {π : H →* G} {ε η : G →* Fˣ}
    {x : Fin a → H → F} {u w₀ : H → Fˣ} {z : Fin a → H →* F}

theorem normalized (ha : 0 < a) (hn : 0 < n)
    (hc : ∀ g, ε (π g) = ((w₀ g)^2)⁻¹)
    (hm : ∀ k g, z k g = ((w₀ g)^(a-1) * u g).val * x k g)
    (hp : ∀ g, η (π g) = correcting a b n (w₀ g) (u g)) (j : Fin b) (k : Fin a) (g : H) :
    shifted π ε η z j k g =
      ((w₀ g)^(n-1)).val * localString b (w₀ g) (fun i ↦ x i g) j k := by
  change ((ε^j.val) (π g)).val * ((η (π g)).val * z k g) = _ *
    ((stringScalar b j (w₀ g)).val * x k g)
  rw [MonoidHom.pow_apply,hc,hp,hm,← mul_assoc,← mul_assoc,← mul_assoc,
    ← Units.val_mul,← Units.val_mul,← Units.val_mul]
  exact congrArg (fun c : Fˣ ↦ c.val * x k g)
    ((mul_assoc _ _ _).trans (recombine ha hn (w₀ g) (u g) j))

theorem base_one (s : G →* Matrix ι ι F) : basis (1 : GL ι F) s = s := by
  ext g : 1
  change (1 : Matrix ι ι F) * s g * 1 = s g
  rw [one_mul,mul_one]

theorem twist_one (s : G →* Matrix ι ι F) : tensor (values (1 : G →* Fˣ)) s = s := by
  ext g : 1
  exact one_smul F (s g)

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.FlattenWeilBlocks
section


/-! # Entrywise comparison of the two direct-sum orderings -/
noncomputable section
namespace BUFM.Isobaric.Ranks
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {ι S : Type u} {D : Ranks ι} [Fintype ι]

variable {F : Type u} [Field F] (D : Ranks ι)

def row (M : ∀ i : D.A, Fin (D.b i) → Matrix (Fin (D.a i)) (Fin (D.a i)) F)
    (i : D.A) : Matrix (Fin (D.a i * D.b i)) (Fin (D.a i * D.b i)) F :=
  (blockDiagonal (M i)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

omit [Fintype ι] in
theorem flatten (M : ∀ i : D.A, Fin (D.b i) → Matrix (Fin (D.a i)) (Fin (D.a i)) F)
    (x y : ι) :
    blockDiagonal' (D.row M) (D.e x) (D.e y) =
    blockDiagonal' (fun t : D.Members ↦ M t.1 t.2) (D.spread x) (D.spread y) := by
  obtain ⟨i,k,j,rfl⟩ := D.index_surjective x
  obtain ⟨i',k',j',rfl⟩ := D.index_surjective y
  rw [D.spread_index,D.spread_index,index,index,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  by_cases h : i = i'
  · subst i'
    rw [blockDiagonal'_apply_eq,row,submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    by_cases l : j = j'
    · subst j'
      rw [blockDiagonal_apply_eq,blockDiagonal'_apply_eq]
    rw [blockDiagonal_apply_ne _ _ _ l,blockDiagonal'_apply_ne _ _ _
      (show (⟨i,j⟩ : D.Members) ≠ ⟨i,j'⟩ from fun he ↦ l (Sigma.mk.inj he).2.eq)]
  rw [blockDiagonal'_apply_ne _ _ _ h,blockDiagonal'_apply_ne _ _ _
    (show (⟨i,j⟩ : D.Members) ≠ ⟨i',j'⟩ from fun he ↦ h (Sigma.mk.inj he).1)]

end BUFM.Isobaric.Ranks

end
end


-- Positive.PacketAsSingleSum
section



/-! # A single indexed direct sum on any subgroup of the CM group -/
noncomputable section
namespace BUFM.Isobaric.Ranks
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {ι S : Type u} {D : Ranks ι} [Fintype ι]

open Patch.Monodromy.Expansion
variable {F G H : Type u} [Field F] [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace F]
    [DecidableEq ι] {σ : G →* G} {ε : G →* Fˣ} (P : D.Choices σ ε) (π : H →* G)

def member (u : D.Members) : H →* Matrix (Fin (D.width u)) (Fin (D.width u)) F :=
  tensor (values ((ε.comp π) ^ u.2.val))
    (tensor (values ((P u.1).ψ.comp π)) ((P u.1).s.comp π))

theorem one_sum : (D.packet P 1 1).comp π = orthogonal D.spread (member P π) := by
  rw [packet,twist_one,base_one]
  ext g x y
  exact D.flatten (fun i j ↦ (ε (π g) ^ j.val).val •
    ((P i).ψ (π g)).val • (P i).s (π g)) x y

theorem one_sum_order (e : ι ≃ Fin (Fintype.card ι)) :
    reorder e ((D.packet P 1 1).comp π) = orthogonal (e.symm.trans D.spread) (member P π) := by
  rw [one_sum]
  rfl

end BUFM.Isobaric.Ranks

end
end


-- Positive.AngularParity
section


/-! # Regularity and algebraicity of every cuspidal twist -/
noncomputable section
namespace BUFM.Isobaric.Ranks
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {ι S : Type u} {D : Ranks ι} [Fintype ι]

namespace InfinityType
variable (T : InfinityType D S)

def offset (D : Ranks ι) (i : D.A) := twiceShift (D.a i) (D.b i) (Fintype.card ι)

def angular (s : S) (i : D.A) : ℤ :=
  if 2 ∣ offset D i then 0 else T.sign s

def correction (s : S) (i : D.A) : ℤ :=
  (T.angular s i - offset D i) / 2

def weight (s : S) (i : D.A) (k : Fin (D.a i)) : ℤ :=
  (T.order s (D.index i k (D.first i))).val - T.correction s i

theorem correction_eq (s : S) (i : D.A) :
    2 * T.correction s i = T.angular s i - offset D i := by
  have h := T.signed s
  unfold correction angular
  split <;> omega

theorem weight_eq (s : S) (i : D.A) (k : Fin (D.a i)) :
    2 * T.weight s i k = (D.a i:ℤ) - 1 - (T.exponent s i k + T.angular s i) := by
  have hp := T.regular s i k (D.first i)
  have hu := T.correction_eq s i
  have hz : (D.first i).val = 0 := rfl
  rw [offset,shift] at hu
  unfold weight
  omega

theorem string_weight (s : S) (i : D.A) (k : Fin (D.a i)) (j : Fin (D.b i)) :
    T.weight s i k + T.correction s i - j.val = (T.order s (D.index i k j)).val := by
  have h := T.regular s i k j
  have h₀ := T.regular s i k (D.first i)
  have hz : (D.first i).val = 0 := rfl
  unfold weight
  omega

theorem distinct (s : S) (i : D.A) : Function.Injective (T.weight s i) := by
  intro a b h
  unfold weight at h
  exact D.index_injective i (D.first i) ((T.order s).injective
    (Fin.ext (Int.ofNat_inj.mp (sub_left_inj.mp h))))

end InfinityType

end BUFM.Isobaric.Ranks

end
end


-- Positive.AlgebraicTwistCriteria
section


/-! # Regular algebraicity in the corrected cuspidal rank -/
noncomputable section
namespace BUFM.Isobaric.Ranks
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {ι S : Type u} {D : Ranks ι} [Fintype ι]

namespace InfinityType
variable (Y : D.InfinityType S)

/-- The corrected infinitesimal character is regular and belongs
to the algebraic lattice in the cuspidal rank. -/
def RegularAlgebraic (i : D.A) : Prop :=
  ∀ s, Function.Injective (fun k ↦ Y.exponent s i k + Y.angular s i) ∧
    ∀ k, ∃ m : ℤ, Y.exponent s i k + Y.angular s i = D.a i - 1 - 2*m

def AlgebraicCorrection (i : D.A) : Prop :=
  ∀ s, ∃ m : ℤ, Y.angular s i - offset D i = 2*m

theorem regular_algebraic (i : D.A) : Y.RegularAlgebraic i := by
  intro s
  refine ⟨fun k l e ↦ Y.distinct s i ?_,fun k ↦ ⟨Y.weight s i k,?_⟩⟩
  · have a := Y.weight_eq s i k
    have b := Y.weight_eq s i l
    dsimp only at e
    rw [e] at a
    omega
  have a := Y.weight_eq s i k
  omega

theorem algebraic_correction (i : D.A) : Y.AlgebraicCorrection i :=
  fun s ↦ ⟨Y.correction s i,(Y.correction_eq s i).symm⟩

def pull {S' : Type u} (e : S' → S) : D.InfinityType S' where
  exponent s := Y.exponent (e s)
  order s := Y.order (e s)
  regular s := Y.regular (e s)
  sign s := Y.sign (e s)
  signed s := Y.signed (e s)

end InfinityType

end BUFM.Isobaric.Ranks

end
end


-- Positive.PolarizationUnderChange
section


/-! # Transport of the odd polarization on each constituent -/
noncomputable section
namespace BUFM.Isobaric
open Matrix Module
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {G F : Type u} [Group G] [Field F] {n : ℕ}
    {r s : G →* Matrix (Fin n) (Fin n) F}

variable {σ : G →* G} {μ : G → F}

def SymmetricPolarization.rebase (h : SymmetricPolarization σ μ r) (U : GL (Fin n) F) :
    SymmetricPolarization σ μ (basis U r) where
  B := h.B.comp U.inv.mulVecLin U.inv.mulVecLin
  perfect := by
    intro x hx
    have hu : U.inv *ᵥ x = 0 := by
      apply h.perfect
      intro y
      have e := hx (U.val *ᵥ y)
      rwa [LinearMap.BilinForm.comp_apply,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
        U.inv_val,one_mulVec] at e
    have e := congrArg (fun v ↦ U.val *ᵥ v) hu
    simpa only [mulVec_mulVec,U.val_inv,one_mulVec,mulVec_zero] using e
  symm := fun x y ↦ h.symm.eq _ _
  relation := by
    intro g x y
    have eq (a : G) (z : Fin n → F) :
        U.inv *ᵥ (basis U r a *ᵥ z) = r a *ᵥ (U.inv *ᵥ z) := by
      change U.inv *ᵥ ((U.val * r a * U.inv) *ᵥ z) = _
      rw [mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,U.inv_val,Matrix.one_mul]
    simp only [LinearMap.BilinForm.comp_apply,mulVecLin_apply,eq]
    exact h.relation _ _ _

end BUFM.Isobaric

end
end


-- Positive.OrderingCompactEntries
section


/-! # Ordering the infinitesimal character from the occurrence of all its weights -/
noncomputable section
namespace BUFM.Isobaric.Ranks
universe u v
set_option maxHeartbeats 2800000
variable {ι : Type u} [Fintype ι] {D : Ranks ι} {N : ℕ}

/-- Doubled infinitesimal character of the trivial algebraic representation. -/
def compactEntry (N : ℕ) (k : Fin N) : ℤ := N - 1 - 2*(k.val:ℤ)

theorem different_entries : Function.Injective (compactEntry N) := by
  intro k l he
  unfold compactEntry at he
  apply Fin.ext
  omega

theorem read_entries {x : ι → ℂ}
    (h : ∀ k : Fin (Fintype.card ι), ∃ a, x a = (compactEntry _ k : ℂ)) :
    ∃ p : ι ≃ Fin (Fintype.card ι), ∀ a, x a = (compactEntry _ (p a) : ℂ) := by
  choose f hf using h
  have hi : Function.Injective f := by
    intro k l hk
    apply different_entries
    apply Int.cast_injective (α:=ℂ)
    rw [← hf,← hf,hk]
  let t := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,Fintype.card_fin _⟩)
  refine ⟨t.symm,?_⟩
  intro a
  exact (congrArg x (t.apply_symm_apply a)).symm.trans (hf (t.symm a))

end BUFM.Isobaric.Ranks

end
end


-- Positive.CompactExponentsAreIntegral
section


/-! # Recovering all doubled cuspidal exponents from the compact infinitesimal character -/
noncomputable section
namespace BUFM.Isobaric.Ranks
universe u v
set_option maxHeartbeats 2800000
variable {ι : Type u} [Fintype ι] {D : Ranks ι} {N : ℕ}

variable {Z : Type v}

def stepAt (D : Ranks ι) (i : D.A) (j : Fin (D.b i)) : ℤ :=
  2*(j.val:ℤ) - (D.b i - 1 : ℤ)

def shiftedValue (D : Ranks ι) (x : ∀ i, Fin (D.a i) → ℂ) (a : ι) : ℂ :=
  let y := D.readIndex a
  2 * x y.1.1 y.2 + (D.stepAt y.1.1 y.1.2 : ℂ)

omit [Fintype ι] in
theorem value_at_index (D : Ranks ι) (x : ∀ i, Fin (D.a i) → ℂ)
    (i : D.A) (k : Fin (D.a i)) (j : Fin (D.b i)) :
    D.shiftedValue x (D.index i k j) = 2 * x i k + (D.stepAt i j : ℂ) := by
  unfold shiftedValue
  rw [D.read_index]

/-- Containment of the infinitesimal character as a set of complex
numbers suffices. The constituents can have arbitrary complex exponents. -/
def Covers (D : Ranks ι) (x : Z → ∀ i, Fin (D.a i) → ℂ) : Prop :=
  ∀ s, ∀ k : Fin (Fintype.card ι), ∃ a, D.shiftedValue (x s) a = (compactEntry _ k : ℂ)

theorem Covers.integral {x : Z → ∀ i, Fin (D.a i) → ℂ} (h : D.Covers x) :
    ∃ (e : Z → ∀ i, Fin (D.a i) → ℤ) (p : Z → ι ≃ Fin (Fintype.card ι)),
      (∀ s i k, (e s i k : ℂ) = 2 * x s i k) ∧
      ∀ s i k (j : Fin (D.b i)), e s i k + 2*(j.val:ℤ) - (D.b i - 1 : ℤ) =
        (Fintype.card ι:ℤ) - 1 - 2*(p s (D.index i k j)).val := by
  choose p hp using fun s ↦ read_entries (h s)
  let e := fun s i k ↦ compactEntry _ (p s (D.index i k (D.first i))) - D.stepAt i (D.first i)
  have he : ∀ s i k, (e s i k : ℂ) = 2 * x s i k := by
    intro s i k
    dsimp [e]
    rw [Int.cast_sub,← hp,value_at_index,add_sub_cancel_right]
  refine ⟨e,p,he,?_⟩
  intro s i k j
  change _ = compactEntry _ (p s (D.index i k j))
  rw [add_sub_assoc]
  change e s i k + D.stepAt i j = _
  apply Int.cast_injective (α:=ℂ)
  rw [Int.cast_add,he,← value_at_index,hp]

end BUFM.Isobaric.Ranks

end
end
