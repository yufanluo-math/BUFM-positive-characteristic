import CoreBatch00336
import BUFM.TorsionDeterminant
import BUFM.TriangularBasis


-- Positive.FiniteFlagProjection
section


/-! # Closedness on target charts via the finite tensor product -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

namespace Variety
variable {V : Variety o B} {W : Variety o A}

namespace Restricts
variable {v : B →+* A} {π : W.Y → V.Y} (h : Restricts V W v π)
include h

theorem image_on_open (hW : W.Covered) (H : Chart V) (P : Product H.j v) (t : Set W.Y) :
    V.family H.j H.U ⁻¹' (π '' t) =
      PrimeSpectrum.comap P.j '' (W.family P.b (change P.j H.U) ⁻¹' t) := by
  ext q
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨E,_,a,U,rfl⟩ := hW.representative y
    obtain ⟨f,hf,hv,ht⟩ := H.through (a.comp v) U q ((h a U).symm.trans he)
    obtain ⟨g,hj,hb⟩ := P.lift f a hv.symm
    refine ⟨kernelPoint g,?_,?_⟩
    · change W.family _ _ _ ∈ t
      rw [W.natural]
      subst f
      exact Set.mem_of_eq_of_mem (W.point_congr hb ht) hy
    · rw [← kernelPoint_comp,hj,hf]
  rintro ⟨z,hz,rfl⟩
  refine ⟨_,hz,?_⟩
  obtain ⟨E,_,g,rfl⟩ := generic_point z
  rw [W.natural,← kernelPoint_comp,V.natural]
  refine (h _ _).trans (V.point_congr ?_ (transition.refl _ _))
  exact congrArg g.comp P.triangle

theorem closed (hV : V.Covered) (hW : W.Covered) (hv : v.Finite) : IsClosedMap π := by
  intro t ht
  apply hV.closed_of_charts
  intro H
  obtain ⟨P⟩ := exists_product H.j v hv
  rw [h.image_on_open hW H P]
  exact PrimeSpectrum.isClosedMap_comap_of_isIntegral _ P.finite.to_isIntegral _
    (ht.preimage (W.family _ _).continuous)

end Restricts

end Variety

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.FullFlagsOnProduct
section


/-! # The product of flags over the finite affine base -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

namespace Product
variable {P : Product l s} {Q : Product l s'}

variable (P) (V : Variety o P.D)

def flags : FlagSpace o l s where
  Y := V.Y
  P := P.projection V.P
  point d := V.pt (P.pair d.comp) d.U
  over := by
    intro E _ d
    change Ideal.comap P.j (V.P.atPoint _) = _
    rw [V.over_pt,RingHom.comap_ker,P.left]
  basis := by
    intro E _ d e hu ha ht
    apply V.point_congr _ ht
    exact P.factors _ _ ((P.left _).trans hu) ((P.right _).trans ha)
  extend := by
    intro E E' _ _ d f
    rw [← P.natural d.comp f (d.map f).comp]
    exact V.extend _ _ _
  specialize := by
    intro T E E' _ _ _ _ d f g hf
    rw [← P.natural d.comp f (d.map f).comp,← P.natural d.comp g (d.map g).comp]
    exact V.specialize _ _ _ _ hf

def openChart (H : Variety.Chart V) : FrameOpen o l s where
  A := H.D
  j := H.j.comp P.j
  b := H.j.comp P.b
  equality := congrArg H.j.comp P.triangle
  ft := H.ft.comp P.finite.finiteType
  U := H.U
  separated := by
    intro Λ _ _ _ f g hu ha ht
    exact H.mono _ _ (P.unique _ _ hu ha) ht
  localPoint := by
    intro Λ _ _ _ u a W h g hu ha ht
    have hg : g.comp H.j = (residue Λ).comp (P.pair h) :=
      (P.factors (congrArg (residue Λ).comp h) _ hu ha).trans
        (P.natural h _ _).symm
    obtain ⟨f,hf,he,hU⟩ := H.lift _ _ g hg ht
    exact ⟨f,(congrArg (fun t ↦ RingHom.comp t P.j) hf).trans (P.left h),
      (congrArg (fun t ↦ RingHom.comp t P.b) hf).trans (P.right h),he,hU⟩

end Product

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.CoveredProductFlags
section


/-! # Trivializations and finite restriction maps over two scalar bases -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

namespace Product
variable {P : Product l s} {Q : Product l s'}

variable (P) (V : Variety o P.D)

def trivialization (H : Variety.Chart V) : Trivialization (P.flags V) where
  C := P.openChart V H
  incl := V.family H.j H.U
  emb := H.emb
  atField := by
    intro E _ f
    let d := (P.openChart V H).tautological.map f
    exact (V.natural H.j H.U f).trans (V.point_congr (P.factors d.comp _ rfl rfl) (transition.refl _ _))
  chart := by
    intro E _ d q he
    obtain ⟨f,hf,hj,ht⟩ := H.through (P.pair d.comp) d.U q he
    exact ⟨f,hf,(congrArg (fun t ↦ RingHom.comp t P.j) hj).trans (P.left _),
      (congrArg (fun t ↦ RingHom.comp t P.b) hj).trans (P.right _),ht⟩

theorem covers (hV : V.Covered) : (P.flags V).Covered := by
  intro x
  obtain ⟨H,h⟩ := hV x
  exact ⟨P.trivialization V H,h⟩

def comparison (Q : Product l s') (W : Variety o Q.D) (hV : V.Covered) (hW : W.Covered)
    (v : S →+* A) (h : v.comp s = s') : BaseChange (P.flags V) (Q.flags W) v := by
  apply Classical.choice
  obtain ⟨k,hk,hj,hb⟩ := P.base_change Q h
  obtain ⟨π,hπ⟩ := hW.exists_restriction V k
  have hm : Variety.Restricts V W k π := hπ
  refine ⟨⟨h,π,hm.continuous hW,?_,fun _ ↦ hm.closed hV hW hk⟩⟩
  intro E _ d
  refine (hm _ _).trans (V.point_congr ?_ (transition.refl _ _))
  apply P.factors
  · rw [RingHom.comp_assoc,hj,Q.left];rfl
  · rw [RingHom.comp_assoc,hb,← RingHom.comp_assoc,Q.right];rfl

end Product

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.IncidenceFromProjectivity
section


/-! # From ordinary projectivity to the incidence theorem over two local bases -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

/-- Ordinary projectivity and the affine charts of the complete flag
variety of a free module, for a finite list of flags over one base.
There is no incidence ideal, coefficient ring, or change of base here. -/
def Projectivity : Prop :=
  ∀ {B ι J : Type w} [CommRing B] [IsNoetherianRing B] [Fintype ι] [DecidableEq ι] [Finite J]
    (o : J → Index ι), ∃ V : Variety o B, V.Covered

structure Model (o : J → Index ι) (l : K →+* R) (s : K →+* S) where
  P : Product l s
  V : Variety o P.D
  covered : V.Covered

def model [Finite J] [IsNoetherianRing R] (h : Projectivity.{u})
    (o : J → Index ι) (l : K →+* R) (s : K →+* S) (hs : s.Finite) : Model o l s := by
  apply Classical.choice
  obtain ⟨P⟩ := exists_product l s hs
  obtain ⟨V,hV⟩ := h (B := P.D) o
  exact ⟨⟨P,V,hV⟩⟩

theorem Projectivity.flags (h : Projectivity.{u}) : FullFlags.{u} := by
  intro K R ι J _ _ _ _ _ _ _ o l
  let D {S : Type u} [CommRing S] (s : K →+* S) (hs : s.Finite) := model h o l s hs
  refine ⟨⟨fun s hs ↦ (D s hs).P.flags (D s hs).V,
    fun s hs ↦ (D s hs).P.covers _ (D s hs).covered,?_⟩⟩
  intro S A _ _ s s' hs ha v hv
  exact (D s hs).P.comparison _ (D s' ha).P _ (D s hs).covered (D s' ha).covered v hv

theorem Projectivity.incidence (h : Projectivity.{u}) (c : Completion.AtMaximal.{u}) :
    ProjectiveFlags.{u} := FlagSpace.incidence h.flags c

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.FlagUnitriangular
section




/-! # Unrestricted lower unitriangular representatives of a complete flag -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter


def Reduced (o : Index ι) (M : Matrix ι ι R) : Prop :=
  ∀ i j, rankOf o i ≤ rankOf o j → M i j = (1 : Matrix ι ι R) i j

namespace Reduced

theorem unit (h : Reduced o L) : IsUnit L := by
  rw [Matrix.isUnit_iff_isUnit_det,← det_transpose]
  have ht : On (upper (rankOf o)) L.transpose := by
    intro i j he
    have hn : j ≠ i := fun e ↦ he (le_of_eq (congrArg (rankOf o) e.symm))
    rw [transpose_apply,h j i (le_of_not_ge he),one_apply_ne hn]
  rw [AtP.unipotent_det o ht (fun i ↦ (h i i le_rfl).trans (one_apply_eq i))]
  exact isUnit_one

theorem principal (h : Reduced o L) (j : ι) :
    Reduced o (corner (rankOf o) L j) := by
  intro i k hik
  rw [corner_apply]
  split
  · exact h i k hik
  rfl

theorem factor (h : Reduced o L) (N : Matrix ι ι R) (j : ι) :
    corner (rankOf o) (L*N) j = corner (rankOf o) L j * corner (rankOf o) N j := by
  ext i k
  by_cases hi : rankOf o i ≤ rankOf o j
  · rw [corner_apply,if_pos hi,Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [corner_apply,if_pos hi,corner_apply]
    split
    · rfl
    next ht =>
      have hl := lt_of_le_of_lt hi (lt_of_not_ge ht)
      rw [h i t hl.le,one_apply_ne (fun e ↦ hl.ne (congrArg (rankOf o) e)),
        zero_mul,zero_mul]
  rw [Matrix.mul_apply]
  simp only [corner_apply, if_neg hi]
  rw [← show ((1 : Matrix ι ι R) * corner (rankOf o) N j) i k =
    (1 : Matrix ι ι R) i k by rw [one_mul,corner_apply,if_neg hi]]
  rfl

end Reduced

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagCornerCriterion
section


/-! # The principal minor criterion for the standard affine cell -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter


def Good (o : Index ι) (M : Matrix ι ι R) : Prop :=
  ∀ j, IsUnit (corner (rankOf o) M j)

theorem upper_diagonal {U : GL ι E} (h : On (upper (rankOf o)) U.val) (i : ι) :
    U.val i i ≠ 0 := by
  have he := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit)
  have ht : (U.val.submatrix o.symm o.symm).BlockTriangular id := by
    intro i j hij
    apply h
    change ¬(o (o.symm i)).val ≤ (o (o.symm j)).val
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact not_le.mpr hij
  rw [← det_submatrix_equiv_self o.symm,det_of_upperTriangular ht] at he
  simpa only [submatrix_apply,Equiv.symm_apply_apply] using
    Finset.prod_ne_zero_iff.mp he (o i) (Finset.mem_univ _)

theorem upper_good {U : GL ι E} (h : On (upper (rankOf o)) U.val) : Good o U.val := by
  intro j
  apply Patch.triangular_unit (o:=o)
  · intro i k hn
    rw [corner_apply]
    split
    · exact h i k hn
    exact one_apply_ne (fun e ↦ hn (le_of_eq (congrArg (rankOf o) e)))
  intro i
  rw [corner_apply]
  split
  · exact upper_diagonal h _
  rw [one_apply_eq]
  exact one_ne_zero

theorem test {U V : GL ι E} (h : Reduced o U.val) (ht : On (upper (rankOf o)) (U.inv*V.val)) :
    Good o V.val := by
  let W := U⁻¹ * V
  have he : V.val = U.val * W.val := congrArg Units.val (mul_inv_cancel_left U V).symm
  intro j
  rw [he,h.factor]
  exact (h.principal j).unit.mul (upper_good (U:=W) ht j)

theorem corner_map (o : Index ι) (f : R →+* T) (M : Matrix ι ι R) (j : ι) :
    f.mapMatrix (corner (rankOf o) M j) = corner (rankOf o) (f.mapMatrix M) j := by
  ext i k
  change f (corner _ M _ i k) = _
  rw [corner_apply,corner_apply]
  split
  · rfl
  by_cases h : i = k <;> simp [one_apply,h]

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagCornerSolution
section


/-! # Normalized columns from the principal corners over any commutative ring -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

namespace Good
variable (h : Good o M)

def solve : Matrix ι ι R := Matrix.of fun i j ↦ (h j).unit.inv i j

theorem product (i j : ι) :
    (if (rankOf o) i ≤ (rankOf o) j then (M*h.solve) i j else h.solve i j) =
      (1 : Matrix ι ι R) i j := by
  let A := (h j).unit
  have he : (corner (rankOf o) M j * A.inv) i j = (1 : Matrix ι ι R) i j := by
    rw [← (h j).unit_spec]
    exact Matrix.ext_iff.mpr A.val_inv i j
  rw [Matrix.mul_apply] at he
  by_cases h' : (rankOf o) i ≤ (rankOf o) j
  · rw [if_pos h',Matrix.mul_apply]
    simpa only [corner_apply,if_pos h',solve,of_apply,A] using he
  · rw [if_neg h']
    have he' : ((1 : Matrix ι ι R) * A.inv) i j = (1 : Matrix ι ι R) i j := by
      rw [Matrix.mul_apply]
      simpa only [corner_apply,if_neg h'] using he
    rw [one_mul] at he'
    exact he'

theorem upper_shape : On (upper (rankOf o)) h.solve := by
  intro i j hn
  have he := h.product i j
  rw [if_neg hn,one_apply_ne (fun e ↦ hn (le_of_eq (congrArg (rankOf o) e)))] at he
  exact he

theorem reduced : Reduced o (M*h.solve) := by
  intro i j hij
  simpa only [if_pos hij] using h.product i j

theorem invertible : IsUnit h.solve := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have he := (Matrix.isUnit_iff_isUnit_det _).mp h.reduced.unit
  rw [det_mul] at he
  exact isUnit_of_mul_isUnit_right he

theorem identify {U : Matrix ι ι R} (hu : On (upper (rankOf o)) U)
    (he : ∀ i j, (rankOf o) i ≤ (rankOf o) j → (M * U) i j = (1 : Matrix ι ι R) i j) :
    U = h.solve := by
  ext i j : 1
  let A := (h j).unit
  have hh (k) : (corner (rankOf o) M j * U) k j = (1 : Matrix ι ι R) k j := by
    rw [Matrix.mul_apply]
    by_cases h' : (rankOf o) k ≤ (rankOf o) j
    · simpa only [Matrix.mul_apply,corner_apply,if_pos h'] using he k j h'
    · simp only [corner_apply,if_neg h']
      rw [← Matrix.mul_apply,one_mul,hu k j h',one_apply_ne
        (fun e : k = j ↦ h' (le_of_eq (congrArg (rankOf o) e)))]
  have ha : (A.inv * (corner (rankOf o) M j * U)) i j = (A.inv * (1 : Matrix ι ι R)) i j := by
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [hh]
  rw [← mul_assoc,← (h j).unit_spec,
    show A.inv * (h j).unit.val = 1 from A.inv_val,one_mul,mul_one] at ha
  exact ha

end Good

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagRowPermutations
section


/-! # Row permutations indexing the affine opens -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter


variable (R) (σ : Equiv.Perm ι)

def rowMat : Matrix ι ι R := Matrix.of fun i j ↦ (1 : Matrix ι ι R) (σ i) j

variable {R}
theorem on_row (M : Matrix ι ι R) (i j : ι) : (rowMat R σ * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply]
  exact (Matrix.ext_iff.mpr (Matrix.one_mul M)) (σ i) j

variable (R)

def rows : GL ι R where
  val := rowMat R σ
  inv := rowMat R σ.symm
  val_inv := by
    ext i j
    rw [on_row,rowMat,of_apply,Equiv.symm_apply_apply]
  inv_val := by
    ext i j
    rw [on_row,rowMat,of_apply,Equiv.apply_symm_apply]

variable {R}

theorem rows_apply (M : GL ι R) (i j : ι) :
    (rows R σ * M).val i j = M.val (σ i) j := on_row σ M.val i j

theorem rows_map (f : R →+* T) :
    GeneralLinearGroup.map f (rows R σ) = rows T σ := by
  apply Units.ext
  ext i j
  change f ((1 : Matrix ι ι R) (σ i) j) = (1 : Matrix ι ι T) (σ i) j
  simp only [one_apply,apply_ite f,map_one,map_zero]

theorem shifted {M N : GL ι R} (L : GL ι R) :
    (L*M).inv * (L*N).val = M.inv*N.val := by
  change (((L*M)⁻¹ * (L*N)).val) = (M⁻¹ * N).val
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagFreeCoordinates
section


/-! # Independent coordinates on a full flag cell -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter


theorem reduced_unique {U V : GL ι R} (hu : Reduced o U.val) (hv : Reduced o V.val)
    (ht : On (upper (rankOf o)) (U.inv * V.val)) : U = V := by
  have hm : Good o U.val := fun j ↦ (hu.principal j).unit
  have hone : (1 : Matrix ι ι R) = hm.solve :=
    hm.identify (identity (upper_order _)) (by rw [Matrix.mul_one]; exact hu)
  have he := hm.identify ht (by rw [← Matrix.mul_assoc,U.val_inv,Matrix.one_mul]; exact hv)
  rw [← hone] at he
  apply Units.ext
  have ha := congrArg (U.val * ·) he
  dsimp only at ha
  rw [← Matrix.mul_assoc,U.val_inv,Matrix.one_mul,Matrix.mul_one] at ha
  exact ha.symm

def low (o : Index ι) (x : Roots (rankOf o) → R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if h : rankOf o j < rankOf o i then x ⟨(j,i),h⟩
    else (1 : Matrix ι ι R) i j

theorem is_low (o : Index ι) (x : Roots (rankOf o) → R) : Reduced o (low o x) := by
  intro i k h
  rw [low,of_apply,dif_neg (not_lt.mpr h)]

def rep (o : Index ι) (x : Roots (rankOf o) → R) : GL ι R := (is_low o x).unit.unit

theorem read_rep (o : Index ι) (x : Roots (rankOf o) → R) (k : Roots (rankOf o)) :
    (rep o x).val k.val.2 k.val.1 = x k := by
  change low o x k.val.2 k.val.1 = _
  rw [low,of_apply,dif_pos k.prop]

theorem rep_injective (o : Index ι) : Function.Injective (rep (R:=R) o) := by
  intro x y h
  funext k
  rw [← read_rep o x k,h,read_rep]

theorem unpack {U : GL ι R} (hu : Reduced o U.val) :
    rep o (fun k ↦ U.val k.val.2 k.val.1) = U := by
  apply Units.ext
  ext i j
  unfold rep
  rw [IsUnit.unit_spec,low,of_apply]
  split
  · rfl
  next h => exact (hu i j (le_of_not_gt h)).symm

theorem rep_map (o : Index ι) (x : Roots (rankOf o) → R) (f : R →+* T) :
    GeneralLinearGroup.map f (rep o x) = rep o (f ∘ x) := by
  apply Units.ext
  ext i j
  change f (low o x i j) = low o (f ∘ x) i j
  rw [low,of_apply,low,of_apply]
  split
  · rfl
  simp only [one_apply,apply_ite f,map_one,map_zero]

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagCellFrames
section


/-! # A chart for a product of flags and uniqueness over test rings -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}


theorem representative_reduced (o : Index ι) (x : Roots (rankOf o) → R) :
    Reduced o (rep o x).val := is_low o x

def representatives (d : J → Index ι) (σ : J → Equiv.Perm ι) (x : Slots d → R) :
    Frames J ι R :=
  fun j ↦ (rows R (σ j))⁻¹ * rep (d j) (fun k ↦ x ⟨j,k⟩)

theorem row_rep (j : J) :
    rows R (σ j) * representatives d σ x j = rep (d j) (fun k ↦ x ⟨j,k⟩) :=
  mul_inv_cancel_left _ _

theorem change_rep (d : J → Index ι) (σ : J → Equiv.Perm ι) (x : Slots d → R) (f : R →+* T) :
    change f (representatives d σ x) = representatives d σ (f ∘ x) := by
  funext j
  rw [change, representatives,map_mul,map_inv,rows_map,rep_map]
  rfl

theorem unique_rep (h : transition d (representatives d σ x) (representatives d σ y)) :
    x = y := by
  funext k
  rcases k with ⟨j,k⟩
  have hm := h j
  rw [representatives,representatives,shifted] at hm
  have he := reduced_unique (U:=rep (d j) (fun k ↦ x ⟨j,k⟩))
    (V:=rep (d j) (fun k ↦ y ⟨j,k⟩)) (representative_reduced _ _) (representative_reduced _ _) hm
  exact congrFun (rep_injective (d j) he) k

def Within (d : J → Index ι) (σ : J → Equiv.Perm ι) (U : Frames J ι R) : Prop :=
  ∀ j, Good (d j) (rows R (σ j) * U j).val

theorem within_of_transition {U : Frames J ι E} {x : Slots d → E}
    (h : transition d (representatives d σ x) U) : Within d σ U := by
  intro j
  apply test (U:=rep (d j) (fun k ↦ x ⟨j,k⟩)) (representative_reduced _ _)
  rw [← row_rep (σ:=σ) (x:=x),shifted]
  exact h j

theorem Within.exists_coords (h : Within d σ U) :
    ∃ x, transition d U (representatives d σ x) := by
  let D (j : J) := rows R (σ j) * U j
  let L (j : J) := D j * (h j).invertible.unit
  have hl (j) : Reduced (d j) (L j).val := (h j).reduced
  refine ⟨fun k ↦ (L k.1).val k.2.val.2 k.2.val.1,fun j ↦ ?_⟩
  rw [← shifted (rows R (σ j)),row_rep,unpack (hl j)]
  change On _ ((D j).inv * ((D j).val * (h j).solve))
  rw [← Matrix.mul_assoc,Units.inv_val,Matrix.one_mul]
  exact (h j).upper_shape

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagOpenDenominator
section


/-! # The product of the principal minors of a tuple of reordered frames -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}


variable [Fintype J]

def denominator (d : J → Index ι) (σ : J → Equiv.Perm ι) (U : Frames J ι R) : R :=
  ∏ j, ∏ k, (corner (rankOf (d j)) (rows R (σ j) * U j).val k).det

theorem within_iff : Within d σ U ↔ IsUnit (denominator d σ U) := by
  simp only [Within,Good,Matrix.isUnit_iff_isUnit_det,denominator,IsUnit.prod_iff,
    Finset.mem_univ,forall_true_left]

theorem denominator_map (d : J → Index ι) (σ : J → Equiv.Perm ι)
    (U : Frames J ι R) (f : R →+* T) :
    f (denominator d σ U) = denominator d σ (change f U) := by
  rw [denominator,denominator,map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [RingHom.map_det,corner_map]
  have he : f.mapMatrix (rows R (σ j) * U j).val =
      (rows T (σ j) * change f U j).val := by
    change (GeneralLinearGroup.map f _).val = _
    rw [map_mul,rows_map]
    rfl
  rw [he]

theorem within_map (d : J → Index ι) (σ : J → Equiv.Perm ι)
    (U : Frames J ι R) (f : R →+* T) :
    Within d σ (change f U) ↔ IsUnit (f (denominator d σ U)) := by
  rw [within_iff,denominator_map]

theorem lift_within [IsLocalRing R] [IsNoetherianRing R]
    {x : Slots d → ResidueField R}
    (h : transition d (representatives d σ x) (change (residue R) U)) :
    ∃ y, transition d (representatives d σ y) U := by
  have hu := (within_map d σ U (residue R)).mp (within_of_transition h)
  rw [isUnit_iff_ne_zero,residue_ne_zero_iff_isUnit] at hu
  obtain ⟨y,hy⟩ := (within_iff.mpr hu).exists_coords
  exact ⟨y,hy.symm⟩

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagAffineTests
section


/-! # Basic opens tested on a frame over a field -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}


abbrev Coord (d : J → Index ι) (B : Type u) [CommRing B] := MvPolynomial (Slots d) B

def locusTest (d : J → Index ι) (b : B →+* E) (U : Frames J ι E)
    (σ : J → Equiv.Perm ι) : Set (Coord d B) :=
  {P | ∃ x, transition d U (representatives d σ x) ∧ eval₂Hom b x P ≠ 0}

theorem unchanged {U V : Frames J ι E} (b : B →+* E) (ht : transition d U V) :
    locusTest d b U = locusTest d b V := by
  funext σ
  ext P
  exact ⟨fun ⟨x,hx,h⟩ ↦ ⟨x, ht.symm.trans hx,h⟩,fun ⟨x,hx,h⟩ ↦ ⟨x, ht.trans hx,h⟩⟩

theorem eval_test {U : Frames J ι E} {x : Slots d → E} (b : B →+* E)
    (P : Coord d B) (h : transition d U (representatives d σ x)) :
    P ∈ locusTest d b U σ ↔ eval₂Hom b x P ≠ 0 := by
  refine ⟨fun ⟨y,hy,ht⟩ ↦ ?_,fun hn ↦ ⟨x,h,hn⟩⟩
  rw [unique_rep (h.symm.trans hy)]
  exact ht

omit [DecidableEq ι] in
theorem compose_eval (b : B →+* T) (x : Slots d → T) (f : T →+* R) :
    f.comp (eval₂Hom b x) = eval₂Hom (f.comp b) (f ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  intro k
  simp

theorem compose_frames (f : T →+* R) (g : R →+* E) (U : Frames J ι T) :
    change g (change f U) = change (g.comp f) U := rfl

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagClearDenominators
section


/-! # Polynomial nonvanishing tests after localization at the product of principal minors -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}


variable [Fintype J]

theorem test_implies_nonzero (b : B →+* T) (U : Frames J ι T)
    (f : T →+* E) (P : Coord d B)
    (h : P ∈ locusTest d (f.comp b) (change f U) σ) :
    f (denominator d σ U) ≠ 0 := by
  obtain ⟨x,hx,-⟩ := h
  exact isUnit_iff_ne_zero.mp ((within_map _ _ _ f).mp (within_of_transition hx.symm))

omit [Fintype J] in
theorem pull_test (b : B →+* T) (U : Frames J ι T) (P : Coord d B)
    (i : T →+* A) {x : Slots d → A}
    (hx : transition d (change i U) (representatives d σ x))
    (g : A →+* E) :
    P ∈ locusTest d ((g.comp i).comp b) (change (g.comp i) U) σ ↔
      g (eval₂Hom (i.comp b) x P) ≠ 0 := by
  have h := hx.map g
  rw [compose_frames,change_rep] at h
  rw [eval_test _ P h]
  change _ ↔ (g.comp (eval₂Hom (i.comp b) x)) P ≠ 0
  rw [compose_eval]
  rfl

theorem clear (d : J → Index ι) (b : B →+* T) (U : Frames J ι T)
    (σ : J → Equiv.Perm ι) (P : Coord d B) :
    ∃ t : T, ∀ {E : Type u} [Field E] (f : T →+* E),
      P ∈ locusTest d (f.comp b) (change f U) σ ↔ f t ≠ 0 := by
  let s := denominator d σ U
  let A := Localization.Away s
  let i := algebraMap T A
  have hu := (within_map d σ U i).mpr (IsLocalization.Away.algebraMap_isUnit s)
  obtain ⟨x,hx⟩ := hu.exists_coords
  obtain ⟨n,a,he⟩ := IsLocalization.Away.surj s (eval₂Hom (i.comp b) x P)
  refine ⟨s*a,fun {E} _ f ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff]
  by_cases h : f s = 0
  · exact ⟨fun hm ↦ (test_implies_nonzero b U f P hm h).elim,fun hm ↦ (hm.1 h).elim⟩
  let g : A →+* E := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr h)
  have hg : g.comp i = f := IsLocalization.Away.lift_comp s _
  have hf := congrArg g he
  rw [map_mul,map_pow] at hf
  change _ * (g.comp i) s ^ n = g.comp i a at hf
  rw [hg] at hf
  rw [and_iff_right h,← hf,mul_ne_zero_iff,and_iff_left (pow_ne_zero n h)]
  simpa only [hg] using pull_test b U P i hx g

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagPointsByTests
section


/-! # Points of the flag variety over an affine base -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}
open Topology TopologicalSpace


structure Space (d : J → Index ι) (B : Type u) [CommRing B] where
  base : PrimeSpectrum B
  chart : (J → Equiv.Perm ι) → Set (Coord d B)
  realized : ∃ (E : Type u) (_ : Field E) (b : B →+* E) (U : Frames J ι E),
    base = kernelPoint b ∧ chart = locusTest d b U

namespace Space

theorem ext {x y : Space d B} (h : x.base = y.base) (h' : x.chart = y.chart) : x = y := by
  cases x
  cases y
  congr

def pt (d : J → Index ι) (b : B →+* E) (U : Frames J ι E) : Space d B :=
  ⟨kernelPoint b,locusTest d b U,⟨E,inferInstance,b,U,rfl,rfl⟩⟩

theorem exists_pt (x : Space d B) :
    ∃ (E : Type u) (_ : Field E) (b : B →+* E) (U : Frames J ι E), pt d b U = x := by
  obtain ⟨E,h,b,U,hb,hu⟩ := x.realized
  exact ⟨E,h,b,U,ext hb.symm hu.symm⟩

def hit (σ : J → Equiv.Perm ι) (P : Coord d B) : Set (Space d B) :=
  {x | P ∈ x.chart σ}

def subbasis (d : J → Index ι) (B : Type u) [CommRing B] : Set (Set (Space d B)) :=
  {W | (∃ U : Set (PrimeSpectrum B), IsOpen U ∧ W = base ⁻¹' U) ∨
    (∃ σ P, W = hit σ P)}

instance : TopologicalSpace (Space d B) := generateFrom (subbasis d B)

theorem cont : Continuous (base (d:=d) (B:=B)) :=
  continuous_def.mpr fun W hw ↦ isOpen_generateFrom_of_mem (g:=subbasis d B)
    (Or.inl ⟨W,hw,rfl⟩)

theorem opened (σ : J → Equiv.Perm ι) (P : Coord d B) : IsOpen (hit σ P) :=
  isOpen_generateFrom_of_mem (g:=subbasis d B) (Or.inr ⟨σ,P,rfl⟩)

instance : T0Space (Space d B) := by
  apply (t0Space_iff_inseparable _).mpr
  intro x y h
  refine ext (h.map cont).eq ?_
  funext σ
  ext P
  exact h.mem_open_iff (opened σ P)

end Space

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagFieldIndependence
section


/-! # Independence of the field representing a point of an affine scheme -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}
open Topology TopologicalSpace

namespace Space
variable [Fintype J]


theorem same_kernel (d : J → Index ι) (b : B →+* T) (U : Frames J ι T)
    {f : T →+* E} {g : T →+* F} (h : kernelPoint f = kernelPoint g) :
    pt d (f.comp b) (change f U) = pt d (g.comp b) (change g U) := by
  apply Space.ext
  · exact (kernelPoint_comp b f).trans ((congrArg (PrimeSpectrum.comap b) h).trans
      (kernelPoint_comp b g).symm)
  funext σ
  ext P
  obtain ⟨t,ht⟩ := clear d b U σ P
  refine (ht f).trans (Iff.trans ?_ (ht g).symm)
  change t ∉ (kernelPoint f).asIdeal ↔ t ∉ (kernelPoint g).asIdeal
  rw [h]

def evaluate (d : J → Index ι) (b : B →+* T) (U : Frames J ι T) (z : PrimeSpectrum T) :
    Space d B := by
  let E := (generic_point z).choose
  letI : Field E := (generic_point z).choose_spec.choose
  let f : T →+* E := (generic_point z).choose_spec.choose_spec.choose
  exact pt d (f.comp b) (change f U)

theorem on_field (d : J → Index ι) (b : B →+* T) (U : Frames J ι T) (f : T →+* E) :
    evaluate d b U (kernelPoint f) = pt d (f.comp b) (change f U) := by
  let z := kernelPoint f
  let F := (generic_point z).choose
  letI : Field F := (generic_point z).choose_spec.choose
  let g : T →+* F := (generic_point z).choose_spec.choose_spec.choose
  exact same_kernel d b U (f:=g) (g:=f)
    (generic_point z).choose_spec.choose_spec.choose_spec

theorem underlying (d : J → Index ι) (b : B →+* T) (U : Frames J ι T)
    (z : PrimeSpectrum T) :
    (evaluate d b U z).base = PrimeSpectrum.comap b z := by
  obtain ⟨E,_,f,rfl⟩ := generic_point z
  rw [on_field]
  exact kernelPoint_comp b f

end Space

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end


-- Positive.FlagContinuousFamilies
section


/-! # Continuous families of flags on spectra with arbitrary changes of base -/
noncomputable section
namespace BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas
open Matrix Pattern Ordinary IsLocalRing
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 280000

variable {R T A B K F E Λ ι J : Type u} [CommRing R] [CommRing T] [CommRing A]
    [CommRing B] [CommRing Λ] [Field K] [Field E] [Field F]
    [Fintype ι] [DecidableEq ι] {o : Index ι} {d : J → Index ι}
    {M L N : Matrix ι ι R}
open Parameter

variable {σ : J → Equiv.Perm ι} {U V W : Frames J ι R} {x y : Slots d → R}
open MvPolynomial
variable {τ : J → Equiv.Perm ι}
open Topology TopologicalSpace

namespace Space
variable [Fintype J]


theorem continuous_eval (d : J → Index ι) (b : B →+* T) (U : Frames J ι T) :
    Continuous (evaluate d b U) := by
  apply (continuous_generateFrom_iff (b:=subbasis d B)).mpr
  rintro W (⟨V,hV,rfl⟩ | ⟨σ,P,rfl⟩)
  · rw [Set.preimage_preimage,show (fun z ↦ (evaluate d b U z).base) = PrimeSpectrum.comap b from
        funext (underlying d b U)]
    exact hV.preimage (PrimeSpectrum.comap b).continuous
  obtain ⟨t,ht⟩ := clear d b U σ P
  suffices evaluate d b U ⁻¹' hit σ P = ↑(PrimeSpectrum.basicOpen t) by
    rw [this]
    exact (PrimeSpectrum.basicOpen t).isOpen
  ext z
  obtain ⟨E,_,f,rfl⟩ := generic_point z
  rw [Set.mem_preimage,on_field]
  exact ht f

def family (d : J → Index ι) (b : B →+* T) (U : Frames J ι T) :
    C(PrimeSpectrum T, Space d B) := ⟨_,continuous_eval d b U⟩

theorem at_field (d : J → Index ι) (b : B →+* E) (U : Frames J ι E) (z : PrimeSpectrum E) :
    family d b U z = pt d b U := by
  have he : z = kernelPoint (RingHom.id E) := Subsingleton.elim _ _
  rw [he]
  exact on_field d b U (RingHom.id E)

theorem natural (d : J → Index ι) (b : B →+* T) (U : Frames J ι T) (f : T →+* E) :
    family d b U (kernelPoint f) =
      family d (f.comp b) (change f U) (kernelPoint (RingHom.id E)) :=
  (on_field d b U f).trans (at_field _ _ _ _).symm

theorem basis (b : B →+* E) {U V : Frames J ι E} (h : transition d U V) :
    family d b U = family d b V := by
  ext z
  rw [at_field,at_field]
  exact Space.ext rfl (unchanged b h)

end Space

end BUFM.Incidence.FlagFamily.FlagSpace.Affine.Atlas

end
end
