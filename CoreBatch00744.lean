import CoreBatch00733
import CoreBatch00297
import BUFM.MarkedPrimes
import CoreBatch00298
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Instances.Matrix
import CoreBatch00241
import CoreBatch00315
import CoreBatch00257
import CoreBatch00313
import CoreBatch00316
import CoreBatch00255


-- Positive.LocalArtinUnits
section




/-! # Finite character form of local reciprocity on inertia -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
open Primes Ordinary AtCoefficient Topology
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {p a : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G] [Finite G]

/-- Inverse reciprocity on inertia. Normalizing an extension at a
Frobenius lift uses the unramified character of the prescribed value. -/
structure Artin (v : Place K) (w : RootIdeal K) where
  δ : inertia w →* (O v)ˣ
  quotient : IsQuotientMap δ
  kernel : ∀ {G : Type u} [CommGroup G] [Finite G] (f : decomp w →* G),
    IsLocallyConstant f → δ.ker ≤ (f.comp (AtCoefficient.incl w)).ker
  extension : ∀ {G : Type u} [CommGroup G] [Finite G] (f : (O v)ˣ →* G),
    IsLocallyConstant f → ∀ (φ : GK K), IsFrobenius w v φ →
    ∀ (s : GK K), InertiaAt w (s * φ⁻¹) →
      ∃ g : decomp w →* G, IsLocallyConstant g ∧
        (∀ x : decomp w, x.val = s → g x = 1) ∧
        g.comp (AtCoefficient.incl w) = f.comp δ

def LocalClassFieldTheory.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K] (v : Place K) (w : RootIdeal K),
    Above w v → Nonempty (Artin v w)

namespace Artin
variable (A : Artin v w)

omit [Fact p.Prime] [NumberField K] in
theorem descend (f : decomp w →* G) (hf : IsLocallyConstant f) :
    ∃ h : (O v)ˣ →* G, IsLocallyConstant h ∧
      h.comp A.δ = f.comp (AtCoefficient.incl w) := by
  let l := MonoidHom.liftOfSurjective (G₃:=G) A.δ A.quotient.surjective
  let b := (⟨_,A.kernel f hf⟩ : {a : inertia w →* G // A.δ.ker ≤ a.ker})
  have he : (l b).comp A.δ = f.comp (AtCoefficient.incl w) :=
    congrArg Subtype.val (l.symm_apply_apply b)
  refine ⟨l b,?_,he⟩
  have h : IsLocallyConstant ((l b).comp A.δ) := by
    rw [he]
    exact hf.comp_continuous (continuous_subtype_val.subtype_mk _)
  exact fun S ↦ A.quotient.isOpen_preimage.mp (h S)

omit [Fact p.Prime] [NumberField K] in
theorem torsion {x : inertia w} (h : (A.δ x)^(p^a) = 1) :
    TorsionClass p a (AtCoefficient.incl w x) := by
  intro C _ _ _ f hf
  obtain ⟨g,_,hg⟩ := A.descend f hf
  change ((f.comp (AtCoefficient.incl w)) x) ^ (p^a) = 1
  rw [← hg,MonoidHom.comp_apply,← map_pow,h,map_one]

end Artin

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CompactUnitCharacters
section



/-! # Compactness of units and locally constant extension off the units -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

theorem units_compact (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [CompactSpace M] [T2Space M] : CompactSpace Mˣ := by
  let X := {x : M × M | x.1 * x.2 = 1 ∧ x.2 * x.1 = 1}
  have hx : IsClosed X :=
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)
  haveI := isCompact_iff_compactSpace.mp hx.isCompact
  let f : X → Mˣ := fun x ↦ ⟨x.val.1,x.val.2,x.prop.1,x.prop.2⟩
  have h : Continuous f := Units.continuous_iff.mpr
    ⟨continuous_subtype_val.fst,continuous_subtype_val.snd⟩
  have hf : Function.Surjective f := fun u ↦
    ⟨⟨(u.val,u.inv),u.val_inv,u.inv_val⟩,Units.ext rfl⟩
  constructor
  rw [← Set.range_eq_univ.mpr hf]
  exact isCompact_range h

variable [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]
    [IsLocalRing R] {D : Type u} [CommGroup D]
open scoped Classical

def padded (f : Rˣ →* D) (x : R) := if h : IsUnit x then f h.unit else 1

omit [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R] [IsLocalRing R] in
theorem padded_unit (f : Rˣ →* D) (x : Rˣ) : padded f x.val = f x := by
  unfold padded
  rw [dif_pos x.isUnit]
  exact congrArg f (Units.ext rfl)

theorem pad_lc {f : Rˣ →* D} (hl : IsLocallyConstant f) :
    IsLocallyConstant (padded f) := by
  haveI := units_compact R
  intro S
  apply isClosed_compl_iff.mp
  have hu : IsClosed (f ⁻¹' Sᶜ) := (hl S).isClosed_compl
  have ho : IsClosed {x : R | ¬IsUnit x} := by
    convert (Hermitian.reduction_lc (O:=R)).isClosed_fiber 0 using 1
    ext x
    change ¬IsUnit x ↔ residue R x = 0
    rw [← residue_ne_zero_iff_isUnit,not_ne_iff]
  have he : (padded f ⁻¹' S)ᶜ = (Units.val '' (f ⁻¹' Sᶜ)) ∪
      ({x : R | ¬IsUnit x} ∩ { _x | (1 : D) ∉ S }) := by
    ext x
    by_cases hx : IsUnit x
    · obtain ⟨u,rfl⟩ := hx
      simp [padded_unit,u.isUnit,Units.ext_iff.symm]
    simp [padded,hx]
    exact fun u _ h ↦ (hx ⟨u,h⟩).elim
  rw [he]
  have hd : IsClosed { _x : R | (1 : D) ∉ S } := by
    by_cases hm : (1 : D) ∈ S <;> simp [hm]
  exact (hu.isCompact.image Units.continuous_val).isClosed.union (ho.inter hd)

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.IntegralMatrixTopology
section




/-! # Profinite general linear groups over compact totally disconnected rings -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Filter Topology
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace R] [IsTopologicalRing R]

theorem disconnected {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TotallyDisconnectedSpace Y] {f : X → Y} (hc : Continuous f) (hi : Function.Injective f) :
    TotallyDisconnectedSpace X :=
  ⟨fun _ _ h _ hx _ hy ↦ hi ((h.image f hc.continuousOn).subsingleton
    (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))⟩

theorem profinite_nonarch (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] : NonarchimedeanGroup G where
  is_nonarchimedean U hU := by
    obtain ⟨V,hV,ho,h⟩ := mem_nhds_iff.mp hU
    obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one ho h
    exact ⟨H.toOpenSubgroup,hH.trans hV⟩

theorem integral_gl_compact [CompactSpace R] [T2Space R] : CompactSpace (GL ι R) := by
  haveI : CompactSpace (Matrix ι ι R) := inferInstanceAs (CompactSpace (ι → ι → R))
  exact units_compact _

omit [IsTopologicalRing R] in
theorem integral_gl_disconnected [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (GL ι R) := by
  haveI : TotallyDisconnectedSpace (Matrix ι ι R) :=
    inferInstanceAs (TotallyDisconnectedSpace (ι → ι → R))
  exact disconnected Units.continuous_val Units.ext

theorem integral_gl_nonarch [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] :
    NonarchimedeanGroup (GL ι R) := by
  haveI : CompactSpace (GL ι R) := integral_gl_compact
  haveI : TotallyDisconnectedSpace (GL ι R) := integral_gl_disconnected
  exact profinite_nonarch _

omit [IsTopologicalRing F] [IsTopologicalRing R] in
theorem map_gl_continuous {f : R →+* F} (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map (n:=ι) f) :=
  Continuous.units_map _ (continuous_id.matrix_map hf)

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.OpenMatrixEmbedding
section


/-! # Openness of the integral group in the general linear group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Filter Topology
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace R] [IsTopologicalRing R]

variable {f : R →+* F}

omit [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace F] [IsTopologicalRing F] in
theorem lift_matrix {g : GL ι F} (hi : Function.Injective f)
    (hx : ∀ i j, g.val i j ∈ Set.range f) (hy : ∀ i j, g.inv i j ∈ Set.range f) :
    g ∈ (GeneralLinearGroup.map f).range := by
  have h (A : Matrix ι ι F) (ha : ∀ i j, A i j ∈ Set.range f) :
      ∃ x : Matrix ι ι R, f.mapMatrix x = A := by
    choose x hx using ha
    exact ⟨Matrix.of x,Matrix.ext fun i j ↦ hx i j⟩
  obtain ⟨x,hx⟩ := h _ hx
  obtain ⟨y,hy⟩ := h _ hy
  have hin : Function.Injective (f.mapMatrix (m:=ι)) := Matrix.map_injective hi
  have hxy : x*y = 1 := hin (by rw [map_mul,hx,hy,map_one,g.val_inv])
  have hyx : y*x = 1 := hin (by rw [map_mul,hx,hy,map_one,g.inv_val])
  exact ⟨⟨x,y,hxy,hyx⟩,Units.ext hx⟩

omit [TopologicalSpace R] [IsTopologicalRing R] [IsTopologicalRing F] in
theorem entries_near (ho : IsOpen (Set.range f)) :
    ∀ᶠ g in 𝓝 (1 : GL ι F), ∀ i j, g.val i j ∈ Set.range f := by
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  refine (Units.continuous_val.matrix_elem i j).continuousAt.eventually (ho.eventually_mem ?_)
  exact ⟨(1 : Matrix ι ι R) i j,congrArg (fun x : Matrix ι ι F ↦ x i j) (map_one f.mapMatrix)⟩

theorem map_gl_open [CompactSpace R] [T2Space R] [T2Space F] (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (GeneralLinearGroup.map (n:=ι) f) := by
  haveI : CompactSpace (GL ι R) := integral_gl_compact
  refine ⟨((map_gl_continuous hf.continuous).isClosedEmbedding
    (Units.map_injective (Matrix.map_injective hf.injective))).isEmbedding,?_⟩
  apply (GeneralLinearGroup.map f).range.isOpen_of_mem_nhds (g:=(1 : GL ι F))
  have h := entries_near (ι:=ι) hf.isOpen_range
  have hi : Tendsto Inv.inv (𝓝 (1 : GL ι F)) (𝓝 1) :=
    by simpa using continuous_inv.tendsto (1 : GL ι F)
  filter_upwards [h,hi.eventually h] with g hg hy
  exact lift_matrix hf.injective hg hy

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.PanelTopology
section



/-! # General linear groups for an open compact integral subring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Topology Filter
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

structure PanelTopology (P : Panel.Place.{u}) where
  top : TopologicalSpace P.F
  sep : T2Space P.F
  ring : IsTopologicalRing P.F
  op : IsOpen (P.O : Set P.F)
  cp : IsCompact (P.O : Set P.F)
  disc : TotallyDisconnectedSpace P.O

namespace PanelTopology
variable (D : PanelTopology P)

theorem open_gl (ι : Type u) [LinearOrder ι] [Fintype ι] :
    letI := D.top
    IsOpenEmbedding (P.embedGL (ι:=ι)) := by
  letI := D.top
  haveI := D.sep
  haveI := D.ring
  haveI : CompactSpace P.O := isCompact_iff_compactSpace.mp D.cp
  exact map_gl_open (f:=P.O.subtype) D.op.isOpenEmbedding_subtypeVal

theorem compact_gl (ι : Type u) [LinearOrder ι] [Fintype ι] :
    letI := D.top
    IsCompact (P.hyp ι : Set (GL ι P.F)) := by
  letI := D.top
  haveI := D.sep
  haveI := D.ring
  haveI : CompactSpace P.O := isCompact_iff_compactSpace.mp D.cp
  haveI : CompactSpace (GL ι P.O) := integral_gl_compact
  exact isCompact_range (D.open_gl ι).continuous

theorem nonarch_gl (ι : Type u) [LinearOrder ι] [Fintype ι] :
    letI := D.top
    NonarchimedeanGroup (GL ι P.F) := by
  letI := D.top
  haveI := D.sep
  haveI := D.ring
  haveI := D.disc
  haveI : CompactSpace P.O := isCompact_iff_compactSpace.mp D.cp
  haveI : NonarchimedeanGroup (GL ι P.O) := integral_gl_nonarch
  exact NonarchimedeanGroup.nonarchimedean_of_emb P.embedGL (D.open_gl ι)

end PanelTopology

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ResidueUnitMap
section



/-! # The residue-unit quotient of a local completion -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
open Primes Ordinary AtCoefficient Topology
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {p a : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G] [Finite G]

omit [Fact p.Prime]
set_option synthInstance.maxHeartbeats 220000

def residueUnits (v : Place K) : (O v)ˣ →* (panel v).Kˣ :=
  Units.map (residue (O v)).toMonoidHom

theorem residueUnits_onto (v : Place K) : Function.Surjective (residueUnits v) := by
  intro x
  obtain ⟨y,hy⟩ := residue_surjective (R:=O v) x.val
  have hu := (residue_ne_zero_iff_isUnit y).mp (hy ▸ x.ne_zero)
  exact ⟨hu.unit,Units.ext hy⟩

theorem residueUnits_lc (v : Place K) : IsLocallyConstant (residueUnits v) := by
  have h : IsLocallyConstant (fun x : (O v)ˣ ↦ residue (O v) x.val) :=
    Hermitian.reduction_lc.comp_continuous Units.continuous_val
  rw [IsLocallyConstant.iff_isOpen_fiber_apply] at h ⊢
  intro x
  convert h x using 1
  ext y
  exact ⟨fun f ↦ congrArg Units.val f,fun f ↦ Units.ext f⟩


end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.LocalMatrixNeighborhoods
section




/-! # Congruence conditions are neighborhoods in the local field topology -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Topology Filter
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

namespace PanelTopology
open OrdinaryGroup
variable (D : PanelTopology P)

theorem digits (n : ℕ) :
    letI := D.top
    ∀ᶠ x in 𝓝 (0 : P.F), ∃ y : P.O, x = P.π ^ n * y.val := by
  letI := D.top
  letI := D.ring
  let f := Homeomorph.mulLeft₀ (P.π ^ n) (pow_ne_zero _ P.nonzero)
  have ho : IsOpen (f '' (P.O : Set P.F)) := f.isOpenMap _ D.op
  have hz : (0 : P.F) ∈ f '' (P.O : Set P.F) := ⟨0,P.O.zero_mem,mul_zero _⟩
  filter_upwards [ho.mem_nhds hz] with x hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨⟨y,hy⟩,rfl⟩

theorem entries (i j : ι) (n : ℕ) :
    letI := D.top
    ∀ᶠ g in 𝓝 (1 : GL ι P.F), ∃ y : P.O,
      g.val i j - (1 : Matrix ι ι P.F) i j = P.π ^ n * y.val := by
  letI := D.top
  letI := D.ring
  have h : Tendsto (fun g : GL ι P.F ↦ g.val i j - (1 : Matrix ι ι P.F) i j)
      (𝓝 1) (𝓝 0) := by
    simpa only [Units.val_one,sub_self] using
      ((Units.continuous_val.matrix_elem i j).sub
        (continuous_const (y:=(1 : Matrix ι ι P.F) i j))).tendsto (1 : GL ι P.F)
  exact h.eventually (D.digits n)

theorem principal_near (b : ℕ) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    letI := D.top
    ∀ᶠ g in 𝓝 (1 : GL ι P.F), Principal P b g := by
  letI := D.top
  filter_upwards [eventually_all.mpr (fun i : ι ↦ eventually_all.mpr
    (fun j : ι ↦ D.entries i j (b+1)))] with g hg
  exact close_to_identity hg

theorem full_open (b : ℕ) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    letI := D.top
    IsOpen (full P ι b : Set (GL ι P.F)) := by
  letI := D.top
  letI := D.ring
  apply (full P ι b).isOpen_of_mem_nhds (g:=1)
  filter_upwards [D.principal_near b ι] with g hg
  exact hg.matrix

theorem full_compact (b : ℕ) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    letI := D.top
    IsCompact (full P ι b : Set (GL ι P.F)) := by
  letI := D.top
  letI := D.ring
  exact (D.compact_gl ι).of_isClosed_subset
    ((full P ι b).isClosed_of_isOpen (D.full_open b ι)) OrdinaryGroup.below

end PanelTopology

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.MarkedReciprocity
section



/-! # Normalized local reciprocity at a family of marked primes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
open Primes Ordinary AtCoefficient Topology
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {p a : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G] [Finite G]

omit [Fact p.Prime]
set_option synthInstance.maxHeartbeats 180000
open Control.Panel Iwahori.Alcove

theorem residueMap (L : LocalClassFieldTheory.{u}) (z : Frobenius K) (b : Primes.Pair z) :
    ∃ f : decomp z.w →* (panel z.v).Kˣ, IsLocallyConstant f ∧
      (∀ g, g.val = b.σ → f g = 1) ∧
      ∀ x, ∃ g, InertiaAt z.w g.val ∧ f g = x := by
  obtain ⟨A⟩ := L K z.v z.w z.frob.1
  obtain ⟨f,hf,hs,hi⟩ := A.extension (residueUnits z.v) (residueUnits_lc z.v) z.φ
    z.frob b.σ b.diff
  refine ⟨f,hf,hs,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := (residueUnits_onto z.v).comp A.quotient.surjective x
  exact ⟨AtCoefficient.incl _ y,y.prop,DFunLike.congr_fun hi y⟩

variable {J R : Type u} [CommRing R] {j : ℕ}

abbrev panels (Z : MarkedSet p J) [NumberField Z.K] (k : J) :=
  panel (Z.z k).v

theorem normalized (L : LocalClassFieldTheory.{u}) (Z : MarkedSet p J) [NumberField Z.K]
    (P : Parameters J R p j) (h : ∀ k, P.q k = Primes.norm (Z.z k).v) :
    Nonempty (ResidueMaps Z P (panels Z)) := by
  choose f hf hs hi using fun k ↦ residueMap L (Z.z k) (Z.b k)
  exact ⟨⟨fun k ↦ (size _).trans (h k).symm,f,hf,hs,hi⟩⟩


end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CoherentReciprocity
section


/-! # A single normalization of local reciprocity for all the finite unit quotients -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
open Primes Ordinary AtCoefficient Topology
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {p a : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G] [Finite G]

omit [Fact p.Prime]
set_option synthInstance.maxHeartbeats 220000

/-- The chosen inverse reciprocity maps, used simultaneously for
weight variables and finite inertial characters. -/
structure ReciprocitySystem.{b} where
  units : ∀ (K : Type b) [Field K] [NumberField K] (v : Place K) (w : RootIdeal K),
    Above w v → Artin v w

theorem system_of_cft (L : LocalClassFieldTheory.{u}) : Nonempty (ReciprocitySystem.{u}) :=
  ⟨⟨fun K _ _ v w e ↦ (L K v w e).some⟩⟩

namespace ReciprocitySystem
variable (A : ReciprocitySystem.{u})

def atFrob (z : Frobenius K) := A.units K z.v z.w z.frob.1

theorem extension (z : Frobenius K) (b : Primes.Pair z) :
    ∃ f : decomp z.w →* (panel z.v).Kˣ, IsLocallyConstant f ∧
      (∀ g, g.val = b.σ → f g = 1) ∧
      f.comp (AtCoefficient.incl z.w) = (residueUnits z.v).comp (A.atFrob z).δ :=
  (A.atFrob z).extension (residueUnits z.v) (residueUnits_lc z.v)
    z.φ z.frob b.σ b.diff

def normalizedAt (z : Frobenius K) (b : Primes.Pair z) := (A.extension z b).choose

theorem restriction (z : Frobenius K) (b : Primes.Pair z) (x : inertia z.w) :
    A.normalizedAt z b (AtCoefficient.incl z.w x) = residueUnits z.v ((A.atFrob z).δ x) :=
  DFunLike.congr_fun (A.extension z b).choose_spec.2.2 x

open Control.Panel Iwahori.Alcove
variable {J R : Type u} [CommRing R] {j : ℕ}

def finiteMaps (Z : MarkedSet p J) [NumberField Z.K] (P : Parameters J R p j)
    (h : ∀ k, P.q k = Primes.norm (Z.z k).v) : ResidueMaps Z P (panels Z) where
  card k := (size _).trans (h k).symm
  r k := A.normalizedAt _ (Z.b k)
  lc k := (A.extension _ (Z.b k)).choose_spec.1
  norm k := (A.extension _ (Z.b k)).choose_spec.2.1
  onto k x := by
    obtain ⟨y,rfl⟩ := (residueUnits_onto _).comp (A.atFrob (Z.z k)).quotient.surjective x
    exact ⟨AtCoefficient.incl _ y,y.prop,A.restriction _ _ y⟩

end ReciprocitySystem


end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.LocalChartForBundle
section



/-! # Continuous matrix coordinates on the split factors -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix CompactPoints PositiveBG PositiveBG.PlaceRing Filter Topology
variable {ι V W : Type u} [Fintype ι] [LinearOrder ι] [Finite V] [Finite W]
    {i : I} {L : Panel.Place.{u}} {P}

structure Chart (P : Bundle I) (ι : Type u) [Fintype ι] [LinearOrder ι]
    (i : I) (L : Panel.Place.{u}) where
  t : PanelTopology L
  e : P.G i ≃* GL ι L.F
  fwd : letI := t.top; Continuous e
  bwd : letI := t.top; Continuous e.symm

namespace Chart
variable (C : P.Chart ι i L)

theorem near (k l : ι) (n : ℕ) :
    ∀ᶠ g in 𝓝 (1 : P.H), ∃ y : L.O,
      (C.e (P.ev i g)).val k l - (1 : Matrix ι ι L.F) k l = L.π ^ n * y.val := by
  letI := C.t.top
  have hc : Continuous (C.e ∘ P.ev i) := C.fwd.comp (P.ev_cont i)
  have h : Tendsto (C.e ∘ P.ev i) (𝓝 1) (𝓝 1) := by
    simpa only [Function.comp_apply,map_one] using hc.tendsto 1
  exact h.eventually (C.t.entries k l n)

def Preserves (U : Subgroup (GL ι L.F)) : Prop :=
  ∀ g, C.e g ∈ U ↔ g ∈ P.K i

def standard (h : C.Preserves (L.hyp ι)) : P.Standard ι i L := ⟨C.e,h⟩

end Chart

structure Family (P : Bundle I) (ι : Type u) [Fintype ι] [LinearOrder ι] {V : Type u}
    (a : V ↪ I) (R : V → Panel.Place.{u}) where
  unit : ∀ v, P.Chart ι (a v) (R v)

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.UnitMultiplePanel
section




/-! # Changing the uniformizer without changing the integral or residue coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Topology Filter
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

def withUnit (P : Panel.Place.{u}) (u : P.Oˣ) : Panel.Place.{u} := { P with
  π := P.π * u.val.val
  nonzero := mul_ne_zero P.nonzero (u.isUnit.map P.O.subtype).ne_zero
  integral := P.O.mul_mem P.integral u.val.prop
  kernel := fun r ↦ by
    rw [P.kernel]
    constructor
    · rintro ⟨y,h⟩
      refine ⟨u.inv * y,?_⟩
      rw [h,mul_assoc,← Subring.coe_mul,← mul_assoc,u.val_inv,one_mul]
    rintro ⟨y,h⟩
    exact ⟨u.val * y,by rw [h,mul_assoc,Subring.coe_mul]⟩ }

def PanelTopology.scale (D : PanelTopology P) (u : P.Oˣ) :
    PanelTopology (withUnit P u) := ⟨D.top,D.sep,D.ring,D.op,D.cp,D.disc⟩

open Adeles
variable {I : Type u} {B : Bundle I} {i : I} (C : B.Chart ι i P)

def scaleChart (u : P.Oˣ) : B.Chart ι i (withUnit P u) :=
  ⟨C.t.scale u,C.e,C.fwd,C.bwd⟩

theorem scale_hyp (u : P.Oˣ) (h : C.Preserves (P.hyp ι)) :
    (scaleChart C u).Preserves ((withUnit P u).hyp ι) := h

variable {V R₁ : Type u} [CommRing R₁] {p j : ℕ} [Fact p.Prime]
    {Z : Panel.MarkedSet p V} {d : Iwahori.Alcove.Parameters V R₁ p j} {L : V → Panel.Place.{u}}

def scaleMaps (B₀ : Panel.ResidueMaps Z d L) (x : ∀ v, (L v).Oˣ) :
    Panel.ResidueMaps Z d (fun v ↦ withUnit (L v) (x v)) :=
  ⟨B₀.card,B₀.r,B₀.lc,B₀.norm,B₀.onto⟩

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.PanelAtPlace
section



/-! # The intrinsic topology at a finite prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

omit [NumberField K] in
theorem complete_disconnected (v : Place K) : TotallyDisconnectedSpace (O v) :=
  inferInstanceAs (TotallyDisconnectedSpace (↥(complete v.val)))

theorem integers_disconnected (v : Place K) :
    TotallyDisconnectedSpace (into (O v)).range := by
  haveI := complete_disconnected v
  apply disconnected (f:=(integralCopy (O v)).symm) _ (integralCopy (O v)).symm.injective
  apply (into_openEmbedding v).isInducing.continuous_iff.mpr
  refine continuous_subtype_val.congr (fun x ↦ ?_)
  obtain ⟨r,rfl⟩ := (integralCopy (O v)).surjective x
  rw [Function.comp_apply,RingEquiv.symm_apply_apply]
  rfl

theorem image_compact (v : Place K) : IsCompact (Set.range (into (O v))) :=
  isCompact_range (into_continuous v)

def placeTopology (v : Place K) : PanelTopology (panel v) where
  top := inferInstanceAs (TopologicalSpace (FractionRing (O v)))
  sep := inferInstanceAs (T2Space (FractionRing (O v)))
  ring := inferInstanceAs (IsTopologicalRing (FractionRing (O v)))
  op := image_open v
  cp := image_compact v
  disc := integers_disconnected v

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CompactUpperPoints
section



/-! # Compactness of integral upper unipotents in the matrix topology -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Topology Filter
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
namespace PanelTopology
variable (D : PanelTopology P)

open UpperPoints

theorem upper_compact (ι : Type u) [Fintype ι] [LinearOrder ι] :
    letI := D.top
    IsCompact (group P.O ι : Set (GL ι P.F)) := by
  letI := D.top
  haveI := D.sep
  haveI := D.ring
  have upper : group P.O ι ≤ P.hyp ι := by
    intro g hg
    have hi : Upper P.O g.inv := (group P.O ι).inv_mem hg
    have hx : Upper P.O g.val := hg
    exact lift_matrix (f:=P.O.subtype) Subtype.val_injective
      (fun i j ↦ ⟨⟨_,hx.1 i j⟩,rfl⟩) (fun i j ↦ ⟨⟨_,hi.1 i j⟩,rfl⟩)
  refine (D.compact_gl ι).of_isClosed_subset ?_ upper
  have e : (group P.O ι : Set (GL ι P.F)) =
      (P.hyp ι : Set (GL ι P.F)) ∩
        (⋂ (i : ι) (j : ι) (_ : j < i), {g : GL ι P.F | g.val i j = 0}) ∩
        (⋂ i : ι, {g : GL ι P.F | g.val i i = 1}) := by
    ext g
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq,SetLike.mem_coe]
    exact ⟨fun hg ↦ ⟨⟨upper hg,hg.2.1⟩,hg.2.2⟩,
      fun h ↦ ⟨Panel.Place.hyp_entry h.1.1,h.1.2,h.2⟩⟩
  rw [e]
  exact ((D.compact_gl ι).isClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_iInter fun _ ↦ isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const)).inter
    (isClosed_iInter fun i ↦ isClosed_eq (Units.continuous_val.matrix_elem i i) continuous_const)

end PanelTopology

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.UnitValuations
section



/-! # Open valuation kernel and rescaling by a local unit -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Topology Filter
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
namespace PanelTopology
variable (D : PanelTopology P)

theorem unit_open (d : P.Valuation) :
    letI := D.top
    IsOpen {u : P.Fˣ | d.order u = 0} := by
  letI := D.top
  have e : {u : P.Fˣ | d.order u = 0} =
      (Units.val ⁻¹' (P.O : Set P.F)) ∩
      ((fun u : P.Fˣ ↦ (u⁻¹).val) ⁻¹' (P.O : Set P.F)) := by
    ext u
    change d.order u = 0 ↔ u.val ∈ P.O ∧ (u⁻¹).val ∈ P.O
    rw [d.integral_iff,d.integral_iff,d.inverse]
    omega
  rw [e]
  exact (D.op.preimage Units.continuous_val).inter (D.op.preimage Units.continuous_coe_inv)

end PanelTopology

def scaleVal (d : P.Valuation) (x : P.Oˣ) : (withUnit P x).Valuation where
  order := d.order
  mul := d.mul
  uniformizer := by
    have he : (withUnit P x).uniformizer = P.uniformizer * P.unitEmbed x := Units.ext rfl
    rw [he]
    rw [d.mul,d.zero_units,d.uniformizer,add_zero]
  integral_iff := d.integral_iff

theorem scaleFactors (h : Local.Factors P) (x : P.Oˣ) : Local.Factors (withUnit P x) := by
  intro y hy
  obtain ⟨n,u,he⟩ := h y hy
  refine ⟨n,u / x ^ n,?_⟩
  change y = (P.π * x.val.val)^n * (P.unitEmbed (u / x ^ n)).val
  have hx : x.val.val ≠ 0 := (P.unitEmbed x).ne_zero
  rw [map_div,map_zpow,Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,mul_zpow]
  change y = P.π^n * x.val.val^n * (u.val.val / x.val.val^n)
  rw [mul_assoc,mul_div_cancel₀ _ (zpow_ne_zero n hx)]
  exact he

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ArithmeticPad
section


/-! # Character values at torsion and on the diagonal of a deep matrix -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

variable {D : Type u} [CommGroup D] {f : Rˣ →* D} {a : ℕ} {x : R}
open scoped Classical

theorem pad_torsion (ht : ∀ u : Rˣ, u^a = 1 → f u = 1) (hx : x^a = 1) :
    padded f x = 1 := by
  unfold padded
  split
  · exact ht _ (Units.ext (by rw [Units.val_pow_eq_pow_val];exact hx))
  rfl

theorem pad_one (f : Rˣ →* D) : padded f 1 = 1 :=
  (padded_unit f 1).trans (map_one _)

theorem pad_mul (f : Rˣ →* D) {x y : R} (hx : IsUnit x) (hy : IsUnit y) :
    padded f (x*y) = padded f x * padded f y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [← Units.val_mul,padded_unit,map_mul,padded_unit,padded_unit]

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.OpenLocalKernel
section




/-! # Principal congruence neighborhoods in the local projection of the retained kernel -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}
variable [Fintype J] [DecidableEq J] {D : Characters P L} {G : Type u} [CommGroup G]

open PositiveBG PositiveBG.OrdinaryGroup PositiveBG.PlaceRing Filter Topology
variable {k : J}
set_option maxHeartbeats 3000000

omit [Fintype J] in
theorem principal_local (D : Characters P L) (g : localGL L ι k)
    (hg : Principal (L k) 1 g) : g ∈ (D.levels ι).localLevel k := by
  have h (i : J) : Principal (L i) 1 (enter L ι k g i) := by
    rw [enter,MonoidHom.mulSingle_apply]
    by_cases he : i = k
    · subst i
      rwa [Pi.mulSingle_eq_same]
    rw [Pi.mulSingle_eq_of_ne he]
    exact ⟨1,map_one _,map_one _⟩
  let a : iw L ι := ⟨enter L ι k g,principal_iw h⟩
  exact ⟨enter L ι k g,⟨a,MonoidHom.mem_ker.mpr (principal_kills D (u:=a) h),rfl⟩,project_enter _⟩

omit [Fintype J] in
theorem open_local_level (D : Characters P L) (k : J) (t : PanelTopology (L k))
    (ι : Type u) [Fintype ι] [LinearOrder ι] :
    letI := t.top
    IsOpen ((D.levels ι).localLevel k : Set (localGL L ι k)) := by
  letI := t.top
  haveI := t.ring
  apply ((D.levels ι).localLevel k).isOpen_of_mem_nhds (g:=1)
  filter_upwards [t.principal_near 1 ι] with g hg
  exact principal_local _ _ hg

end BUFM.Control.Panel

end
end
