import CoreBatch00298
import CoreBatch00744
import CoreBatch00500
import CoreBatch00741
import CoreBatch00751
import CoreBatch00357
import CoreBatch00754
import CoreBatch00755
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral


-- Positive.SubgroupNeighborhoods
section



/-! # Restriction of nonarchimedean topologies to closed matrix groups -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {R O : Type u} [CommRing R] [CommRing O] {σ : R ≃+* R}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}

open Topology Filter
variable {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)

theorem subgroup_nonarch [NonarchimedeanGroup G] : NonarchimedeanGroup H where
  is_nonarchimedean U hU := by
    have h : 𝓝 (1 : H) = comap H.subtype (𝓝 1) :=
      IsInducing.subtypeVal.nhds_eq_comap _
    rw [h,mem_comap] at hU
    obtain ⟨V,hV,h⟩ := hU
    obtain ⟨W,hW⟩ := NonarchimedeanGroup.is_nonarchimedean _ hV
    exact ⟨W.comap H.subtype continuous_subtype_val,fun _ ht ↦ h (hW ht)⟩

theorem subgroup_compact {K : Subgroup G} (hf : IsClosed (H : Set G))
    (hk : IsCompact (K : Set G)) : IsCompact (K.comap H.subtype : Set H) :=
  hf.isClosedEmbedding_subtypeVal.isCompact_preimage hk

theorem subgroup_open {K : Subgroup G} (hk : IsOpen (K : Set G)) :
    IsOpen (K.comap H.subtype : Set H) := hk.preimage continuous_subtype_val

theorem gl_faithful {f : R →+* O} (hf : Function.Injective f) :
    Function.Injective (GeneralLinearGroup.map (n:=ι) f) :=
  Units.map_injective (Matrix.map_injective hf)

theorem change_faithful {τ : O ≃+* O} {f : R →+* O} (hf : Function.Injective f)
    (h : ∀ r, f (σ r) = τ (f r)) : Function.Injective (change (ι:=ι) f h) :=
  fun _ _ he ↦ Subtype.ext (gl_faithful hf (congrArg Subtype.val he))

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.TransposeInverseOrientation
section


/-! # Switching the place above a split prime by transpose inverse -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {R O : Type u} [CommRing R] [CommRing O] {σ : R ≃+* R}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}

def flipGL (g : GL ι R) : GL ι R :=
  ⟨g.invᵀ,g.valᵀ, by rw [← transpose_mul,g.val_inv,transpose_one],
    by rw [← transpose_mul,g.inv_val,transpose_one]⟩

theorem flip_twice (g : GL ι R) : flipGL (flipGL g) = g :=
  Units.ext (transpose_transpose g.val)

def dual : GL ι R ≃* GL ι R where
  toFun := flipGL
  invFun := flipGL
  left_inv := flip_twice
  right_inv := flip_twice
  map_mul' x y := Units.ext (transpose_mul y.inv x.inv)

theorem dual_continuous [TopologicalSpace R] :
    Continuous (dual : GL ι R ≃* GL ι R) :=
  Units.continuous_iff.mpr ⟨Units.continuous_coe_inv.matrix_transpose,
    Units.continuous_val.matrix_transpose⟩

theorem dual_range (f : O →+* R) (g : GL ι R) :
    dual g ∈ (GeneralLinearGroup.map f).range ↔ g ∈ (GeneralLinearGroup.map f).range := by
  have hv {y : GL ι R} : y ∈ (GeneralLinearGroup.map f).range →
      dual y ∈ (GeneralLinearGroup.map f).range := by
    rintro ⟨x,rfl⟩
    exact ⟨dual x,Units.ext (Matrix.ext fun i j ↦ rfl)⟩
  exact ⟨fun h ↦ (show dual (dual g) = g from flip_twice g) ▸ hv h,hv⟩

theorem dual_unitary (a : R →+* O) (g : subgroup σ ι) :
    dual (GeneralLinearGroup.map a g.val) =
      GeneralLinearGroup.map (a.comp σ.toRingHom) g.val := by
  apply Units.ext
  ext i j
  change ((GeneralLinearGroup.map a g.val)⁻¹).val j i = _
  rw [← map_inv,GeneralLinearGroup.map_apply,membership.mp g.prop]
  rfl

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.UnitaryPlaceFactor
section



/-! # Local factors and compatible split coordinates for the rational unitary group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
open Control PlaceRing
variable {L : Type u} [Field L] {σ : L ≃+* L} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

structure Factor (σ : L ≃+* L) (ι : Type u) [Fintype ι] [LinearOrder ι] where
  G : Type u
  [grp : Group G]
  [top : TopologicalSpace G]
  [sep : T2Space G]
  [na : NonarchimedeanGroup G]
  U : Subgroup G
  op : IsOpen (U : Set G)
  cp : IsCompact (U : Set G)
  δ : subgroup σ ι →* G
  inj : Function.Injective δ

attribute [instance] Factor.grp Factor.top Factor.sep Factor.na

structure Coordinate (M : Factor σ ι) (D : PanelTopology P) (a : L →+* P.F)
    (U : Subgroup (GL ι P.F)) where
  e : M.G ≃* GL ι P.F
  fwd : letI := D.top; Continuous e
  bwd : letI := D.top; Continuous e.symm
  preserve : ∀ g, e g ∈ U ↔ g ∈ M.U
  compatible : ∀ g, e (M.δ g) = GeneralLinearGroup.map a g.val

variable (σ : L ≃+* L) (D : PanelTopology P) (a : L →+* P.F)
    (U : Subgroup (GL ι P.F))
    (ho : letI := D.top; IsOpen (U : Set (GL ι P.F)))
    (hc : letI := D.top; IsCompact (U : Set (GL ι P.F)))

def splitFactor : Factor σ ι :=
  letI := D.top
  letI := D.sep
  letI := D.ring
  { G := GL ι P.F
    na := D.nonarch_gl ι
    U := U
    op := ho
    cp := hc
    δ := (GeneralLinearGroup.map a).comp (subgroup σ ι).subtype
    inj := (gl_faithful a.injective).comp Subtype.val_injective }

def firstCoord : Coordinate (splitFactor σ D a U ho hc) D a U :=
  letI := D.top
  ⟨MulEquiv.refl _, continuous_id,continuous_id,fun _ ↦ Iff.rfl,fun _ ↦ rfl⟩

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.SphericalOrientation
section


/-! # Both orientations at a hyperspecial level and the chosen Iwahori level -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
open Control PlaceRing
variable {L : Type u} [Field L] {σ : L ≃+* L} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

variable (σ : L ≃+* L) (D : PanelTopology P) (a : L →+* P.F)
    (ι : Type u) [Fintype ι] [LinearOrder ι]

def sphericalFactor : Factor σ ι :=
  letI := D.top
  splitFactor σ D a (P.hyp ι) (D.open_gl ι).isOpen_range (D.compact_gl ι)

def markedFactor : Factor σ ι :=
  splitFactor σ D a (OrdinaryGroup.full P ι 1) (D.full_open 1 ι) (D.full_compact 1 ι)

def otherCoord : Coordinate (sphericalFactor σ D a ι) D (a.comp σ.toRingHom) (P.hyp ι) :=
  letI := D.top
  ⟨dual,dual_continuous,dual_continuous,dual_range P.O.subtype,dual_unitary a⟩

def unchanged : Coordinate (sphericalFactor σ D a ι) D a (P.hyp ι) :=
  firstCoord _ _ _ _ _ _

def atLevel : Coordinate (markedFactor σ D a ι) D a (OrdinaryGroup.full P ι 1) :=
  firstCoord _ _ _ _ _ _

variable {σ ι a}

def Integral (a : L →+* P.F) (g : GL ι L) : Prop :=
  (∀ i j, a (g.val i j) ∈ P.O) ∧ (∀ i j, a (g.inv i j) ∈ P.O)

theorem Integral.maps {g : GL ι L} (h : Integral (P:=P) a g) :
    GeneralLinearGroup.map a g ∈ P.hyp ι := by
  exact lift_matrix (f:=P.O.subtype) Subtype.val_injective
    (fun i j ↦ ⟨⟨_,h.1 i j⟩,rfl⟩) (fun i j ↦ ⟨⟨_,h.2 i j⟩,rfl⟩)

theorem in_spherical {g : subgroup σ ι} (h : Integral (P:=P) a g.val) :
    (sphericalFactor σ D a ι).δ g ∈ (sphericalFactor σ D a ι).U := h.maps

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.InertStandardFactor
section


/-! # The closed unitary group with its compact open integral subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
open Control PlaceRing
variable {L : Type u} [Field L] {σ : L ≃+* L} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

variable {τ : P.F ≃+* P.F} (D : PanelTopology P)
    (ht : letI := D.top; Continuous τ)
    (a : L →+* P.F) (ha : ∀ x, a (σ x) = τ (a x))
    (ι : Type u) [Fintype ι] [LinearOrder ι]

def inertFactor : Factor σ ι :=
  letI := D.top
  letI := D.sep
  letI := D.ring
  haveI := D.nonarch_gl ι
  let H := subgroup τ ι
  { G := H
    na := subgroup_nonarch H
    U := (P.hyp ι).comap H.subtype
    op := subgroup_open H (D.open_gl ι).isOpen_range
    cp := subgroup_compact H (sub_closed ht) (D.compact_gl ι)
    δ := change a ha
    inj := change_faithful a.injective ha }

variable {ι a}

theorem in_inert {g : subgroup σ ι} (h : Integral (P:=P) a g.val) :
    (inertFactor D ht a ha ι).δ g ∈ (inertFactor D ht a ha ι).U := h.maps

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.IntegralMatricesAndTheirInversesUnderChangeOfCoordinates
section



/-! # The distinguished compact opens agree for the two index sets -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 540000
namespace ChangeBasis
variable {ι κ R : Type u} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ] [CommRing R]

open Control Hermitian

theorem hyp_forward (P : Panel.Place.{u}) (e : ι ≃ κ) (g : GL ι P.F)
    (hg : g ∈ P.hyp ι) : gl e P.F g ∈ P.hyp κ := by
  let a := RingHom.id P.F
  have h : Integral (P:=P) a (gl e P.F g) :=
    ⟨fun i j ↦ Panel.Place.hyp_entry hg (e.symm i) (e.symm j),
    fun i j ↦ Panel.Place.hyp_entry ((P.hyp ι).inv_mem hg) (e.symm i) (e.symm j)⟩
  have hi : GeneralLinearGroup.map a (gl e P.F g) = gl e P.F g := by
    apply Units.ext
    rfl
  exact hi ▸ h.maps

theorem hyp (P : Panel.Place.{u}) (e : ι ≃ κ) (g : GL ι P.F) :
    gl e P.F g ∈ P.hyp κ ↔ g ∈ P.hyp ι := by
  refine ⟨fun h ↦ ?_,hyp_forward P e g⟩
  have hm : (gl e P.F).symm (gl e P.F g) ∈ P.hyp ι := hyp_forward P e.symm _ h
  rwa [MulEquiv.symm_apply_apply] at hm

end ChangeBasis
end BUFM.PositiveBG

end
end


-- Positive.TwoQuadraticEmbeddings
section



/-! # The two orientations of a split embedding and the common involution -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

open Dwork.Hecke
variable (hd : finrank K L = 2) (c : L ≃ₐ[K] L) (hn : c ≠ 1)

include hd in
theorem conjugation_exists : ∃ c : L ≃ₐ[K] L, c ≠ 1 := by
  letI : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  haveI : Nontrivial (L ≃ₐ[K] L) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [IsGalois.card_aut_eq_finrank,hd]; decide)
  exact exists_ne _

include hd hn in
theorem Branch.agrees (b : Branch J v) : b.c = c := by
  letI : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  refine same_other (by rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hd]) ?_ hn
  obtain ⟨r,hr⟩ := b.moves
  intro h
  have he : action b.c r = r := Subtype.ext (DFunLike.congr_fun h _)
  exact hr (by rw [he,sub_self]; exact b.place.val.zero_mem)

include hd hn in
theorem two_embeddings {F : Type u} [Field F] (a b : L →+* F)
    (h : a.comp (algebraMap K L) = b.comp (algebraMap K L)) :
    a = b ∨ a = b.comp c.toRingEquiv.toRingHom := by
  let i := algebraMap F (AlgebraicClosure F)
  letI : Algebra K (AlgebraicClosure F) := (i.comp (b.comp (algebraMap K L))).toAlgebra
  letI : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  let j : L →ₐ[K] AlgebraicClosure F := ⟨i.comp b,fun _ ↦ rfl⟩
  let k : L →ₐ[K] AlgebraicClosure F := ⟨i.comp a,fun r ↦ congrArg i (DFunLike.congr_fun h r)⟩
  by_cases he : k = j
  · exact Or.inl (RingHom.ext fun x ↦ i.injective (DFunLike.congr_fun he x))
  have h₁ : j.comp c.toAlgHom ≠ j := fun hu ↦
    hn (AlgEquiv.ext fun x ↦ j.injective (DFunLike.congr_fun hu x))
  have h₂ := same_other (by rw [Nat.card_eq_fintype_card,AlgHom.card,hd]) he h₁
  exact Or.inr (RingHom.ext fun x ↦ i.injective (DFunLike.congr_fun h₂ x))

end Nonsplit
end BUFM.PositiveBG

end
end


-- Positive.PuncturedBaseComparison
section




/-! # Pullback of a lisse system along a punctured-base section -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.DualPair.Integral RootAction.Radical
namespace Specialization
open scoped Classical
variable {K O E H ι V : Type u} [Field K] [NumberField K] [CommRing O] [Field E]
    [CommGroup H] [Fintype H] [Fintype V] [DecidableEq V] [Fintype ι] [LinearOrder ι]
    {w : RootIdeal K} {v : Place K} {t : K} {A : Matrix V V O}
    {s : GK K → Matrix V V O} {a : H →* Matrix V V O}
    {χ : H →* Oˣ} {c : O}
set_option maxHeartbeats 3100000

/-- Comparison of the two paths on the punctured base. The action at
the section is specified by the pullback on individual radical covers.
No surjectivity or winding number is included. -/
structure PuncturedBase (t : K) (s : GK K → Matrix V V O) (w : RootIdeal K)
    (a : H →* Matrix V V O) (A : Matrix V V O) where
  mon : Deck w →* Matrix V V O
  symmetry : ∀ z h, mon z * a h = a h * mon z
  δ : Deck w
  S : GL V O
  preserves : ∀ h, S.val * a h = a h * S.val
  loop : S.val * mon δ = A * S.val
  pull : ∀ x : inertia w, ∃ z, ActsOnRoots t⁻¹ x z ∧ s x.val = mon z

namespace PuncturedBase
variable (B : PuncturedBase t s w a A)

theorem central (M : Matrix V V O) (hc : ∀ h, M * a h = a h * M) :
    M * Dwork.DualPair.Integral.part a χ c = Dwork.DualPair.Integral.part a χ c * M := by
  simp only [Dwork.DualPair.Integral.part,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul,hc]

omit [Fintype H] in
theorem specialize (hw : Above w v) (ht : Small v 1 t) :
    ∃ (τ : inertia w →* Deck w) (d : ℕ), Function.Surjective τ ∧
      0 < d ∧ ∀ x : inertia w, s x.val = B.mon (τ x ^ d) := by
  obtain ⟨τ,d,hτ,hd,h⟩ := description hw ht
  refine ⟨τ,d,hτ,hd,fun x ↦ ?_⟩
  obtain ⟨z,hz,he⟩ := B.pull x
  rw [he,hz.unique (inv_ne_zero ht.1) (h x)]

end PuncturedBase

end Specialization
end BUFM.PositiveBG

end
end


-- Positive.KummerFibres
section


/-! # The geometric fibres of the prime-to-residue-characteristic Kummer covers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000


def Fibre (t : K) (i : Level w) :=
  {x : AlgebraicClosure K // x ^ i.degree = algebraMap K _ t}

def point (t : K) (i : Level w) : Fibre t i :=
  ⟨_,(IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) t)
    (NeZero.pos i.degree)).choose_spec⟩

theorem point_ne (ht : t ≠ 0) (x : Fibre t i) : x.val ≠ 0 := by
  intro he
  have h := x.property
  rw [he,zero_pow (NeZero.ne _)] at h
  exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr ht h.symm

def rotate (x : Fibre t i) (z : rootsOfUnity i.degree (AInt K)) : Fibre t i :=
  ⟨x.val*z.val.val.val,by
    have he : z.val.val ^ i.degree = 1 := by
      rw [← Units.val_pow_eq_pow_val,show z.val^i.degree=1 from z.property];rfl
    rw [mul_pow,x.property,show z.val.val.val^i.degree=1 from congrArg Subtype.val he,mul_one]⟩

theorem transitive (ht : t ≠ 0) (x y : Fibre t i) :
    ∃ z, rotate x z = y := by
  have hm := NeZero.pos i.degree
  have he : (y.val/x.val)^i.degree = 1 := by
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (point_ne ht x)),x.property,y.property]
  have hi : IsIntegral ℤ (y.val/x.val) := IsIntegral.of_pow hm (he.symm ▸ isIntegral_one)
  let z : AInt K := ⟨_,hi⟩
  exact ⟨rootsOfUnity.mkOfPowEq z (Subtype.ext he),Subtype.ext (mul_div_cancel₀ _ (point_ne ht x))⟩

def restrict (x : Fibre t j) (he : j.degree = n*i.degree) : Fibre t i :=
  ⟨x.val^n,by rw [← pow_mul,← he,x.property]⟩
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.KummerCofinality
section


/-! # The finite-cover input on a punctured strictly local base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000


/-- The Kummer covers are connected and cofinal. The action of the
fundamental group commutes with their automorphisms and transition maps.
These hypotheses refer only to the finite fibres of the covers. -/
structure Covers (G : Type u) [Group G] [TopologicalSpace G] (w : RootIdeal K) (t : K) where
  perm : ∀ i : Level w, G →* Equiv.Perm (Fibre t i)
  continuous : ∀ i x, IsLocallyConstant fun g ↦ perm i g x
  connected : ∀ i x y, ∃ g, perm i g x = y
  deck : ∀ i g x z, perm i g (rotate x z) = rotate (perm i g x) z
  power : ∀ (i j : Level w) (n : ℕ) (h : j.degree = n*i.degree) g x,
    perm i g (restrict x h) = restrict (perm j g x) h
  detects : ∀ g h, (∀ i x, perm i g x = perm i h x) → g = h

namespace Covers
variable (C : Covers G w t) (ht : t ≠ 0)

include ht in
theorem scalar_exists (i : Level w) (g : G) :
    ∃ z, ∀ x : Fibre t i, C.perm i g x = rotate x z := by
  let x := point t i
  obtain ⟨z,hz⟩ := transitive ht x (C.perm i g x)
  refine ⟨z,?_⟩
  intro y
  obtain ⟨a,rfl⟩ := transitive ht x y
  rw [C.deck,← hz]
  exact Subtype.ext (mul_right_comm _ _ _)

include ht in
theorem rotate_free (x : Fibre t i) : Function.Injective (rotate x) := by
  intro z a h
  exact rootsOfUnity.coe_injective (Subtype.ext
    (mul_left_cancel₀ (point_ne ht x) (congrArg Subtype.val h)))

end Covers
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.KummerMultipliers
section


/-! # Multipliers on the Kummer torsors define a homomorphism -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

namespace Covers
variable (C : Covers G w t) (ht : t ≠ 0)


def scalar (i : Level w) (g : G) := (C.scalar_exists ht i g).choose

theorem on_fibre (i : Level w) (g : G) (x : Fibre t i) :
    C.perm i g x = rotate x (C.scalar ht i g) := (C.scalar_exists ht i g).choose_spec x

theorem one (i : Level w) : C.scalar ht i 1 = 1 := by
  apply rotate_free ht (point t i)
  rw [← C.on_fibre,map_one]
  exact Subtype.ext (mul_one _).symm

theorem mul (i : Level w) (a b : G) :
    C.scalar ht i (a*b) = C.scalar ht i a * C.scalar ht i b := by
  apply rotate_free ht (point t i)
  rw [← C.on_fibre,map_mul,Equiv.Perm.mul_apply,C.on_fibre,C.on_fibre]
  apply Subtype.ext
  dsimp [rotate]
  rw [mul_assoc,mul_comm _ ((C.scalar ht i a).val.val.val)]
end Covers

end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.KummerDeckMap
section


/-! # The inverse-limit deck map and its injectivity -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

namespace Covers
variable (C : Covers G w t) (ht : t ≠ 0)


theorem coherent (g : G) (i j : Level w) (n : ℕ) (hn : j.degree = n*i.degree) :
    (C.scalar ht i g).val = (C.scalar ht j g).val ^ n := by
  let x := point t j
  have h := C.power i j n hn g x
  rw [C.on_fibre ht,C.on_fibre ht] at h
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  apply Subtype.ext
  apply mul_left_cancel₀ (point_ne ht (restrict x hn))
  have he := congrArg Subtype.val h
  dsimp only [rotate,restrict] at he ⊢
  rw [mul_pow] at he
  exact he

def deckMap : G →* Deck w where
  toFun g := ⟨fun i ↦ C.scalar ht i g,C.coherent ht g⟩
  map_one' := Subtype.ext (funext (C.one ht))
  map_mul' a b := Subtype.ext (funext fun i ↦ C.mul ht i a b)

theorem injective : Function.Injective (C.deckMap ht) := by
  intro a b h
  apply C.detects
  intro j x
  have he : C.scalar ht j a = C.scalar ht j b := congrFun (congrArg Subtype.val h) j
  rw [C.on_fibre ht,C.on_fibre ht,he]
end Covers

end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.KummerDeckEquivalence
section


/-! # Surjectivity by compactness of the punctured fundamental group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

namespace Covers
variable (C : Covers G w t) (ht : t ≠ 0)


theorem surjective [CompactSpace G] (hw : w.IsPrime) :
    Function.Surjective (C.deckMap ht) := by
  intro z
  haveI : Nonempty (Level w) := ⟨⟨1,by
    rw [Nat.cast_one]
    exact fun h ↦ hw.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩⟩
  let S (i : Level w) := {a : G | (C.deckMap ht a).val i = z.val i}
  have hc (i : Level w) : IsClosed (S i) := by
    have he : S i = {a | C.perm i a (point t i) = rotate (point t i) (z.val i)} := by
      ext a
      simp only [S,Set.mem_setOf_eq,C.on_fibre ht,(rotate_free ht (point t i)).eq_iff]
      rfl
    rw [he]
    exact (C.continuous i _).isClosed_fiber _
  have hn (i : Level w) : (S i).Nonempty := by
    obtain ⟨g,hg⟩ := C.connected i (point t i) (rotate (point t i) (z.val i))
    rw [C.on_fibre ht] at hg
    exact ⟨g,rotate_free ht _ hg⟩
  have hd : Directed (· ⊇ ·) S := by
    intro i j
    let k := Level.join hw i j
    exact ⟨k,fun a ha ↦ determined (C.deckMap ht a) z i k (dvd_mul_right ..) ha,
      fun a ha ↦ determined (C.deckMap ht a) z j k (dvd_mul_left ..) ha⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hd hn (fun i ↦ (hc i).isCompact) hc
  exact ⟨a,Subtype.ext (funext (Set.mem_iInter.mp ha))⟩

def deckEquiv [CompactSpace G] (hw : w.IsPrime) : G ≃* Deck w :=
  MulEquiv.ofBijective (C.deckMap ht) ⟨C.injective ht,C.surjective ht hw⟩
end Covers

end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.KummerSectionDiagram
section


/-! # The paths on the punctured model before choosing any local system -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


/-- The section and the geometric loop in the fundamental group of an
integral model. The arrow from inertia acts on the fibre of each
radical cover by the natural action on its roots after pullback. -/
structure Diagram (w : RootIdeal K) (t : K) (sectionMap : GK K →* B₀) (loop : B₀) where
  B : Type u
  [group : Group B]
  [top : TopologicalSpace B]
  [compact : CompactSpace B]
  C : Covers B w t⁻¹
  toBase : B →* B₀
  fromInertia : inertia w →* B
  section_eq : ∀ x, toBase (fromInertia x) = sectionMap x.val
  fibre : ∀ i x (r : Fibre t⁻¹ i), (C.perm i (fromInertia x) r).val = actOn x.val r.val
  path : B₀
  liftLoop : B
  compare : path * toBase liftLoop = loop * path

attribute [instance] Diagram.group Diagram.top Diagram.compact

namespace Diagram
variable (D : Diagram w t sectionMap loop)

theorem acts (ht : t ≠ 0) (x : inertia w) :
    ActsOnRoots t⁻¹ x (D.C.deckMap (inv_ne_zero ht) (D.fromInertia x)) := by
  intro i r hr
  have he := D.fibre i x ⟨r,hr⟩
  rw [D.C.on_fibre (inv_ne_zero ht)] at he
  exact he.symm

end Diagram
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.EisensteinAtTheParameterOfThePuncturedDisc
section



/-! # Connectedness of the radical covers over the generic punctured disc -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

theorem parameter_eisenstein (hz : Irreducible z) (hn : n ≠ 0) :
    (X ^ n - C z).IsEisensteinAt (Ideal.span {z}) := by
  constructor
  · rw [(monic_X_pow_sub_C z hn).leadingCoeff,Ideal.mem_span_singleton]
    exact hz.prime.not_dvd_one
  · intro j hj
    rw [natDegree_X_pow_sub_C] at hj
    rw [coeff_sub,coeff_X_pow,if_neg hj.ne,zero_sub,Ideal.neg_mem_iff]
    by_cases h : j = 0
    · rw [h,coeff_C_zero,Ideal.mem_span_singleton]
    simp [coeff_C,h]
  rw [coeff_sub,coeff_X_pow,if_neg (Ne.symm hn),coeff_C_zero,zero_sub,
    Ideal.neg_mem_iff,Ideal.span_singleton_pow,Ideal.mem_span_singleton,sq]
  intro h
  exact hz.prime.not_dvd_one ((mul_dvd_mul_iff_left hz.ne_zero).mp
    (show z*z ∣ z*1 from by rwa [mul_one]))

theorem irreducible_radical (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (hz : Irreducible z) (hn : n ≠ 0) :
    Irreducible (X ^ n - C (algebraMap R F z)) := by
  have h := monic_X_pow_sub_C z hn
  have hir := (parameter_eisenstein hz hn).irreducible
    ((Ideal.span_singleton_prime hz.ne_zero).mpr hz.prime) h.isPrimitive
    (by rw [natDegree_X_pow_sub_C];exact Nat.pos_of_ne_zero hn)
  simpa only [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] using
    (h.irreducible_iff_irreducible_map_fraction_map (K:=F)).mp hir

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end


-- Positive.TransitivityOnRootsOfTheLocalParameter
section


/-! # Transitivity of the local absolute Galois group at a puncture -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes RootAction RootAction.Radical 
open scoped Classical
namespace Specialization.RadicalCover
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {w : RootIdeal K} {v : Place K} {t : K} {i j : Level w} {n : ℕ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {B₀ : Type u} [Group B₀] {sectionMap : GK K →* B₀} {loop : B₀}
    {H W O : Type u} [CommGroup H] [Fintype H] [Fintype W] [DecidableEq W] [CommRing O]


namespace Generic
open Polynomial
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {z : R}

theorem transitive_parameter (hz : Irreducible z) (hn : n ≠ 0)
    (x y : AlgebraicClosure F)
    (hx : x ^ n = algebraMap F _ (algebraMap R F z))
    (hy : y ^ n = algebraMap F _ (algebraMap R F z)) :
    ∃ g : GK F, actOn g x = y := by
  have h (r : AlgebraicClosure F) (hr : r^n = algebraMap F _ (algebraMap R F z)) :
      X ^ n - C (algebraMap R F z) = minpoly F r := by
    apply minpoly.eq_of_irreducible_of_monic (irreducible_radical F hz hn) _
      (monic_X_pow_sub_C _ hn)
    rw [map_sub,map_pow,aeval_X,aeval_C,hr,sub_self]
  obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (AlgebraicClosure F)).mp ((h y hy).symm.trans (h x hx))
  exact ⟨g,hg⟩

end Generic
end Specialization.RadicalCover
end BUFM.PositiveBG

end
end
