import JrLLCInvariant
import CoreBatch10887


-- JrLLCFlags
section


/-! # Centered principal series and the flag quotient -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands
open DefiniteCatalogue.Intrinsic.Spherical

namespace Journal

open Control Control.Panel.OppositeFlags Jacquet.Series

def quotientOf (V : LocalSpace (panel b) ι) (η : (panel b).standardB ι →* ULift.{u} ℂ) : Prop :=
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  ∃ f : (Jacquet.Series.induced η) →ₗ[ULift.{u} ℂ] V.space, Function.Surjective f ∧
    ∀ g x, f (Jacquet.Series.action η g x) = V.r g (f x)

/-- Actual surjection from the whole induction. The map is defined before
passing to any subquotient. -/
theorem flagQuotient (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    quotientOf (ordinaryFlags b ι) (1 : (panel b).standardB ι →* ULift.{u} ℂ) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨w,h,k⟩ := opposite (panel b) ι
  let a := changeBorel (ULift.{u} ℂ) h
  let q := (Jacquet.Rect.forget (lower ι (panel b).F) (steps ι (panel b).F) (ULift.{u} ℂ)).mkQ
  refine ⟨q.comp a,?_,?_⟩
  · intro x
    obtain ⟨t,rfl⟩ := (Jacquet.Rect.forget (lower ι (panel b).F) (steps ι (panel b).F)
      (ULift.{u} ℂ)).mkQ_surjective x
    obtain ⟨u,rfl⟩ := changeBorel_onto (ULift.{u} ℂ) h k t
    exact ⟨u,rfl⟩
  · intro g v
    change q (a (Jacquet.Series.action (1 : (panel b).standardB ι →* ULift.{u} ℂ) g v)) =
      q (Jacquet.Rect.shift (lower ι (panel b).F)
        (1 : GL ι (panel b).F →* ULift.{u} ℂ) g (a v))
    congr 1
    rw [changeBorel_acts h g v]
    simp only [a,Jacquet.Rect.shift,MonoidHom.coe_mk,OneHom.coe_mk,MonoidHom.one_apply,one_smul]

/-- In normalized induction these are the increasing unramified
characters from -(n-1)/2 to (n-1)/2. -/
def normalizedSegment (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    (panel b).standardB ι →* ULift.{u} ℂ :=
  (UpperPoints.atPrime b ι 1).borelCharacter (panelVal b)
    (ComplexRoots.root (complexLift.{u}).toRingHom b).ne_zero (centeredLines b ι)

theorem normalizedSegment_eq (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    normalizedSegment b ι = 1 :=
  remove_delta (UpperPoints.atPrime b ι 1) (panelVal b)
    (ComplexRoots.root (complexLift.{u}).toRingHom b).ne_zero

/-- The irreducibility of the complete flag representation modulo
proper parabolic pullbacks, Zelevinsky §9.2. -/
def Zelevinsky (b : Place N) : Prop :=
  ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι], (ordinaryFlags b ι).simple

/-- ABPS, §6, (69) and its parameter, with d=1 and the centered
starting character. Only indecomposability from the single block is used. -/
def ABPS (C : Correspondence b) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple) (D : Parameter (reference b) (Fintype.card ι)),
    Matches C V h D → quotientOf V (normalizedSegment b ι) → indecomposableWD D

theorem ABPS.flags {C : Correspondence b} (H : ABPS C) (Z : Zelevinsky b)
    (R : LocalWeil.Reciprocity R₁) (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] :
    ∃ h : (ordinaryFlags b ι).simple,
      noSummand ((C.atPlace R).param (ordinaryFlags b ι) h) := by
  refine ⟨Z ι, (H _ _ _ (C.matches_param R _ (Z ι)) ?_).projector⟩
  rw [normalizedSegment_eq]
  exact flagQuotient b ι

end Journal
end LocalLanglands
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- JrLLCCorrespondence
section



/-! # The local correspondence on classes and the normalized inducing data -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands
open DefiniteCatalogue.Intrinsic.Spherical

namespace Journal

/-- Scholze, Theorem 1.2(b,c), with σ in his notation. Only the
underlying Weil representation occurs in the assertion on subquotients. -/
structure Scholze (C : Correspondence b) : Prop where
  supercuspidal : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.isCuspidal)
    (D : Parameter (reference b) (Fintype.card ι)), Matches C V h.1 D → Irreducible D.r
  induction : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple) (S : CuspidalSeries b ι),
    subquotient S.blocks 0 S.reps V →
    ∀ (D : Parameter (reference b) (Fintype.card ι))
      (T : ∀ i : S.indices, Parameter (reference b) (Fintype.card (S.dims i))),
      Matches C V h D → (∀ i, Matches C (S.reps i) (S.cusps i).1 (T i)) →
      ∃ e : (Fin (Fintype.card ι) → ℂ) ≃ₗ[ℂ]
        ((Σ i : Fin (Fintype.card S.indices), Fin (Fintype.card
          (S.dims ((Fintype.equivFin S.indices).symm i)))) → ℂ),
        ∀ g v, e ((D.r g).val *ᵥ v) =
          (blockDiagonal' fun i ↦ ((T ((Fintype.equivFin S.indices).symm i)).r g).val) *ᵥ e v

/-- Sorensen §2.2.1, geometric reciprocity, no half norm twist.
Characters on the representation side are applied via the determinant. -/
structure Sorensen (R : LocalWeil.Reciprocity R₁) (C : Correspondence b) : Prop where
  determinant : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple)
    (D : Parameter (reference b) (Fintype.card ι)), Matches C V h D →
    ∀ χ : (panel b).Fˣ →* ℂ, V.centralAction χ →
      ∀ g, ((D.r g).val.det) = χ ((R.atFrob (reference b)).toUnits g)
  contragredient : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple) (k : (SmoothDual.model V).simple)
    (D E : Parameter (reference b) (Fintype.card ι)), Matches C V h D →
      Matches C (SmoothDual.model V) k E → E.equivalent (SplitPair.dual D)
  twist : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple)
    (χ : (panel b).Fˣ →* ℂˣ), LocalCharacter.Smooth b χ →
    ∀ (_k : (LocalCharacter.tensor χ V).simple)
      (D E : Parameter (reference b) (Fintype.card ι)), Matches C V h D →
      Matches C (LocalCharacter.tensor χ V) _k E →
      ∃ S : GL (Fin (Fintype.card ι)) ℂ,
        (∀ g, (E.r g).val * S.val =
          S.val * ((χ ((R.atFrob (reference b)).toUnits g)).val • (D.r g).val)) ∧
        E.N * S.val = S.val * D.N

variable {C : Correspondence b}

theorem properties (S : Scholze C) (s : Sorensen R C) (p : CEGGPS C) (q : ABPS C)
    (z : Zelevinsky b) : Properties (C.atPlace R) where
  cusp V h := S.supercuspidal V h _ (C.matches_param R V h.1)
  centre V h χ hc := s.determinant V h.1 _ (C.matches_param R V h.1) χ hc
  support V h X hs := by
    obtain ⟨e,he⟩ := S.induction V h X hs _ _ (C.matches_param R V h)
      (fun i ↦ C.matches_param R _ (X.cusps i).1)
    refine ⟨e,fun g ↦ LinearMap.ext fun v ↦ ?_⟩
    rw [LinearEquiv.conj_apply_apply,Matrix.toLin'_apply,Matrix.toLin'_apply,he,
      LinearEquiv.apply_symm_apply]
  spherical V h := p.spherical R V h
  flags ι _ _ _ := q.flags z R ι

def data (S : Scholze C) (s : Sorensen R C) (p : CEGGPS C) (q : ABPS C)
    (z : Zelevinsky b) : Data R b where
  classes := C.atPlace R
  properties := properties S s p q z
  character := by
    intro ι _ _ _ V h χ hχ
    exact s.twist V h χ hχ _ _ _ (C.matches_param R V h)
      (C.matches_param R _ (LocalCharacter.simple χ hχ h))

end Journal
end LocalLanglands
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- JrLLCTable
section


/-! # One correspondence for duals, twists, principal series and compact invariants -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands
open DefiniteCatalogue.Intrinsic.Spherical

namespace Journal

/-- A single family of ordinary (unshifted) correspondences on classes. -/
structure Table.{a} where
  recAt : ∀ {F : Type a} [Field F] [NumberField F] (v : Place F), Correspondence v

namespace Table
variable (L : Table.{u})

def normalized : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (v : Place F), Scholze (L.recAt v)

def characters (R : LocalWeil.Reciprocity R₁) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (v : Place F), Sorensen R (L.recAt v)

def inertial : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (v : Place F), CEGGPS (L.recAt v)

def segment : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (v : Place F), ABPS (L.recAt v)

def flags.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] (v : Place F), Zelevinsky v

variable {L}

def family (h : L.normalized) (s : L.characters R) (t : L.inertial)
    (a : L.segment) (z : flags.{u}) : Family R where
  atPlace v := data (h v) (s v) (t v) (a v) (z v)

theorem dual (h : L.normalized) (s : L.characters R) (t : L.inertial)
    (a : L.segment) (z : flags.{u}) :
    SmoothDual.DualLaw (family h s t a z).forward.systems.flags.bijections := by
  intro F _ _ v ι _ _ _ V hV hW
  exact Quotient.sound ((s v).contragredient V hV hW _ _
    ((L.recAt v).matches_param R _ hV) ((L.recAt v).matches_param R _ hW))

/-- The inverse-transpose form of the Gel'fand–Kazhdan theorem for GL(n). -/
def transposeDuality.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {v : Place F} {ι : Type a}
    [Fintype ι] [LinearOrder ι] [Nonempty ι] (V : LocalSpace (panel v) ι),
    V.simple → linkedSpaces (v:=v) (contragredientModel V) (SmoothDual.model V)

theorem transposeDuality.gk (h : transposeDuality.{u}) :
    SmoothDual.GelfandKazhdan.{u} := by
  intro F _ _ v ι _ _ _ V hV
  obtain ⟨e,he⟩ := h V hV
  refine ⟨1,e,fun g x ↦ ?_⟩
  rw [one_mul,inv_one,mul_one]
  exact he g x

end Table

end Journal
end LocalLanglands
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end
