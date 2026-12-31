import CoreBatch00477
import CoreBatch00464
import CoreBatch00369
import CoreBatch00256
import CoreBatch00283
import CoreBatch00456
import CoreBatch00472
import CoreBatch00414
import CoreBatch00287
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.CofilteredSystem
import CoreBatch00383
import BUFM.CharacterLift
import BUFM.ContinuousDifferential
import CoreBatch00331


-- Positive.TheSemisimpleClassFromItsPolynomial
section



/-! # The semisimple conjugacy class determined by the characteristic polynomial -/
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 280000
variable {F : Type u} [Field F] {n : ℕ} {ι : Type v} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) F}

/-- The entries of the ordered list need not be distinct. -/
theorem conjugate [IsAlgClosed F] (h : Module.End.IsSemisimple (toLin' A))
    (a : ι → F) (hp : A.charpoly = ∏ i, (X - C (a i))) :
    ∃ (e : Fin n ≃ ι) (B : GL (Fin n) F), A = B.val * diagonal (fun i ↦ a (e i)) * B.inv := by
  obtain ⟨U,d,he⟩ := diagonalization h
  rw [he,Discriminant.poly_conj,LocalBasis.diagonal_poly] at hp
  obtain ⟨e,hd⟩ := matching d a hp
  exact ⟨e,U,he.trans (by rw [← funext hd])⟩

end BUFM.SatakePolynomial

end
end


-- Positive.ConjugacyOfSemisimpleInvertibleMatricesWithTheSamePolynomial
section



/-! # Conjugacy with arbitrary multiplicities of the eigenvalues -/
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Polynomial Patch.Monodromy.Expansion
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 320000
variable {F : Type u} [Field F] {n : ℕ} {A B : GL (Fin n) F}

theorem isConj_of_charpoly [IsAlgClosed F]
    (ha : Module.End.IsSemisimple (toLin' A.val))
    (hb : Module.End.IsSemisimple (toLin' B.val))
    (h : A.val.charpoly = B.val.charpoly) : IsConj A B := by
  obtain ⟨U,d,hU⟩ := diagonalization ha
  obtain ⟨e,V,hV⟩ := conjugate hb d (by
    rw [← h,hU,Discriminant.poly_conj,LocalBasis.diagonal_poly])
  let W := permuteFrame U e
  have hW : A.val = W.val * diagonal (d ∘ e) * W.inv :=
    hU.trans (permute_diagonal U e d).symm
  apply isConj_iff.mpr
  refine ⟨V * W⁻¹,?_⟩
  apply Units.ext
  change (V.val * W.inv) * A.val * (V * W⁻¹)⁻¹.val = B.val
  rw [_root_.mul_inv_rev,_root_.inv_inv,Units.val_mul,hW,hV]
  have hc (x : Matrix (Fin n) (Fin n) F) : W.inv * (W.val * x) = x := by
    rw [← Matrix.mul_assoc,W.inv_val,one_mul]
  simp only [Matrix.mul_assoc,hc]
  rfl

end BUFM.SatakePolynomial

end
end


-- Positive.RecoveringTheUnramifiedCharactersFromUniformizers
section




/-! # The uniformizer values and their multiplicities -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}


theorem same_roots {y : ι → F}
    (he : ∀ j, 0 < j → j ≤ Fintype.card ι → sphericalValues w z j = sphericalValues w y j) :
    ∃ e : Equiv.Perm ι, ∀ i, z i = y (e i) := by
  have h := diagonal_eq he
  rw [LocalBasis.diagonal_poly,LocalBasis.diagonal_poly] at h
  exact SatakePolynomial.matching z y h

theorem unramified_value_at (d : P.Valuation) (χ : P.Fˣ →* F)
    (h : ∀ t, d.order t = 0 → χ t = 1) (x : P.Fˣ) :
    χ x = χ P.uniformizer ^ d.order x := by
  obtain ⟨y,hy,n,he⟩ := d.toDiscrete.decompose x
  have hu : χ P.uniformizer ≠ 0 := ((Group.isUnit _).map χ).ne_zero
  let ψ := d.unramified hu
  have hp : χ.toHomUnits P.uniformizer = ψ.toHomUnits P.uniformizer :=
    Units.ext (d.unramified_value hu).symm
  change χ x = ψ x
  have hy' : ψ y = 1 := by
    change χ P.uniformizer ^ d.order y = 1
    rw [hy,zpow_zero]
  rw [he,map_mul,map_mul,h y hy,hy',mul_one,mul_one]
  apply congrArg Units.val (a₁:=χ.toHomUnits _) (a₂:=ψ.toHomUnits _)
  rw [map_zpow,map_zpow,hp]

end BUFM.Isobaric.Chamber

end
end


-- Positive.HeckeOperatorsOnAnUnramifiedEmbedding
section



/-! # The minuscule eigenvalues on an embedded spherical representation -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}


variable {V : Type u} [AddCommGroup V] [Module F V] {n : ℕ} {B : Frame P ι n}
    {r : GL ι P.F →* Module.End F V} {χ : ι → P.Fˣ →* F}


theorem on_embedding [TopologicalSpace P.F] [IsTopologicalRing P.F]
    (E : B.PrincipalEmbedding d w.ne_zero r χ)
    (hχ : ∀ i t, d.order t = 0 → χ i t = 1)
    (hq : w.val ^ 2 = (Fintype.card P.K : F))
    (R : OrdinaryReps (P.hyp ι) (step P D.val) X)
    {v : V} (hv : ∀ k : P.hyp ι, r k.val v = v) :
    (∑ x, r (R.line x)) v = sphericalValues w (fun i ↦ χ i P.uniformizer) j • v := by
  let z := fun i ↦ χ i P.uniformizer
  have hz (i) : z i ≠ 0 := ((Group.isUnit _).map (χ i)).ne_zero
  have he : B.borelCharacter d w.ne_zero χ = inducing d w z hz := by
    have hc : χ = fun i ↦ d.unramified (hz i) := by
      funext i
      apply MonoidHom.ext
      exact unramified_value_at d _ (hχ i)
    exact (congrArg (B.borelCharacter d w.ne_zero) hc).trans (B.unramified_inducing d w z hz)
  let f := (E.map v).val
  have hl : LeftRule (inducing d w z hz) f := he ▸ (E.map v).property.1
  have hr : RightRule (P.hyp ι) f := by
    intro k x
    have hf := congrArg (fun a ↦ (a.val x)) ((E.equiv k.val v).symm.trans (congrArg E.map (hv k)))
    exact hf
  apply E.inj
  rw [LinearMap.sum_apply,map_sum,map_smul]
  apply Subtype.ext
  funext g
  simp only [E.equiv,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul]
  exact spherical_action R hq (iwasawa d ι) hl hr g

end BUFM.Isobaric.Chamber

end
end


-- Positive.MatchingTheEigenvaluesOfTheSphericalVector
section


/-! # Recovering the inducing characters from the minuscule double cosets -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}


variable {V : Type u} [AddCommGroup V] [Module F V] {n : ℕ} {B : Frame P ι n}
    {r : GL ι P.F →* Module.End F V} {χ : ι → P.Fˣ →* F}


def diagonalTest (P : Panel.Place.{u}) (w : Fˣ) (z : ι → F)
    (r : GL ι P.F →* Module.End F V) : Prop :=
  ∃ v : V, v ≠ 0 ∧ (∀ k : P.hyp ι, r k.val v = v) ∧
    ∀ j, 0 < j → j ≤ Fintype.card ι →
      ∃ (D : Places ι j) (X : Type u) (_ : Fintype X)
        (R : OrdinaryReps (P.hyp ι) (step P D.val) X),
      (∑ x, r (R.line x)) v = sphericalValues w z j • v

theorem diagonalTest.roots [TopologicalSpace P.F] [IsTopologicalRing P.F]
    (H : diagonalTest P w z r)
    (E : B.PrincipalEmbedding d w.ne_zero r χ)
    (hχ : ∀ i t, d.order t = 0 → χ i t = 1)
    (hq : w.val ^ 2 = (Fintype.card P.K : F)) :
    ∃ e : Equiv.Perm ι, ∀ i, χ i P.uniformizer = z (e i) := by
  obtain ⟨v,hv,hk,he⟩ := H
  apply same_roots (w:=w)
  intro j hj hn
  obtain ⟨D,X,f,R,hR⟩ := he j hj hn
  have ht := on_embedding E hχ hq R hk
  exact (smul_left_injective F hv) (ht.symm.trans hR)

end BUFM.Isobaric.Chamber

end
end


-- Positive.IrreducibilityAndInclusionOfALocalFactor
section


/-! # The inclusion of an actual simple factor and its realization in different coordinates -/
noncomputable section
namespace BUFM.Jacquet
open Module UnitaryForm Parabolic
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
variable {F G V W : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {r : G →* Module.End F V} {s : G →* Module.End F W}
  {M : Submodule F V}

theorem irreducible_factor (h : SimplePart r M) (D : Submodule F M)
    (hd : Preserved h.2.1.subaction D) : D = ⊥ ∨ D = ⊤ := by
  have hs : Preserved r (D.map M.subtype) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨h.2.1.subaction g x,hd g _ hx,rfl⟩
  have hi := Submodule.map_injective_of_injective M.subtype_injective
  rcases h.2.2 _ (Submodule.map_subtype_le M D) hs with he|he
  · left
    apply hi
    rwa [Submodule.map_bot]
  · right
    apply hi
    rwa [Submodule.map_subtype_top]

theorem through_factor (h : SimplePart r M) (e : W ≃ₗ[F] M)
    (he : ∀ g x, e (s g x) = h.2.1.subaction g (e x)) : HasLocalMap s r := by
  refine ⟨M.subtype.comp e.toLinearMap,?_,fun g x ↦ congrArg Subtype.val (he g x)⟩
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff M).mp h.1
  obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
  intro hm
  have hz := LinearMap.congr_fun hm y
  change (e y).val = 0 at hz
  rw [hy] at hz
  exact hne hz

theorem inclusion_of_factor (h : SimplePart r M) : HasLocalMap h.2.1.subaction r :=
  through_factor h (LinearEquiv.refl F M) (fun _ _ ↦ rfl)

end BUFM.Jacquet

end
end


-- Positive.AnUnramifiedCharacterOfTheUpperJacquetModule
section



/-! # An unramified character quotient of the upper Jacquet module -/
noncomputable section
namespace BUFM.Control.Panel.Frame
open Matrix Module Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {P : Place.{u}} {ι F V : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} [AddCommGroup V] [Module F V]
    (D : Frame P ι n) (r : (Matrix ι ι P.F)ˣ →* Module.End F V)

namespace Spherical
variable (d : P.Valuation)
variable [TopologicalSpace (Matrix ι ι P.F)ˣ] [IsTopologicalGroup (Matrix ι ι P.F)ˣ]
    {r} (h : IrreducibleSmooth (P:=P) r)


include h d in
theorem unramified [IsAlgClosed F] [CharZero F]
    (hc : IsCompact (P.hyp ι : Set (GL ι P.F)))
    (hf : FullLevel.HasVector (A:=P) r) :
    ∃ f : D.quotient r →ₗ[F] F, f ≠ 0 ∧ ∃ μ : (ι → P.Fˣ) →* F,
      (∀ t v, f (D.torusAction r t v) = μ t * f v) ∧ ∀ t ∈ units P ι, μ t = 1 := by
  obtain ⟨v,hv,hf⟩ := hf
  have hk : (FullLevel.level P ι).FixedAt (ULift.up ()) r v :=
    fun a _ ↦ hf _ ((FullLevel.level P ι).entries a _)
  have hm := (FullLevel.level P ι).not_in_kernel D (FullLevel.smooth_upper D hc h) hv hk
  have hne : Torus.image r D.H v ≠ 0 :=
    fun he ↦ hm ((Submodule.Quotient.mk_eq_zero _).mp he)
  have fixed (t : units P ι) :
      D.torusAction r t.val (Torus.image r D.H v) = Torus.image r D.H v :=
    congrArg (Torus.image r D.H) (hf _ (units_ordinary t.property))
  apply SpectralFibre.UnitQuotient.character _ _ (powers P ι) _ (D.special_range h hc v) _
    (smooth_units D h hc) hne fixed
  intro U hU
  have hs : Submodule.span F (Set.range fun g ↦ r g v) ≤
      U.comap (Torus.image r D.H) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨b,k,rfl⟩ := Isobaric.Chamber.iwasawa d ι g
    apply Submodule.mem_comap.mpr
    dsimp only
    rw [map_mul,Module.End.mul_apply,D.upper_action]
    obtain ⟨a,l,he⟩ := mod_compact d (P.diagonalMap ι b)
    change Torus.image r D.H (r (P.fullTorus ι (P.diagonalMap ι b)) (r k.val v)) ∈ U
    rw [he,map_mul,Module.End.mul_apply,← Module.End.mul_apply (r l.val),← map_mul]
    exact hU a _ ⟨l*k,rfl⟩
  rw [orbit_span h v hv] at hs
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := (coinvKer r D.H).mkQ_surjective x
  exact hs (show y ∈ (⊤ : Submodule F V) from trivial)

end Spherical
end BUFM.Control.Panel.Frame

end
end


-- Positive.EverySmoothFunctionIsASumOfSimpleParts
section


/-! # The smooth part of the regular action is spanned by its irreducible subspaces -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

variable {F : Type u} [Field F]

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

open Jacquet Jacquet.UnitaryForm


include j in
/-- Each vector carries its own level. No supplementary small level
or simultaneous choice of local factors enters the assertion. -/
theorem in_sum_of_simple [CharZero F] (x : A → F)
    (hx : ∃ D : T.FreeOpen, D.Fixed x) :
    x ∈ ⨆ i : {Z : Submodule F (A → F) // T.AutomorphicPart Z}, i.val := by
  haveI : Nonempty T.FreeOpen := ⟨hx.choose⟩
  obtain ⟨S,hS,ht⟩ := (unitary j T).decompose (admits T F)
  let L := T.locally F
  let Y (i : S) : Submodule F (A → F) := i.val.map L.subtype
  have he : iSup Y = L := by
    rw [sSup_eq_iSup'] at ht
    unfold Y
    rw [← Submodule.map_iSup, ht, Submodule.map_subtype_top]
  have hh (i : S) : T.AutomorphicPart (Y i) := by
    refine ⟨(hS.2 i.val i.prop).embed L.subtype_injective (fun _ _ ↦ rfl),?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact z.prop
  have hy : iSup Y ≤ ⨆ i : {Z : Submodule F (A → F) // T.AutomorphicPart Z}, i.val :=
    iSup_le fun i ↦ le_iSup (fun i : {Z : Submodule F (A → F) // T.AutomorphicPart Z} ↦ i.val)
      ⟨Y i,hh i⟩
  exact hy (he.symm ▸ (show x ∈ L from hx))

end CompactPoints
end BUFM.Control.Adeles

end
end


-- Positive.ThePointedCategoryForAnArbitraryGeometricFibre
section




/-! # Cofilteredness of the elements of a fibre functor -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory
universe v w u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 430000
variable {D : Type v} [Category.{w} D] (F G : D ⥤ FintypeCat.{v})
    [GaloisCategory D] [FiberFunctor F] [FiberFunctor G] {C B : D}

open CategoryTheory.Limits

theorem cofiltered : IsCofilteredOrEmpty (F ⋙ FintypeCat.incl).Elements where
  cone_objs X Y := by
    let z := (fiberBinaryProductEquiv F X.1 Y.1).symm (X.2,Y.2)
    exact ⟨⟨X.1 ⨯ Y.1,z⟩,⟨Limits.prod.fst,fiberBinaryProductEquiv_symm_fst_apply F X.2 Y.2⟩,
      ⟨Limits.prod.snd,fiberBinaryProductEquiv_symm_snd_apply F X.2 Y.2⟩,trivial⟩
  cone_maps {X Y} f g := by
    have h : F.map f.val X.2 = F.map g.val X.2 := f.prop.trans g.prop.symm
    let z := (fiberEqualizerEquiv F f.val g.val).symm ⟨X.2,h⟩
    refine ⟨⟨equalizer f.val g.val,z⟩,
      ⟨equalizer.ι f.val g.val,fiberEqualizerEquiv_symm_ι_apply F X.2 h⟩,?_⟩
    exact CategoryOfElements.ext _ _ _ (equalizer.condition _ _)

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ASectionOnAllPointedObjectsGivesANaturalTransformation
section


/-! # Existence of a map between two fibre functors by cofiltered compactness -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory
universe v w u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 430000
variable {D : Type v} [Category.{w} D] (F G : D ⥤ FintypeCat.{v})
    [GaloisCategory D] [FiberFunctor F] [FiberFunctor G] {C B : D}

open CategoryTheory.Limits

theorem exists_transformation : Nonempty (F ⟶ G) := by
  let J := (F ⋙ FintypeCat.incl).Elements
  letI : IsCofilteredOrEmpty J := cofiltered F
  let H : J ⥤ Type v := CategoryOfElements.π (F ⋙ FintypeCat.incl) ⋙ G ⋙ FintypeCat.incl
  letI : ∀ j : J, Finite (H.obj j) := fun j ↦ inferInstanceAs (Finite (G.obj j.1))
  letI : ∀ j : J, Nonempty (H.obj j) := fun j ↦
    (not_initial_iff_fiber_nonempty G j.1).mp
      ((not_initial_iff_fiber_nonempty F j.1).mpr ⟨j.2⟩)
  obtain ⟨z,hz⟩ := nonempty_sections_of_finite_cofiltered_system H
  refine ⟨{ app := fun X x ↦ z ⟨X,x⟩, naturality := ?_ }⟩
  intro X Y j
  exact FintypeCat.hom_ext _ _ (fun x ↦
    (@hz ⟨X,x⟩ ⟨Y,F.map j x⟩ ⟨j,rfl⟩).symm)

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.NaturalTransformationsOfFibreFunctorsAreIsomorphisms
section


/-! # Every transformation of fibre functors is an isomorphism -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory
universe v w u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 430000
variable {D : Type v} [Category.{w} D] (F G : D ⥤ FintypeCat.{v})
    [GaloisCategory D] [FiberFunctor F] [FiberFunctor G] {C B : D}

open CategoryTheory.Limits

theorem component_injective (q : F ⟶ G) (X : D) : Function.Injective (q.app X) := by
  obtain ⟨A,a,hA,h⟩ := exists_galois_representative F X
  intro x y he
  obtain ⟨f,rfl⟩ := h.surjective x
  obtain ⟨g,rfl⟩ := h.surjective y
  have eq : f = g := evaluation_injective_of_isConnected G A X (q.app A a)
    ((FunctorToFintypeCat.naturality F G q f a).symm.trans
      (he.trans (FunctorToFintypeCat.naturality F G q g a)))
  rw [eq]

theorem path_exists : Nonempty (F ≅ G) := by
  obtain ⟨q⟩ := exists_transformation F G
  obtain ⟨r⟩ := exists_transformation G F
  have h (X : D) : Function.Bijective (q.app X) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨component_injective F G q X,le_antisymm
      (Fintype.card_le_of_injective _ (component_injective F G q X))
      (Fintype.card_le_of_injective _ (component_injective G F r X))⟩
  exact ⟨NatIso.ofComponents
    (fun X ↦ FintypeCat.equivEquivIso (Equiv.ofBijective _ (h X)))
    (fun f ↦ q.naturality f)⟩

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ExtensionOfPrimaryCharactersOfGroupsOfBoundedExponent
section



/-! # Extending primary characters over groups killed by a power of p -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

abbrev Char (p : ℕ) [Fact p.Prime] (X : Type u) [AddCommGroup X] := X →+ primary p

theorem extend (i : Z →+ X) (hi : Function.Injective i) (hx : ∀ x : X, p^b • x = 0)
    (w : Char p Z) : ∃ f : Char p X, ∀ z, f (i z) = w z := by
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible CompactSupport.Circle).extension_property_addMonoidHom
    i hi ((primary p).subtype.comp w)
  have h (x : X) : f x ∈ primary p :=
    exists_addOrderOf_eq_prime_pow_iff.mpr ⟨b,by rw [← map_nsmul,hx,map_zero]⟩
  exact ⟨f.codRestrict _ h,fun z ↦ Subtype.ext (DFunLike.congr_fun hf z)⟩

theorem lift_eq {q : Z →+ H} (hq : Function.Surjective q) {f : Char p Z}
    (h : q.ker ≤ f.ker) (z : Z) : q.liftOfSurjective hq ⟨f,h⟩ (q z) = f z := by
  simp

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.CyclesAndBoundariesInTheContinuousCochainDual
section


/-! # Dual cycles annihilate boundaries and dual boundaries factor through the next differential -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable (i : Z →+ X) (q : Z →+ H) (d : X →+ Y)

def pull (p : ℕ) [Fact p.Prime] : Char p Y →+ Char p X where
  toFun g := g.comp d
  map_zero' := rfl
  map_add' _ _ := rfl

def cycles (p : ℕ) [Fact p.Prime] : AddSubgroup (Char p X) where
  carrier := {f | ∀ z, q z = 0 → f (i z) = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg z hz := by rw [AddMonoidHom.add_apply,hf z hz,hg z hz,zero_add]
  neg_mem' {f} hf z hz := by rw [AddMonoidHom.neg_apply,hf z hz,neg_zero]

abbrev atDegree (p : ℕ) [Fact p.Prime] :=
  coho (pull d p).range (cycles i q p)

abbrev classOf (p : ℕ) [Fact p.Prime] :=
  cl (pull d p).range (cycles i q p)

theorem factors (hy : ∀ y : Y, p^b • y = 0) (f : Char p X)
    (h : ∀ x, d x = 0 → f x = 0) : f ∈ (pull d p).range := by
  have he : d.rangeRestrict.ker ≤ f.ker :=
    fun x hx ↦ h x (congrArg Subtype.val (show d.rangeRestrict x = 0 from hx))
  obtain ⟨g,hg⟩ := extend d.range.subtype Subtype.val_injective hy
    (d.rangeRestrict.liftOfSurjective d.rangeRestrict_surjective ⟨f,he⟩)
  exact ⟨g,AddMonoidHom.ext fun x ↦
    (hg (d.rangeRestrict x)).trans (lift_eq d.rangeRestrict_surjective he x)⟩

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.RestrictionOfDualCocyclesToCohomologyClasses
section


/-! # Evaluation on cycles factors through both cohomology groups -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable (i : Z →+ X) (q : Z →+ H) (d : X →+ Y)

variable (hq : Function.Surjective q) (hd : ∀ z, d (i z) = 0)

def restricted (hq : Function.Surjective q) : cycles i q p →+ Char p H where
  toFun f := q.liftOfSurjective hq ⟨f.val.comp i,fun z hz ↦ f.property z hz⟩
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := hq x
    simp
  map_add' f g := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := hq x
    simp

theorem restricted_apply (f : cycles i q p) (z : Z) :
    restricted i q hq f (q z) = f.val (i z) :=
  lift_eq hq (f := f.val.comp i) (fun y hy ↦ f.property y hy) z

def evaluate (hq : Function.Surjective q) (hd : ∀ z, d (i z) = 0) :
    atDegree i q d p →+ Char p H :=
  descent (classOf i q d p) (onto _ _) (restricted i q hq) (by
    intro f hf
    obtain ⟨g,hg⟩ := (zero_iff (B := (pull d p).range) f).mp hf
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := hq x
    rw [restricted_apply,← hg]
    change g (d (i z)) = 0
    rw [hd,map_zero])

theorem evaluate_apply (f : cycles i q p) (z : Z) :
    evaluate i q d hq hd (classOf i q d p f) (q z) = f.val (i z) := by
  rw [evaluate,descent_apply,restricted_apply]

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.CohomologyOfThePrimaryCharacterComplexInEveryBoundedExponent
section


/-! # Dualizing a complex of groups of bounded exponent commutes with cohomology -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable (i : Z →+ X) (q : Z →+ H) (d : X →+ Y)

variable (hi : Function.Injective i) (hq : Function.Surjective q)
    (he : ∀ x, d x = 0 ↔ ∃ z, i z = x)
    (hx : ∀ x : X, p^b • x = 0) (hy : ∀ y : Y, p^b • y = 0)

def characters (hi : Function.Injective i) (hq : Function.Surjective q)
    (he : ∀ x, d x = 0 ↔ ∃ z, i z = x)
    (hx : ∀ x : X, p^b • x = 0) (hy : ∀ y : Y, p^b • y = 0) :
    atDegree i q d p ≃+ Char p H := by
  have hd : ∀ z, d (i z) = 0 := fun z ↦ (he _).mpr ⟨z,rfl⟩
  refine AddEquiv.ofBijective (evaluate i q d hq hd) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    obtain ⟨f,rfl⟩ := onto _ _ x
    apply (zero_iff f).mpr
    apply factors d hy
    intro y hy
    obtain ⟨z,rfl⟩ := (he _).mp hy
    rw [← evaluate_apply i q d hq hd f z]
    exact DFunLike.congr_fun h (q z)
  intro l
  obtain ⟨f,hf⟩ := extend i hi hx (l.comp q)
  have hc : f ∈ cycles i q p := fun z hz ↦
    (hf z).trans (by rw [AddMonoidHom.comp_apply,hz,map_zero])
  refine ⟨classOf i q d p ⟨f,hc⟩,AddMonoidHom.ext fun x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := hq x
  exact (evaluate_apply i q d hq hd _ z).trans (hf z)

theorem characters_apply (f : cycles i q p) (z : Z) :
    characters i q d hi hq he hx hy (classOf i q d p f) (q z) = f.val (i z) :=
  evaluate_apply i q d hq (fun a ↦ (he _).mpr ⟨a,rfl⟩) _ z

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.ContinuousOneAndTwoCochainsAsAdditiveSubgroups
section




/-! # Degrees zero, one and two of the continuous inhomogeneous complex -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

def one (G M : Type u) [TopologicalSpace G] [AddCommGroup M] : AddSubgroup (G → M) where
  carrier := {f | IsLocallyConstant f}
  zero_mem' := IsLocallyConstant.const _
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

def two (G M : Type u) [TopologicalSpace G] [AddCommGroup M] : AddSubgroup (G → G → M) where
  carrier := {f | LC₂ f}
  zero_mem' := IsLocallyConstant.const _
  add_mem' {f g} hf hg := IsLocallyConstant.add (show LC₂ f from hf) (show LC₂ g from hg)
  neg_mem' {f} hf := IsLocallyConstant.neg (show LC₂ f from hf)

def zeroDiff (ha : IsLocallyConstant A) : M →+ one G M :=
  (dZero A).codRestrict _ fun x ↦ (coboundary ha x).1

def insert (A : Action G M) : cocycles A →+ one G M :=
  (cocycles A).subtype.codRestrict _ fun x ↦ (show Z₁ A x.val from x.property).1

def oneDiff [IsTopologicalGroup G] (ha : IsLocallyConstant A) : one G M →+ two G M where
  toFun f := ⟨d₁ A f.val,d_one_lc ha f.property⟩
  map_zero' := Subtype.ext (by funext g h; simp [d₁])
  map_add' f g := Subtype.ext (by
    funext x y
    change d₁ A (f.val + g.val) x y = d₁ A f.val x y + d₁ A g.val x y
    simp only [d₁,Pi.add_apply,map_add]
    abel)

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end
