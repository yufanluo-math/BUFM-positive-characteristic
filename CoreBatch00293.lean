import CoreBatch00285
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Data.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Finsupp.Encodable
import CoreBatch00287
import CoreBatch00280
import CoreBatch00250
import CoreBatch00118
import CoreBatch00283
import CoreBatch00259


-- Positive.ComplexComparison
section





/-! # Comparison of the algebraic closure of a local field with the complex numbers -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

variable {E : Type u} [Field E] [Algebra R E]

open Cardinal

theorem complex [Finite (ResidueField R)] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic R E] (hi : Function.Injective (algebraMap R E)) :
    Nonempty (ℂ ≃+* E) := by
  haveI : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr hi
  have hc : #E = 𝔠 := by
    have he := Algebra.IsAlgebraic.cardinalMk_le_max R E
    rw [Digits.cardinal R,max_eq_left aleph0_lt_continuum.le] at he
    exact le_antisymm he ((Digits.cardinal R).symm.trans_le (mk_le_of_injective hi))
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [Cardinal.mk_complex]
    exact aleph0_lt_continuum
  · rw [← lift_mk_eq',Cardinal.mk_complex,hc,lift_continuum,lift_continuum]

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.ComparisonOverCountable
section


/-! # A comparison of uncountable algebraically closed fields fixing a specified countable field -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open Cardinal IsAlgClosed
universe u v w
set_option maxHeartbeats 1200000

variable {E F : Type u} [Field E] [Field F] [IsAlgClosed E] [IsAlgClosed F]
set_option maxHeartbeats 2500000

/-- Transcendence bases over a countable field allow the
comparison to be fixed on that field in advance. -/
theorem over_countable (R : Type) [Field R] [Countable R] [Algebra R E] [Algebra R F]
    (hE : ℵ₀ < #E) (hF : #E = #F) : Nonempty (E ≃ₐ[R] F) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R E
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R F
  have hr : #R ≤ ℵ₀ := mk_le_aleph0
  have es : #E = #s := by
    simpa using cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ hs hr hE
  have et : #F = #t := by
    simpa using cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ ht hr (hE.trans_eq hF)
  obtain ⟨e⟩ := Cardinal.eq.mp (es.symm.trans (hF.trans et))
  let U := Algebra.adjoin R (Set.range ((↑) : s → E))
  let W := Algebra.adjoin R (Set.range ((↑) : t → F))
  let g : U ≃ₐ[R] W :=
    (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv R e)).trans ht.1.aevalEquiv
  letI : IsAlgClosure U E := isAlgClosure_of_transcendence_basis _ hs
  letI : IsAlgClosure W F := isAlgClosure_of_transcendence_basis _ ht
  obtain ⟨f,hf⟩ := IsAlgClosure.equivOfEquivAux E F g.toRingEquiv
  refine ⟨{ f with commutes' := fun r ↦ ?_ }⟩
  have h := DFunLike.congr_fun hf (algebraMap R U r)
  change f (algebraMap R E r) = (g (algebraMap R U r) : F) at h
  rw [g.commutes] at h
  exact h

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.AlignCyclotomicRoots
section





/-! # Choosing a comparison with a prescribed primitive root of unity -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open Cardinal IsAlgClosed
universe u v w

variable {E F : Type u} [Field E] [Field F] [IsAlgClosed E] [IsAlgClosed F]
set_option maxHeartbeats 2500000

open Polynomial
variable [CharZero E] [CharZero F] {m : ℕ} {x : E} {y : F}

omit [IsAlgClosed E] in
theorem embeds_root (hx : IsPrimitiveRoot x m) (h : 0 < m) :
    ∃ a : AdjoinRoot (cyclotomic m ℚ) →+* E, a (AdjoinRoot.root _) = x := by
  haveI : NeZero (m : ℚ) := ⟨by exact_mod_cast h.ne'⟩
  have he : aeval x (cyclotomic m ℚ) = 0 := by
    rw [hx.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat h),minpoly.aeval]
  exact ⟨(AdjoinRoot.liftHom _ x he).toRingHom,AdjoinRoot.liftHom_root _ he⟩

theorem matching_roots (a : ℂ ≃+* E) (b : ℂ ≃+* F)
    (hx : IsPrimitiveRoot x m) (hy : IsPrimitiveRoot y m) (h : 0 < m) :
    ∃ j : E ≃+* F, j x = y := by
  let R := AdjoinRoot (cyclotomic m ℚ)
  letI : Fact (Irreducible (cyclotomic m ℚ)) := ⟨cyclotomic.irreducible_rat h⟩
  letI : Field R := inferInstanceAs (Field (AdjoinRoot (cyclotomic m ℚ)))
  haveI : Countable ℚ[X] := @Function.Injective.countable ℚ[X] (ℕ →₀ ℚ) _ _ toFinsupp_injective
  haveI : Countable R := (AdjoinRoot.mk_surjective (g:=cyclotomic m ℚ)).countable
  obtain ⟨f,hf⟩ := embeds_root hx h
  obtain ⟨g,hg⟩ := embeds_root hy h
  letI : Algebra R E := f.toAlgebra
  letI : Algebra R F := g.toAlgebra
  have he : ℵ₀ < #E := by
    have eq := Cardinal.lift_mk_eq'.mpr (show Nonempty (ℂ ≃ E) from ⟨a.toEquiv⟩)
    simpa [Cardinal.mk_complex] using (show ℵ₀ < Cardinal.lift.{0} #E by
      rw [← eq,Cardinal.mk_complex,lift_continuum]
      exact aleph0_lt_continuum)
  obtain ⟨u⟩ := over_countable R he (Cardinal.mk_congr (a.symm.trans b).toEquiv)
  refine ⟨u.toRingEquiv,?_⟩
  rw [← hf,← hg]
  exact u.commutes (AdjoinRoot.root (cyclotomic m ℚ))

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.WeilOnSimple
section


/-! # The smoothness and multiplicity inputs to local comparison -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000
variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

variable {Z₀ : MarkedSet p J} {H : ResidueMaps Z₀ P L}
    {R : ProductGroup L ι →* Module.End F W}

open Levels
variable {v : Z → F}

variable {W' : Type u} [AddCommGroup W'] [Module F W']
    {R' : ProductGroup L ι →* Module.End F W'}

open Adeles.CompactPoints Jacquet.UnitaryForm

structure WeilOnSimple {H₀ : Type u} [TopologicalSpace H₀] [Group H₀]
     (H : ResidueMaps Z₀ P L) (k : J)
    (m : localGL L ι k →* H₀) (A₁ : localGL L ι k →* Module.End F W) (ρ : G →* Matrix ι ι F) (φ τ : G) where
  [zero : CharZero F]
  [top : TopologicalSpace (localGL L ι k)]
  [group : IsTopologicalGroup (localGL L ι k)]
  [ut : TopologicalSpace (L k).Fˣ]
  [ug : IsTopologicalGroup (L k).Fˣ]
  depth : 0 < j
  n : ℕ
  D : Frame (L k) ι n
  unit : (L k).residueUnits D.unit = H.unit k
  w : F
  B : BorelModel (H.chars.levels ι) k D w
  support : D.PrincipalCriterion B.ord B.ne
  continuous : Continuous m
  Weil : Type u
  [gw : Group Weil]
  π : Weil →* G
  recip : Weil →* (L k).Fˣ
  tw : Weil →* F
  f : Weil
  u : Weil
  frob : π f = φ
  inertia : π u = τ
  uniformizer : recip f = (L k).uniformizer⁻¹
  value : recip u = (L k).unitEmbed D.unit
  unramified : tw u = 1
  twist : tw f = algebraMap O F (P.twist k).val
  comparison : ∀ ψ, D.PrincipalEmbedding B.ord B.ne A₁ ψ →
    Nonempty (Monodromy.Data ρ π (fun i ↦ galoisCharacter B.ord B.ne recip tw n (ψ i)))


variable {A₁ : Type u} {T₀ : CompactPoints A₁} {M₀ : Submodule F (A₁ → F)}
    {a : T₀.AutomorphicPart M₀} {m : localGL L ι k →* T₀.H}
    {Q₁ : Submodule F M₀}

omit [Fact p.Prime] [DecidableEq J] [Fintype J] [Algebra O F] in
theorem on_subspace (h : SimplePart (a.atPlace m) Q₁)
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)]
    (hm : Continuous m) :
    Frame.IrreducibleSmooth (P:=L k) (ι:=ι) (F:=F) (V:=↥Q₁) h.2.1.subaction := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr h.1,?_,?_⟩
  · intro v
    obtain ⟨D,hD⟩ := a.smooth _ v.val.prop
    let U : OpenSubgroup T₀.H := ⟨D.sub,D.opn⟩
    refine ⟨U.comap m hm,fun g hg ↦ ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact funext (hD _ (D.sub.inv_mem hg))
  · intro E he
    have hs : Preserved (a.atPlace m) (E.map Q₁.subtype) := by
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨h.2.1.subaction g x,he g _ hx,rfl⟩
    have hi := Submodule.map_injective_of_injective Q₁.subtype_injective
    rcases h.2.2 _ (Submodule.map_subtype_le Q₁ E) hs with hh|hh
    · left;apply hi;rwa [Submodule.map_bot]
    · right;apply hi;rwa [Submodule.map_subtype_top]

def WeilOnSimple.asLocal (h : SimplePart (a.atPlace m) Q₁)
    (B : WeilOnSimple (W:=↥Q₁) H k m h.2.1.subaction ρ φ τ)
    (C : Copies (V:=↥Q₁) (W:=↥M₀) h.2.1.subaction (a.atPlace m)) :
    LocalComparison (W:=↥M₀) H k (a.atPlace m) ρ φ τ := by
  letI := B.top
  letI := B.group
  exact { B with
    V := ↥Q₁
    s := h.2.1.subaction
    irr := on_subspace h B.continuous
    copies := C }

end BUFM.Control.Panel

end
end


-- Positive.CompareSplitSummand
section


/-! # The Weil comparison is required only for simple local components -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000
variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

variable {Z₀ : MarkedSet p J} {H : ResidueMaps Z₀ P L}
    {R : ProductGroup L ι →* Module.End F W}

open Levels
variable {v : Z → F}

variable {W' : Type u} [AddCommGroup W'] [Module F W']
    {R' : ProductGroup L ι →* Module.End F W'}

open Adeles.CompactPoints Jacquet.UnitaryForm
variable {A₁ : Type u} {T₀ : CompactPoints A₁} {M₀ : Submodule F (A₁ → F)}
    {a : T₀.AutomorphicPart M₀} {m : localGL L ι k →* T₀.H}
    {Q₁ : Submodule F M₀}

def OnSimple (H : ResidueMaps Z₀ P L) (k : J) (a : T₀.AutomorphicPart M₀)
    (m : localGL L ι k →* T₀.H) (ρ : G →* Matrix ι ι F) (φ τ : G) : Prop :=
  ∀ Q₁ : Submodule F M₀, ∀ h : SimplePart (a.atPlace m) Q₁,
    Nonempty (WeilOnSimple (W:=↥Q₁) H k m h.2.1.subaction ρ φ τ)

variable [CharZero F] {Y₀ : Type u} {P₀ : Level A₁ Y₀} {U₀ V₀ : Subgroup T₀.H}
    [MulAction (ProductGroup L ι) A₁] {q : T₀.Part (ProductGroup L ι)}
    (j₀ : ℂ ≃+* F)

include j₀ in
omit [Fintype J] in
theorem OnSimple.global (h : OnSimple H k a (q.incl.comp (enter L ι k)) ρ φ τ)
    (hu : T₀.Box q U₀ (kernelGroup (H.chars.levels ι).χ) V₀)
    (l : T₀.At P₀ U₀) (hn : M₀.comap (pull F P₀.π) ≠ ⊥) :
    Nonempty (LocalComparison (W:=↥M₀) H k
      (a.atPlace (q.incl.comp (enter L ι k))) ρ φ τ) := by
  have hr := hu.rectangular _ (single_rectangular (H.chars.levels ι) k)
  obtain ⟨D,hD,⟨c⟩⟩ := a.local_summand j₀ _ l hr hn
  obtain ⟨B₁⟩ := h D hD
  exact ⟨B₁.asLocal hD c⟩

end BUFM.Control.Panel

end
end


-- Positive.OneLevelDeeper
section



/-! # Detection of the old type through a deeper local level -/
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
namespace AutomorphicPart
variable {M : Submodule F (A → F)} (h : T.AutomorphicPart M)

theorem finite_at_open (ho : IsOpen (V : Set T.H)) :
    FiniteDimensional F (FixSpace (h.whole.comp V.subtype)) := by
  obtain ⟨D,hd,_,_,hf⟩ := h.levels ho 0
  exact Submodule.finiteDimensional_of_le (Selector.fixed_below hd)

include j in
omit [MulAction G A] in
theorem deeper [CharZero F] (m : Selector T.H G) (l : T.At P U)
    (hu : V ≤ U) (ho : IsOpen (V : Set T.H)) (hm : m.Isolates V K)
    (hn : M.comap (pull F P.π) ≠ ⊥) :
    ∃ D, ∃ b : SimplePart (h.atPlace m.inl) D,
      FiniteDimensional F (FixSpace (b.2.1.subaction.comp K.subtype)) := by
  have hne : FixSpace (h.whole.comp V.subtype) ≠ ⊥ := by
    intro hz
    exact h.contributes l hn (bot_unique ((Selector.fixed_below hu).trans hz.le))
  obtain ⟨D,hD,hE⟩ := hm.exists_supported (h.form j) (h.levels ho) hne
  exact ⟨D,hD,hm.finite hD hE (h.finite_at_open ho)⟩

end AutomorphicPart
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.OnComponents
section



/-! # Transfer on an automorphic representation before restriction to a level -/
noncomputable section
namespace BUFM.Control.Adeles
open Module
universe u v w
set_option maxHeartbeats 1200000

abbrev OnComponents (Δ : Type u) {M : Type u} (T : CompactPoints M)
    (J F H : Type u) [CommGroup Δ] [Field F] :=
  ∀ {Y : Type u} [MulAction Δ Y] {E : Submodule F (M → F)}, T.AutomorphicPart E →
    Level M Y → Subgroup T.H → (J → Translates M) → H → Prop

def Restriction {Δ M J F H I : Type u} [CommGroup Δ] [Field F] {T : CompactPoints M}
    (c : I → OnComponents Δ T J F H) (b : I → OnSpaces Δ M J F H) : Prop :=
  ∀ {Y : Type u} [MulAction Δ Y] {E : Submodule F (M → F)} {a : T.AutomorphicPart E}
    {P : Level M Y} {U : Subgroup T.H} {R : J → Translates M} {z : H} {i : I},
    T.At P U → E.comap (pull F P.π) ≠ ⊥ →
    c i a P U R z → b i P R (E.comap (pull F P.π)) z

end BUFM.Control.Adeles

end
end


-- Positive.OpenVector
section


/-! # The open stabilizer of a smooth vector and its rectangular subgroup -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}


def vectorGroup (R : H →* Module.End F V) (x : V) : Subgroup H where
  carrier := {g | R g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change R g x = x at hg
    change R h x = x at hh
    change R (g*h) x = x
    rw [map_mul,Module.End.mul_apply,hh,hg]
  inv_mem' := by
    intro g hg
    change R g x = x at hg
    exact (congrArg (R g⁻¹) hg).symm.trans (by
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl)

namespace Selector
variable (e : Selector H G)

abbrev vectorBox (R : H →* Module.End F V) (x : V) :=
  vectorGroup R x ⊓ (vectorGroup R x).comap e.applied

theorem vector_isolates (R : H →* Module.End F V) (x : V) :
    e.Isolates (e.vectorBox R x) ((vectorGroup R x).comap e.inl) where
  enter g hg := by
    refine ⟨hg,?_⟩
    change e.inl (e.out (e.inl g)) ∈ vectorGroup R x
    rw [e.left]
    exact hg
  exit _ hu := hu.2

theorem vector_fixed {x : V} (hx : x ≠ 0) :
    FixSpace (R.comp (e.vectorBox R x).subtype) ≠ ⊥ :=
  (Submodule.ne_bot_iff _).mpr ⟨x,fun u ↦ u.prop.1,hx⟩

theorem vector_elsewhere {x : V} {t : H} (ht : R t x = x) (he : e.out t = 1) :
    t ∈ e.elsewhere (e.vectorBox R x) := by
  refine ⟨⟨ht,?_⟩,he⟩
  change R (e.inl (e.out t)) x = x
  rw [he,map_one,map_one]
  rfl


end Selector

end BUFM.Jacquet

end
end


-- Positive.SupportedVector
section



/-! # Extracting a local constituent while retaining outside invariants -/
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
namespace AutomorphicPart
variable {M : Submodule F (A → F)} (h : T.AutomorphicPart M)


theorem vector_open (v : M) : IsOpen (vectorGroup h.whole v : Set T.H) := by
  obtain ⟨D,hD⟩ := h.smooth v.val v.prop
  refine Subgroup.isOpen_mono (H₁:=D.sub) ?_ D.opn
  exact fun g hg ↦ Subtype.ext (funext (hD g⁻¹ (D.sub.inv_mem hg)))

include j in
omit [MulAction G A] in
theorem at_vector [CharZero F] (m : Selector T.H G) (hm : Continuous m.applied)
    {v : M} (hv : v ≠ 0) :
    ∃ D : Submodule F M, SimplePart (h.atPlace m.inl) D ∧
      ∀ t, h.whole t v = v → m.out t = 1 → ∀ w ∈ D, h.whole t w = w := by
  have ho : IsOpen (m.vectorBox h.whole v : Set T.H) :=
    (h.vector_open v).inter ((h.vector_open v).preimage hm)
  obtain ⟨D,hD,he⟩ := (m.vector_isolates h.whole v).exists_supported (h.form j)
    (h.levels ho) (m.vector_fixed hv)
  exact ⟨D,hD,fun t ht hi w hw ↦ he hw ⟨t,m.vector_elsewhere ht hi⟩⟩

include j in
omit [MulAction G A] in
theorem local_copy [CharZero F] (m : Selector T.H G) (hm : Continuous m.applied)
    (hs : ∀ D : Submodule F M, ∀ b : SimplePart (h.atPlace m.inl) D,
      FixSpace (F:=F) (V:=↥D) (b.2.1.subaction.comp K.subtype) ≠ ⊥)
    {v : M} (hv : v ≠ 0) :
    ∃ w : M, w ≠ 0 ∧ (∀ t, h.whole t v = v → m.out t = 1 → h.whole t w = w) ∧
        ∀ k ∈ K, h.whole (m.inl k) w = w := by
  obtain ⟨D,b,he⟩ := h.at_vector j m hm hv
  obtain ⟨w,hw,hne⟩ := (Submodule.ne_bot_iff _).mp (hs D b)
  exact ⟨w.val,fun hz ↦ hne (Subtype.ext hz),fun t ht hi ↦ he _ ht hi _ w.prop,
    fun k hk ↦ congrArg Subtype.val (hw ⟨k,hk⟩)⟩


end AutomorphicPart
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.ProductAway
section


/-! # Finite support in a product of local compact subgroups -/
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
variable {M : Submodule F (A → F)} {a : T.AutomorphicPart M}

structure ProductAway (V : Subgroup T.H) (I : Type u) where
  localGroup : I → Type u
  [group : ∀ i, Group (localGroup i)]
  proj : ∀ i, Selector T.H (localGroup i)
  cont : ∀ i, Continuous (proj i).applied
  level : ∀ i, Subgroup (localGroup i)
  factors : ∀ i, (proj i).Isolates V (level i)
  apart : ∀ i k, i ≠ k → ∀ g, (proj i).out ((proj k).inl g) = 1
  basis : ∀ U : Subgroup T.H, IsOpen (U : Set T.H) → ∃ s : Finset I,
    ∀ g ∈ V, (∀ i ∈ s, (proj i).out g = 1) → g ∈ U

attribute [instance] ProductAway.group

namespace ProductAway
variable (B : ProductAway V I)

def tailSub (s : Finset I) : Subgroup T.H :=
  V ⊓ ⨅ i ∈ s, (B.proj i).out.ker

theorem mem_tail (s : Finset I) (g : T.H) :
    g ∈ B.tailSub s ↔ g ∈ V ∧ ∀ i ∈ s, (B.proj i).out g = 1 := by
  simp only [tailSub,Subgroup.mem_inf,Subgroup.mem_iInf,MonoidHom.mem_ker]

theorem enter_tail [DecidableEq I] (i : I) (s : Finset I) (hi : i ∉ s) (g : T.H)
    (hg : g ∈ B.tailSub s) : (B.proj i).side g ∈ B.tailSub (insert i s) := by
  obtain ⟨hv,hs⟩ := (B.mem_tail _ _).mp hg
  refine (B.mem_tail _ _).mpr ⟨(B.proj i).side_mem (B.factors i).rectangle _ hv,?_⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact (B.proj k).unmarked _
  have hki : k ≠ i := fun he ↦ hi (he ▸ hk)
  rw [Selector.side,map_mul,map_inv,B.apart k i hki,hs k hk,inv_one,one_mul]

end ProductAway
end CompactPoints

end BUFM.Control.Adeles

end
end


-- Positive.RemoveException
section


/-! # Enlarging the stabilizer at one place without disturbing the other invariants -/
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
variable {M : Submodule F (A → F)} {a : T.AutomorphicPart M}

namespace ProductAway
variable (B : ProductAway V I)

def InvariantsAt (i : I) (a : T.AutomorphicPart M) : Prop :=
  ∀ D : Submodule F M, ∀ b : SimplePart (a.atPlace (B.proj i).inl) D,
    FixSpace (F:=F) (V:=↥D) (b.2.1.subaction.comp (B.level i).subtype) ≠ ⊥

def HasVector (a : T.AutomorphicPart M) (H : Subgroup T.H) :=
  ∃ v : M, v ≠ 0 ∧ ∀ t ∈ H, a.whole t v = v

include j in
theorem remove [DecidableEq I] [CharZero F] {i : I} {s : Finset I} (hi : i ∉ s)
    (ha : B.InvariantsAt i a) (h : HasVector a (B.tailSub (insert i s))) :
    HasVector a (B.tailSub s) := by
  obtain ⟨v,hv,ht⟩ := h
  obtain ⟨w,hw,he,hk⟩ := a.local_copy j (B.proj i) (B.cont i) ha hv
  refine ⟨w,hw,?_⟩
  intro g hg
  have ho := (B.factors i).exit _ ((B.mem_tail _ _).mp hg).1
  have hb := he _ (ht _ (B.enter_tail i s hi _ hg)) ((B.proj i).unmarked g)
  rw [← (B.proj i).factor g,map_mul,Module.End.mul_apply,hk _ ho,hb]

include j in
theorem assemble [CharZero F] (ha : ∀ i, B.InvariantsAt i a) : HasVector a V := by
  classical
  have hu : ∀ s : Finset I, HasVector a (B.tailSub s) → HasVector a V := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rintro ⟨v,hv,ht⟩
      exact ⟨v,hv,fun g hg ↦ ht _ ((B.mem_tail _ _).mpr ⟨hg,by simp⟩)⟩
    | @insert i s hi ih => exact fun h ↦ ih (B.remove j hi (ha i) h)
  obtain ⟨x,hx,hn⟩ := (Submodule.ne_bot_iff _).mp a.simple.1
  let v : M := ⟨x,hx⟩
  obtain ⟨s,hs⟩ := B.basis _ (a.vector_open v)
  exact hu s ⟨v,fun he ↦ hn (congrArg Subtype.val he),
    fun g hg ↦ hs g ((B.mem_tail _ _).mp hg).1 ((B.mem_tail _ _).mp hg).2⟩

end ProductAway
end CompactPoints

end BUFM.Control.Adeles

end
end


-- Positive.TransitiveCopies
section


/-! # Composing two families of generating intertwiners -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}


namespace Copies

def trans (A : Copies r s) (B : Copies s t) : Copies r t where
  indices := A.indices × B.indices
  map ij := (B.map ij.2).comp (A.map ij.1)
  intertwine ij g v := by rw [comp_apply,A.intertwine,B.intertwine,comp_apply]
  gen := by
    apply top_unique
    rw [← B.gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,w,rfl⟩
    let Z' : Submodule F Z := Submodule.span F
      {z | ∃ a : A.indices × B.indices, ∃ v, B.map a.2 (A.map a.1 v) = z}
    have ht : ⊤ ≤ Z'.comap (B.map j) := by
      rw [← A.gen]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,v,rfl⟩
      exact (show B.map j (A.map i v) ∈ Z' from Submodule.subset_span ⟨(i,j),v,rfl⟩)
    exact ht (show w ∈ (⊤ : Submodule F W) from Submodule.mem_top)

def self (r : G →* Module.End F V) : Copies r r where
  indices := PUnit
  map _ := LinearMap.id
  intertwine _ _ _ := rfl
  gen := Submodule.eq_top_iff'.mpr fun x ↦ Submodule.subset_span ⟨PUnit.unit,x,rfl⟩

end Copies

end BUFM.Jacquet

end
end


-- Positive.SphericalOccurrence
section




/-! # A single spherical subquotient suffices, regardless of multiplicity -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel Adeles Jacquet Jacquet.UnitaryForm Jacquet.Series
variable {A Y F ι : Type u} [Field F] [Fintype ι] {w : Fˣ} {z : ι → F}
    {Q : Level A Y} {R : ℕ → Translates A} {s : Set (Y → F)} {y : Y → F} {j q : ℕ}
    {T : CompactPoints A} {U : Subgroup T.H} {M : Submodule F (A → F)}
    {a : T.AutomorphicPart M}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 140000

variable [LinearOrder ι] {P : Panel.Place.{u}} {d : P.Valuation}
    {W Z : Type u} [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : GL ι P.F →* Module.End F W} {r' : GL ι P.F →* Module.End F Z}

structure PrincipalOccurrence (d : P.Valuation) (w : Fˣ) (z : ι → F)
    (r : GL ι P.F →* Module.End F W) where
  hz : ∀ i, z i ≠ 0
  V : Type u
  [add : AddCommGroup V]
  [mod : Module F V]
  t : GL ι P.F →* Module.End F V
  smooth : Smooth (t.comp (P.hyp ι).subtype)
  realize : V →ₗ[F] (GL ι P.F → F)
  faithful : Function.Injective realize
  left : ∀ v, LeftRule (inducing d w z hz) (realize v)
  translate : ∀ g v x, realize (t g v) x = realize v (x*g)
  quotient : V →ₗ[F] W
  onto : Function.Surjective quotient
  commute : ∀ g v, quotient (t g v) = r g (quotient v)

attribute [instance] PrincipalOccurrence.add PrincipalOccurrence.mod

def PrincipalOccurrence.image (D : PrincipalOccurrence d w z r) (C : Copies r r') :
    PrincipalImage d w z r' := by
  let A₀ : Copies D.t r :=
    { indices := PUnit
      map _ := D.quotient
      intertwine _ := D.commute
      gen := Submodule.eq_top_iff'.mpr fun y ↦ by
        obtain ⟨v,rfl⟩ := D.onto y
        exact Submodule.subset_span ⟨PUnit.unit,v,rfl⟩ }
  let B := A₀.trans C
  exact { D with
    B := B.indices
    maps := B.map
    intertwine := B.intertwine
    generated := B.gen }

end BUFM.Isobaric.Chamber

end
end


-- Positive.SphericalSite
section


/-! # Spherical models from a split place and its unramified constituent -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel Adeles Jacquet Jacquet.UnitaryForm Jacquet.Series
variable {A Y F ι : Type u} [Field F] [Fintype ι] {w : Fˣ} {z : ι → F}
    {Q : Level A Y} {R : ℕ → Translates A} {s : Set (Y → F)} {y : Y → F} {j q : ℕ}
    {T : CompactPoints A} {U : Subgroup T.H} {M : Submodule F (A → F)}
    {a : T.AutomorphicPart M}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 140000

structure SphericalSite (T : CompactPoints A) (ι : Type u) [Fintype ι] (q : ℕ)
    (R : ℕ → Translates A) where
  κ : Type u
  [fin : Fintype κ]
  [ord : LinearOrder κ]
  e : κ ≃ ι
  P : Panel.Place.{u}
  d : P.Valuation
  size : Fintype.card P.K = q
  [act : MulAction (GL κ P.F) A]
  factor : T.Part (GL κ P.F)
  steps : ∀ j, ∃ D : Places κ (min j (Fintype.card ι)), Lists (P.hyp κ) (step P D.val) (R j)

attribute [instance] SphericalSite.fin SphericalSite.ord SphericalSite.act

namespace SphericalSite
variable (S : SphericalSite T ι q R)

def standard (U : Subgroup T.H) := S.factor.factorMap.Isolates U (S.P.hyp S.κ)

def realizes (a : T.AutomorphicPart M) (w : Fˣ) (z : ι → F) : Prop :=
  ∀ D : Submodule F M, ∀ b : SimplePart (a.atPlace S.factor.incl) D,
    FixSpace (V:=↥D) (F:=F) (b.2.1.subaction.comp (S.P.hyp S.κ).subtype) ≠ ⊥ →
    Nonempty (PrincipalOccurrence (W:=↥D) S.d w (z ∘ S.e) b.2.1.subaction)

variable {S} (j₀ : ℂ ≃+* F) [CharZero F]

include j₀ in
theorem realizes.model (hs : S.realizes a w z) (hu : S.standard U) (l : T.At Q U)
    (hn : M.comap (pull F Q.π) ≠ ⊥) :
    Nonempty (SphericalModel Q R (M.comap (pull F Q.π)) w z q) := by
  obtain ⟨D,b,hD,_⟩ := a.factor j₀ S.factor.factorMap l hu hn
  obtain ⟨C⟩ := hs D b hD
  refine ⟨{ S with
    fixed := S.factor.fixed hu l
    W := ↥M
    r := a.atPlace S.factor.incl
    image := C.image (S.factor.factorMap.translates a.irreducible b)
    C := a.opAt S.factor
    contains := ?_ }⟩
  exact fun y hy ↦ a.contains S.factor hy

end SphericalSite

end BUFM.Isobaric.Chamber

end
end


-- Positive.PrincipalTransport
section



/-! # Transport of principal series embeddings and quotients -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000
open Control Control.Panel Adeles Jacquet Jacquet.UnitaryForm Jacquet.Series
variable {A Y F ι : Type u} [Field F] [Fintype ι] {w : Fˣ} {z : ι → F}
    {Q : Level A Y} {R : ℕ → Translates A} {s : Set (Y → F)} {y : Y → F} {j q : ℕ}
    {T : CompactPoints A} {U : Subgroup T.H} {M : Submodule F (A → F)}
    {a : T.AutomorphicPart M}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 140000


variable [LinearOrder ι] {P : Panel.Place.{u}} {d : P.Valuation}
    {W Z : Type u} [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : GL ι P.F →* Module.End F W} {r' : GL ι P.F →* Module.End F Z}

def PrincipalOccurrence.quot (B : PrincipalOccurrence d w z r)
    (f : W →ₗ[F] Z) (hf : Function.Surjective f)
    (he : ∀ g v, f (r g v) = r' g (f v)) : PrincipalOccurrence d w z r' :=
  { B with
    quotient := f.comp B.quotient
    onto := hf.comp B.onto
    commute := fun g v ↦ by rw [LinearMap.comp_apply,B.commute,he,LinearMap.comp_apply] }

variable {n : ℕ} {D : Frame P ι n} {y₀ : F} {hy : y₀ ≠ 0} {χ : ι → P.Fˣ →* F}
    [TopologicalSpace P.Fˣ] [TopologicalSpace (GL ι P.F)] [IsTopologicalGroup (GL ι P.F)]

def restrictPrincipal (B : D.PrincipalEmbedding d hy r' χ)
    (f : W →ₗ[F] Z) (hf : Function.Injective f)
    (he : ∀ g v, f (r g v) = r' g (f v)) : D.PrincipalEmbedding d hy r χ where
  smooth := B.smooth
  map := B.map.comp f
  inj := B.inj.comp hf
  equiv g v := by rw [LinearMap.comp_apply,he,B.equiv,LinearMap.comp_apply]

end BUFM.Isobaric.Chamber

end
end


-- Positive.FactorCoordinates
section


/-! # Separating functionals for a simple split constituent of a global summand -/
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

def rightAt (T : CompactPoints A) (m : G →* T.H) (g : G) (a : A) :=
  T.translate (m g)⁻¹ a

namespace AutomorphicPart
variable {M : Submodule F (A → F)} (h : T.AutomorphicPart M)

def functionModel (m : G →* T.H) : ActionModel (T.rightAt m) (h.atPlace m) where
  f := M.subtype
  faithful := M.subtype_injective
  translate _ _ _ := rfl

omit [MulAction G A] in
theorem over (m : G →* T.H) {y : X → F} (hy : y ∈ M.comap (pull F P.π)) :
    ∃ v, (h.functionModel m).Over P v y := ⟨⟨_,hy⟩,fun _ ↦ rfl⟩

omit [MulAction G A] in
theorem separating (m : Selector T.H G) {D : Submodule F M}
    (b : SimplePart (h.atPlace m.inl) D) (P : Level A X) :
    ∃ c : SummandFactor (V:=↥D) (F:=F) (T.rightAt m.inl) b.2.1.subaction,
      ∀ y ∈ M.comap (pull F P.π), ∃ w, c.model.Over P w y := by
  obtain ⟨f,he,hs⟩ := m.projections (R:=h.whole) (D:=D) h.irreducible b
  refine ⟨{ H := ↥M
            action := h.atPlace m.inl
            model := h.functionModel m.inl
            I := T.H
            b := f
            equiv := he
            separates := hs },?_⟩
  exact fun _ hy ↦ h.over m.inl hy

end AutomorphicPart
end CompactPoints


end BUFM.Control.Adeles

end
end
