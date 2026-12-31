import CoreBatch16190


-- JrAutoUnitaryTensor
section



/-! # A global invariant form restricts to each local factor -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

/-- Positive definite invariant Hermitian form on an algebraic
representation over the lifted complex numbers. -/
def unitarizable {G X : Type u} [AddCommGroup X] [Module (ULift.{u} ℂ) X]
    (r : G → Module.End (ULift.{u} ℂ) X) : Prop :=
  ∃ b : X → X → ℂ, (∀ x y z, b (x+y) z = b x z + b y z) ∧
    (∀ (a : ULift.{u} ℂ) x y, b (a • x) y = a.down * b x y) ∧
    (∀ x y, b y x = conj (b x y)) ∧ (∀ x ≠ 0, 0 < (b x x).re) ∧
    ∀ g x y, b (r g x) (r g y) = b x y

theorem unitarizable.restrict {G H X V : Type u}
    [AddCommGroup X] [Module (ULift.{u} ℂ) X]
    [AddCommGroup V] [Module (ULift.{u} ℂ) V]
    {r : G → Module.End (ULift.{u} ℂ) X} {a : H → Module.End (ULift.{u} ℂ) V}
    (h : unitarizable r) (e : V →ₗ[ULift.{u} ℂ] X) (hi : Function.Injective e)
    (f : H → G) (he : ∀ g x, e (a g x) = r (f g) (e x)) : unitarizable a := by
  obtain ⟨b,hb,hl,hc,hp,ht⟩ := h
  exact ⟨fun x y ↦ b (e x) (e y),fun x y z ↦ by dsimp only; rw [map_add,hb],
    fun c x y ↦ by dsimp only; rw [map_smul,hl],fun _ _ ↦ hc _ _,
    fun x hx ↦ hp (e x) (fun h₁ ↦ hx (hi (h₁.trans (map_zero e).symm))),
    fun g x y ↦ by dsimp only; rw [he,he,ht]⟩

/-- A finite adelic unitarizable representation with the indicated
irreducible tensor factors. -/
def unitaryTensor (V : ∀ v : Place K, LocalSpace (panel v) (Ix.{u} n)) : Prop :=
  ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module (ULift.{u} ℂ) X) (_ : Nontrivial X)
    (r : FiniteGL K n →* Module.End (ULift.{u} ℂ) X), unitarizable r ∧
      ∀ v : Place K, Nonempty (CuspidalTensor.Factor (k:=ULift.{u} ℂ)
        (V:=(V v).space) (X:=X) (V v).r (fun g ↦ r (onePlace v n g)))

theorem unitaryTensor.component {V : ∀ v : Place K, LocalSpace (panel v) (Ix.{u} n)}
    (h : unitaryTensor V) (v : Place K) (hs : (V v).simple) :
    unitarizable (V v).r := by
  obtain ⟨X,_,_,_,r,hu,ht⟩ := h
  obtain ⟨F⟩ := ht v
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  obtain ⟨m,w,hw⟩ := F.on_pure (LinearMap.id : X →ₗ[ULift.{u} ℂ] X) (fun h₀ ↦ hx (DFunLike.congr_fun h₀ x))
  have he (g x) : F.insert m ((V v).r g x) = r (onePlace v n g) (F.insert m x) :=
    (F.act g x m).symm
  refine hu.restrict (F.insert m) ?_ (onePlace v n) he
  apply LinearMap.ker_eq_bot.mp
  refine (CuspidalModel.isSimple hs (LinearMap.ker (F.insert m)) ?_).resolve_right ?_
  · intro g x hx
    exact LinearMap.mem_ker.mpr ((he g x).trans (by rw [LinearMap.mem_ker.mp hx,map_zero]))
  intro htop
  exact hw (DFunLike.congr_fun (LinearMap.ker_eq_top.mp htop) w)

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.unitaryTensor.component

end


-- JrAutoUnitaryDual
section


/-! # The unitary dual in Langlands coordinates -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

/-- The unitary dual in local Langlands coordinates. -/
def unitaryLabel (Y : CuspidalData.{u}) (v : Place K) (x : IrrepLabel v) : Prop :=
  ∃ n : ℕ, ∃ hn : 0 < n,
    letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
    ∃ V : LocalSpace (panel v) (Ix.{u} n), ∃ hs : V.simple, unitarizable V.r ∧
      parameterCode ((Y.correspondence.atPlace v).param V hs) = x

/-- Local representation rings with the unitary dual interpreted by
the existence of an invariant positive form. -/
abbrev Rings (Y : CuspidalData.{u}) :=
  {C : Collection Y // ∀ {F : Type u} [Field F] [NumberField F] (v : Place F),
    (C v).products.unitary = unitaryLabel Y v}

theorem TensorClass.code (T : TensorClass K n) (Y : CuspidalData.{u}) (v : Place K)
    [Nonempty (Ix.{u} n)] :
    (T.profile Y).label v =
      parameterCode ((Y.correspondence.atPlace v).param (T.V v) (T.simple v)) :=
  code_at_rank (n:=n) (by simp) _

theorem TensorClass.unitary (T : TensorClass K n) (C : Rings Y)
    (h : unitaryTensor T.V) (v : Place K) :
    (C.val v).products.unitary ((T.profile Y).label v) := by
  rw [C.property v]
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,T.positive⟩⟩⟩
  exact ⟨n,T.positive,T.V v,T.simple v,h.component v (T.simple v),(T.code Y v).symm⟩

theorem Rings.on_cusp (C : Rings Y) (π : cusp Y K n)
    (h : unitaryTensor ((Y.factors.all K n).space π)) (v : Place K) :
    (C.val v).products.unitary (atCode Y π v) := by
  rw [C.property v]
  let F := Y.factors.all K n
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  exact ⟨n,F.positive π,F.space π v,F.simple π v,h.component v (F.simple π v),
    (raw_code (v:=v) Y π).symm⟩

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Rings.on_cusp
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TensorClass.unitary

end


-- JrAutoResidual
section


/-! # The discrete spectrum in automorphic tensor coordinates -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

abbrev DiscreteSpectrum.{a} :=
  ∀ (F : Type a) [Field F] [NumberField F] (r : ℕ), Set (TensorClass F r)

def occupied (Y : CuspidalData.{u}) (μ : DiscreteSpectrum.{u})
    (F : Type u) [Field F] [NumberField F] : Set (DiscreteClass F) :=
  {D | ∃ (n : ℕ) (T : TensorClass F n), T ∈ μ F n ∧ T.profile Y = D}

/-- The quotient of the ordered induction attached to a unitary
cuspidal representation, in finite and infinitesimal coordinates.
The same cusp and string length occur at all places. -/
structure SpehOrigin (Y : CuspidalData.{u}) (C : Collection Y) (D : TensorClass K n) where
  a : ℕ
  b : ℕ
  pos : 0 < a
  length : 0 < b
  rank : a * b = n
  π : cusp Y K a
  unitary : unitaryTensor ((Y.factors.all K a).space π)
  quotient : ∀ v : Place K,
    (C v).products.quotient
      ((List.ofFn fun j : Fin b ↦ (C v).products.twist ((b : ℤ) - 1 - 2 * j.val)
        ((C v).products.atom (atCode Y π v))).prod) ((D.profile Y).label v)
  inf : ∀ s : Emb K, ∃ e : Fin b × Fin a ≃ Fin n, ∀ j i,
    D.inf s (e (j,i)) = ((catalog Y).cusps K a).infinitesimal π s i +
      (((b : ℂ)-1)/2 - (j.val : ℂ))

def residual (Y : CuspidalData.{u}) (C : Collection Y) (μ : DiscreteSpectrum.{u}) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {r : ℕ} (T : TensorClass F r), T ∈ μ F r →
    unitaryTensor T.V ∧ Nonempty (SpehOrigin Y C T)

theorem SpehOrigin.character {C : Collection Y} {T : TensorClass K n}
    (B : SpehOrigin Y C T) (s : Emb K) (z : ℂ) :
    (∏ j, (z - T.inf s j)) =
      ∏ j : Fin B.b, ∏ i : Fin B.a,
        (z - (((catalog Y).cusps K B.a).infinitesimal B.π s i + shiftAt B.b j)) := by
  obtain ⟨e,he⟩ := B.inf s
  rw [← Equiv.prod_comp e (fun j ↦ z - T.inf s j),Fintype.prod_prod_type]
  simp only [he,shift_eq,Isobaric.Ranks.exponent]

theorem residual.mw {C : Rings Y} {μ : DiscreteSpectrum.{u}}
    (h : residual Y C.val μ) : MoeglinWaldspurger Y C.val (occupied Y μ) := by
  rintro F _ _ _ ⟨n,T,ht,rfl⟩
  obtain ⟨hu,⟨B⟩⟩ := h T ht
  exact ⟨T.unitary C hu,⟨⟨B.a,B.b,B.pos,B.length,B.rank,B.π,C.on_cusp B.π B.unitary,
    B.quotient,B.character⟩⟩⟩

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.residual.mw

end


-- JrAutoSingleLayer
section


/-! # Unitary normalized induction has one layer in every prescribed order -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {I : Type u} [Fintype I] [LinearOrder I] [Nonempty I]
  {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {d : I → ℕ} {C : Collection Y}


theorem ProductsAt.singleton_of_unitary {X : Type u} {V : Class X → Prop}
    (P : ProductsAt V) {s t : Multiset (Class X)}
    (hs : s ≠ 0) (hu : ∀ x ∈ s, V x ∧ P.unitary x)
    (ht : Grothendieck.positive V t) (he : P.G.total t = P.G.product s) :
    t.card = 1 := by
  obtain ⟨x,hx,_,e⟩ := P.unitary_product hs hu
  have hh : Grothendieck.positive V ({x} : Multiset (Class X)) := by
    simpa [Grothendieck.positive]
  rw [P.G.total_injective ht hh (he.trans (e.trans (by simp [Grothendieck.total])))]
  exact Multiset.card_singleton _

/-- An actual, one-layer composition series for the prescribed
ordered normalized parabolic, before choosing a subquotient. -/
theorem Local.only_factor (C : Local (smoothModels Y) v)
    (D : Blocks ι (blockAt d)) (hd : ∀ i, 0 < d i)
    (U : ∀ i, Parameter (reference v) (d i))
    (hU : ∀ i, (U i).FrobeniusSemisimple)
    (hu : ∀ i, C.products.unitary (parameterCode (U i))) :
    ∃ A : Parameter (reference v) (Fintype.card ι), A.FrobeniusSemisimple ∧
      hasSeries D (smoothModels Y) U {parameterCode A} ∧
      (∏ i, C.products.G.simple (parameterCode (U i))) =
        C.products.G.simple (parameterCode A) := by
  obtain ⟨s,hs,he⟩ := C.layers d hd D U hU
  let x (i : I) := parameterCode (U i)
  let t := Finset.univ.val.map x
  have h (z) (hz : z ∈ t) : genuine v z ∧ C.products.unitary z := by
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact ⟨⟨d i,hd i,U i,hU i,rfl⟩,hu i⟩
  have ht : t ≠ 0 := by
    intro e
    have hf := congrArg Multiset.card e
    simp [t,Fintype.card_ne_zero] at hf
  have e : C.products.G.total s = C.products.G.product t := by
    rw [he,C.products.symbol_ordered]
    · simp only [← Multiset.map_coe,Finset.sort_eq]
      rfl
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨d i,hd i,U i,hU i,rfl⟩
  have hc := C.products.singleton_of_unitary ht h hs.genuine_factors e
  obtain ⟨k,B,Z,hB,hZ,hb⟩ := hs
  have hk : k = 1 := by simpa [hb] using hc
  subst k
  have h₀ : s = {parameterCode (B 0)} := by
    rw [hb]
    simp
  refine ⟨B 0,hB 0,⟨1,B,Z,hB,hZ,h₀.symm.trans hb⟩,?_⟩
  rw [h₀,Grothendieck.product,show t = Finset.univ.val.map x from rfl,
    Multiset.map_map] at e
  exact e.symm.trans (by simp [Grothendieck.total])

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Local.only_factor

end


-- JrAutoInducedMember
section


/-! # Identification of an actual subquotient of normalized induction -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {I : Type u} [Fintype I] [LinearOrder I] [Nonempty I]
  {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {d : I → ℕ} {C : Collection Y}


omit [Nonempty I] in
theorem move_tensor (D : Blocks ι (blockAt d))
    (U : ∀ i, Parameter (reference v) (d i))
    (V : ∀ i, LocalSpace (panel v) (blockAt d i))
    (W : LocalSpace (panel v) ι)
    (h : ∀ i, linkedSpaces (v:=v) (onFin (smoothModels Y) (U i)) (V i))
    (hs : LocalSpace.subquotient (v:=v) D 0 V W) :
    LocalSpace.subquotient (v:=v) D 0 (fun i ↦ onFin (smoothModels Y) (U i)) W := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  choose e he using h
  obtain ⟨X,hX,q,hq,h₁⟩ := hs
  have he' (i : I) g x :
      (e i).symm ((V i).r g x) = (onFin (smoothModels Y) (U i)).r g ((e i).symm x) := by
    apply (e i).injective
    rw [LinearEquiv.apply_symm_apply,he,LinearEquiv.apply_symm_apply]
  exact move_subquotient (PiTensorProduct.congr fun i ↦ (e i).symm)
    (Blocks.tensor_iso (P:=panel v) (d:=D)
      (C:=fun i ↦ (V i).compact)
      (H:=fun i ↦ (onFin (smoothModels Y) (U i)).compact)
      (fun i ↦ (V i).r) (fun i ↦ (onFin (smoothModels Y) (U i)).r)
      (D.normalize (panel v) (panelVal v) 0) (normScale v)
      (fun i ↦ (e i).symm) he') X hX q hq h₁

omit [Nonempty I] in
theorem has_only_label (D : Blocks ι (blockAt d))
    {U : ∀ i, Parameter (reference v) (d i)}
    {A : Parameter (reference v) (Fintype.card ι)} {W : LocalSpace (panel v) ι}
    (ht : respectsIsomorphisms Y.correspondence)
    (hA : A.FrobeniusSemisimple) (hW : W.simple)
    (h : hasSeries D (smoothModels Y) U {parameterCode A})
    (hs : LocalSpace.subquotient (v:=v) D 0 (fun i ↦ onFin (smoothModels Y) (U i)) W) :
    parameterCode ((Y.correspondence.atPlace v).param W hW) = parameterCode A := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI := hW.nonzero
  obtain ⟨Z,hZ⟩ := h.sole
  obtain ⟨e,he⟩ := Z.only_layer hZ
  obtain ⟨X,hX,q,hq,h₁⟩ := hs
  obtain ⟨f,hf⟩ := iso_of_simple_subquotient _ _ W.r
    ((smoothModels Y).simple (ι:=ι) v A.label).simple e he hX q hq h₁
  refine linked_code Y.correspondence (Y.inductionFromParameters actualInduction) ht
    W hW A hA ⟨f.symm,?_⟩
  intro g x
  apply f.injective
  rw [LinearEquiv.apply_symm_apply,hf,LinearEquiv.apply_symm_apply]

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.move_tensor
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.has_only_label

end


-- JrAutoIsobaric
section


/-! # The actual global induction, its ordered factors and its infinite type -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

/-- The discrete factors of the global transfer. The index order is
part of the parabolic. Every finite-place comparison refers to the
actual normalized induction on these same discrete factors. -/
structure TransferTuple (μ : DiscreteSpectrum.{u}) (T : TensorClass K n) where
  I : Type u
  [finite : Fintype I]
  [linear : LinearOrder I]
  rank : I → ℕ
  member : ∀ i, TensorClass K (rank i)
  valid : ∀ i, member i ∈ μ K (rank i)
  csd : ∀ i, (member i).selfDual
  size : (∑ i, rank i) = n
  D : Blocks (Ix.{u} n) (blockAt rank)
  induced : ∀ v : Place K,
    LocalSpace.subquotient (v:=v) D 0 (fun i ↦ (member i).V v) (T.V v)
  arch : ∀ s : Emb K, ∃ e : (Σ i, Fin (rank i)) ≃ Fin n, ∀ i j,
    T.inf s (e ⟨i,j⟩) = (member i).inf s j

attribute [instance] TransferTuple.finite TransferTuple.linear

def archType (T : TensorClass K n) (a : Emb K → Fin n → ℤ) : Prop :=
  ∀ s, ∃ e : Equiv.Perm (Fin n), ∀ j, T.inf s (e j) = dominantValues (a s) j

namespace TransferTuple
variable {μ : DiscreteSpectrum.{u}} {T : TensorClass K n} (R : TransferTuple μ T)
  (hl : degreeOneLaw Y.correspondence) (hG : GelfandKazhdan.{u}) (hd : DualLaw Y.correspondence)

include hl hG hd in
def partition : Partition (occupied Y μ K) n where
  I := R.I
  member i := (R.member i).profile Y
  valid i := ⟨R.rank i,R.member i,R.valid i,rfl⟩
  csd i := (R.member i).paired hl hG hd (R.csd i)
  size := R.size

theorem weights {a : Emb K → Fin n → ℤ} (h : archType T a) :
    (R.partition hl hG hd).archimedean a := by
  intro s z
  obtain ⟨e,he⟩ := R.arch s
  obtain ⟨f,hf⟩ := h s
  have h₁ := e.prod_comp fun j ↦ z - T.inf s j
  have h₂ := Equiv.prod_comp f fun j ↦ z - T.inf s j
  rw [Fintype.prod_sigma] at h₁
  simp only [he] at h₁
  simp only [hf] at h₂
  exact h₁.trans h₂.symm

end TransferTuple

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferTuple.weights

end


-- JrAutoTensorOccurrence
section


/-! # From normalized smooth subquotients to composition multiplicities -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

namespace TransferTuple
variable {μ : DiscreteSpectrum.{u}} {T : TensorClass K n} (R : TransferTuple μ T)
  (hl : degreeOneLaw Y.correspondence) (hG : GelfandKazhdan.{u}) (hd : DualLaw Y.correspondence)

variable {C : Rings Y}

theorem local_class (ht : respectsIsomorphisms Y.correspondence)
    (mw : residual Y C.val μ) (v : Place K) :
    (∏ i, (C.val v).products.G.simple (((R.member i).profile Y).label v)) =
      (C.val v).products.G.simple ((T.profile Y).label v) := by
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,T.positive⟩⟩⟩
  haveI : Nonempty R.I := by
    by_contra hf
    letI : IsEmpty R.I := not_nonempty_iff.mp hf
    have he := R.size
    rw [Fintype.sum_empty] at he
    exact T.positive.ne he
  let U (i : R.I) := (R.member i).phi Y v
  have hu (i : R.I) : (C.val v).products.unitary (parameterCode (U i)) :=
    (R.member i).unitary C (mw _ (R.valid i)).1 v
  obtain ⟨A,hA,hS,hG⟩ := (C.val v).only_factor R.D (fun i ↦ (R.member i).positive) U
    (fun i ↦ (R.member i).semisimple Y v) hu
  have h (i : R.I) : linkedSpaces (v:=v) (onFin (smoothModels Y) (U i)) ((R.member i).V v) := by
    letI : Nonempty (Ix.{u} (R.rank i)) := ⟨⟨⟨0,(R.member i).positive⟩⟩⟩
    exact inverse_at_forward Y.correspondence (Y.inductionFromParameters actualInduction)
      _ ((R.member i).simple v) _ ((R.member i).label Y v)
  have hc := has_only_label R.D ht hA (T.simple v) hS
    (move_tensor R.D U _ _ h (R.induced v))
  rw [T.code Y v,hc]
  exact hG

theorem appears (ht : respectsIsomorphisms Y.correspondence)
    (mw : residual Y C.val μ) (v : Place K) :
    (R.partition hl hG hd).appears Y C.val v (parameterCode (T.phi Y v)) := by
  change 0 < (C.val v).products.G.coefficient ((T.profile Y).label v)
    (∏ i, (C.val v).products.G.simple (((R.member i).profile Y).label v))
  rw [R.local_class ht mw,(C.val v).products.G.coefficient_simple _
    ((T.profile Y).valid v),if_pos rfl]
  exact zero_lt_one

end TransferTuple

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferTuple.local_class
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.TransferTuple.appears

end


-- JrAutoStrongChange
section


/-! # Strong definite transfer from a single actual discrete induction -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual

/-- Strong base change of an irreducible finite part of a definite
automorphic representation. All statements refer to a single global
induction and its irreducible tensor constituent. -/
def guerberoff (P : RationalChart Q) (μ : DiscreteSpectrum.{u})
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) : Prop :=
  ∀ (W : FiniteVector Q) (a : Emb K → Fin n → ℤ), (∀ s, Antitone (a s)) →
    automorphic P W a → ∃ (T : TensorClass K' n) (_ : TransferTuple μ T),
      archType T (extendWeight K' a) ∧
      (∀ (v : Place K) (hs : Completions.SplitAt J v),
        linkedSpaces (v:=selectedPrime J v) (T.V (selectedPrime J v)) (sourceAt E hs (W.parts v))) ∧
      ∀ (y : Place K') (hs : ¬ Completions.SplitAt J (Reduction.below K y)),
        let v := Reduction.below K y
        HasFixed ((W.parts v).r.comp (Q.B.K v).subtype) →
        TransferSatake.baseChange Ξ v hs (W.parts v) y (T.V y)

variable {μ : DiscreteSpectrum.{u}} {R : Rings Y}

theorem guerberoff.forward (B : BorelWeil) (hn : 0 < n)
    (hl : degreeOneLaw Y.correspondence) (hG : GelfandKazhdan.{u})
    (hd : DualLaw Y.correspondence) (ht : respectsIsomorphisms Y.correspondence)
    (mw : residual Y R.val μ) (h : guerberoff P μ Ξ E) :
    Length.forward P Y R.val (occupied Y μ K') Ξ E := by
  intro W hw
  obtain ⟨T,F,ha,hs,hi⟩ := h W W.labels (fun s ↦ W.dominant (selected K' s))
    (from_classical B hn hw)
  rw [extend_eq W hw.1] at ha
  refine ⟨F.partition hl hG hd,F.weights hl hG hd ha,?_,?_⟩
  · intro v hv
    let y := selectedPrime J v
    refine ⟨T.V y,T.simple y,hs v hv,?_⟩
    rw [← T.code Y y]
    exact F.appears hl hG hd ht mw y
  intro y hy _ hf
  exact ⟨T.phi Y y,(hi y hy hf).read Y (T.simple y) (T.label Y y) (T.semisimple Y y),
    F.appears hl hG hd ht mw y⟩

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.guerberoff.forward

end


-- JrAutoGlobal
section


/-! # Finite length and definite transfer on actual local representations -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
open Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open SignedSatake.Reflection

def definiteAt (P : RationalChart Q) (Y : CuspidalData.{u}) (μ : DiscreteSpectrum.{u})
    (E : Arithmetic.{u})
    (M₀ : ∀ v : Place K, ¬ Completions.SplitAt J v → Hyperbolic.Model (Q.B.K v) (n / 2)) : Prop :=
  let M : WittModels Q := ⟨M₀,fun v hv ↦ (M₀ v hv).decompositions⟩
  let Ξ := M.elementary.haar.count.original
  guerberoff P μ Ξ E ∧ shotton P Y Ξ E

/-- The external representation-theoretic inputs stated on smooth
components of actual normalized inductions. The Borel--Weil law is
only for one algebraic group at a time. -/
def DefiniteTransfer (Y : CuspidalData.{u}) {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  Schur.BorelWeil ∧ ∃ (C : Rings Y) (μ : DiscreteSpectrum.{u}), residual Y C.val μ ∧
    ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
      (J : FieldView K K') (f : Eligible J),
      letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
      ∀ n : ℕ, ∀ hn : 0 < n,
        letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
        ∀ b : Nonempty (Definite.Setup J), definiteAt
          (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y μ E (Definite.standard_model B (Definite.plain b.some.real) b.some.valid n)

theorem DefiniteTransfer.transfer {B : Definite.BorelTheorem E} (G : DefiniteTransfer Y B)
    (hF : restrictionLaw Y.correspondence)
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (hD : LocalLanglands.SmoothDual.DualLaw Y.correspondence)
    (E₀ : ArtinInputs.{u}) (ht : respectsIsomorphisms Y.correspondence)
    (hχ : LocalCharacter.Compatible Y.correspondence) : Transfer Y B := by
  obtain ⟨bw,C,μ,mw,h⟩ := G
  have hl : degreeOneLaw Y.correspondence := (Length.localClassification (Y:=Y) C.val hF hG hD E₀ ht hχ).1
  refine ⟨C.val,occupied Y μ,mw.mw,?_⟩
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  obtain ⟨hs,ht'⟩ := h J f n hn b
  exact ⟨guerberoff.forward bw hn hl hG hD ht mw hs,shotton.descent bw hn ht'⟩

theorem DefiniteTransfer.speh {E₁ : Arithmetic.{u}}
    (G : DefiniteTransfer Y (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₁)))
    (hF : restrictionLaw Y.correspondence)
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (hD : LocalLanglands.SmoothDual.DualLaw Y.correspondence)
    (E₀ : ArtinInputs.{u}) (ht : respectsIsomorphisms Y.correspondence)
    (hχ : LocalCharacter.Compatible Y.correspondence)
    {A : CuspidalModel.Family Y.factors} (m : HeckeIndependence A) :
    SpehTransfer E₁ Y A :=
  (G.transfer hF hG hD E₀ ht hχ).speh hF hG hD E₀ ht hχ m

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.DefiniteTransfer.transfer
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.DefiniteTransfer.speh

end


-- JrAutoRates
section


/-! # Smooth normalized quotients and the sign in the decreasing Speh string -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

/-- An irreducible quotient of the upper standard induction in the
given order. The integral coordinate records the power of the square
root of the residue cardinality, hence the exponent has opposite sign. -/
def actualQuotient {m : ℕ} (d : Ix.{u} m → ℕ) (D : Blocks (Ix.{u} n) (blockAt d))
    (s : Ix.{u} m → ℤ) (V : ∀ i, LocalSpace (panel v) (Ix.{u} (d i)))
    (W : LocalSpace (panel v) (Ix.{u} n)) : Prop :=
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  ∃ q : smoothVectors (LocalSpace.induced D s V) →ₗ[ULift.{u} ℂ] W.space,
    Function.Surjective q ∧ ∀ g x,
      q (Jacquet.Parabolic.translate (LocalSpace.induced D s V) g x) = W.r g (q x)

def descendingRate (m : ℕ) (i : Ix.{u} m) : ℤ := (2 * i.down.val : ℤ) + 1 - m

theorem half_rate (m : ℕ) (i : Ix.{u} m) :
    -(descendingRate m i : ℝ) / 2 = ((m : ℝ) - 1) / 2 - (i.down.val : ℝ) := by
  unfold descendingRate
  push_cast
  ring

theorem rates_ordered (m : ℕ) : StrictAnti (fun i : Ix.{u} m ↦ -(descendingRate m i : ℝ) / 2) := by
  intro i j h
  simp only [half_rate]
  have he : (i.down.val : ℝ) < j.down.val := by
    exact_mod_cast (show i.down.val < j.down.val from h)
  linarith

theorem rates_det (m : ℕ) (i : Ix.{u} m) (v : Place K) (g : (panel v).Fˣ) :
    (halfPower v (descendingRate m i) g).val.down =
      ((sqrtNorm v ^ (panelVal v).order g) ^ descendingRate m i).val := by
  change (sqrtNorm v ^ (descendingRate m i * (panelVal v).order g)).val = _
  rw [mul_comm,_root_.zpow_mul]

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.rates_ordered
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.rates_det

end


-- JrAutoSmoothCode
section


/-! # Forward labels of actual smooth modules and determinant twists -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

open Parameter.LocalClass

abbrev smoothCode (Y : CuspidalData.{u}) [Nonempty (Ix.{u} n)]
    (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple) : IrrepLabel v :=
  parameterCode ((Y.correspondence.atPlace v).param V h)

theorem code_rank {m : ℕ} (he : n = m) {D : Parameter (reference v) n}
    {P : Parameter (reference v) m} (h : P.label = cardChange he D.label) :
    parameterCode P = parameterCode D := by
  subst m
  exact code_of_label h

theorem normal_fin {D : Parameter (reference v) n} (hd : D.FrobeniusSemisimple) :
    normal (finLabel D) := by
  suffices ∀ m : ℕ, ∀ he : n = m, normal (cardChange he D.label) from this _ _
  rintro _ rfl
  exact ⟨D,rfl,hd⟩

variable [Nonempty (Ix.{u} n)]

theorem onFin_simple (Y : CuspidalData.{u}) (D : Parameter (reference v) n) :
    (onFin (smoothModels Y) D).simple :=
  (smoothModels Y).simple _ _

theorem onFin_code (Y : CuspidalData.{u}) {D : Parameter (reference v) n}
    (hd : D.FrobeniusSemisimple) :
    smoothCode Y (onFin (smoothModels Y) D) (onFin_simple Y D) = parameterCode D := by
  let C := Y.correspondence.atPlace v
  let R := Y.symbols.family.weilSystem
  let q := Parameter.LocalClass.normalized R (finLabel D)
  obtain ⟨h,hq⟩ := C.rep_spec (ι:=Ix.{u} n) q
  apply code_rank (D:=D) (by simp)
  exact hq.trans (remains R _ (normal_fin hd))

omit [Nonempty (Ix.{u} n)] in
theorem twist_link {V W : LocalSpace (panel v) (Ix.{u} n)} {k : ℤ}
    (h : detTwist (b:=v) V W (halfPower v k)) :
    linkedSpaces (v:=v) W (V.shifted k) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he⟩

theorem twist_code {V W : LocalSpace (panel v) (Ix.{u} n)} {k : ℤ}
    (ht : respectsIsomorphisms Y.correspondence) (hv : V.simple) (hw : W.simple)
    (h : detTwist (b:=v) V W (halfPower v k)) :
    smoothCode Y W hw = smoothCode Y (V.shifted k) (shift_simple hv k) :=
  code_of_label (ht hw (shift_simple hv k) (twist_link h))

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.onFin_code
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.twist_code

end


-- JrAutoClasses
section


/-! # The normalized representation monoid and finite length -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

/-- Grothendieck classes and isomorphism classes under normalized
induction. We need only the submonoid of nonzero modules generated
by products of irreducibles, with the degree-zero unit. -/
structure ClassesAt (Y : CuspidalData.{u}) (v : Place K) where
  G : Grothendieck (genuine v)
  degreeZero : G.coordinates 1 = Finsupp.single none 1
  Rep : Type u
  [monoid : Monoid Rep]
  atom : IrrepLabel v → Rep
  symbol : Rep →* G.R
  atom_symbol : ∀ x, genuine v x → symbol (atom x) = G.simple x
  series : ∀ p, p ≠ 1 → ∃ s : Multiset (IrrepLabel v),
    s ≠ 0 ∧ Grothendieck.positive (genuine v) s ∧ symbol p = G.total s ∧
      ∀ x, s = {x} → p = atom x
  scale : Multiplicative ℝ →* MulAut Rep
  shift : ∀ {r : ℕ} [Nonempty (Ix.{u} r)] (V : LocalSpace (panel v) (Ix.{u} r))
    (hV : V.simple) (k : ℤ), scale (Multiplicative.ofAdd ((k : ℝ) / 2))
      (atom (smoothCode Y V hV)) = atom (smoothCode Y (V.shifted (-k)) (shift_simple hV (-k)))

attribute [instance] ClassesAt.monoid

namespace ClassesAt
variable (R : ClassesAt Y v)

theorem unit (x : IrrepLabel v) : R.G.coefficient x 1 = 0 := by
  simp [Grothendieck.coefficient,R.degreeZero]

theorem finite (p : R.Rep) :
    p = 1 ∨ (∃ x, genuine v x ∧ p = R.atom x) ∨
    ∃ s : Multiset (IrrepLabel v),
      Grothendieck.positive (genuine v) s ∧ 2 ≤ s.card ∧ R.symbol p = R.G.total s := by
  by_cases hp : p = 1
  · exact Or.inl hp
  obtain ⟨s,hs,hu,he,h⟩ := R.series p hp
  have hpos := Multiset.card_pos.mpr hs
  by_cases h₁ : s.card = 1
  · obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp h₁
    have hm : x ∈ s := hx.symm ▸ Multiset.mem_singleton_self x
    exact Or.inr (Or.inl ⟨x,hu _ hm,h _ hx⟩)
  exact Or.inr (Or.inr ⟨s,hu,by omega,he⟩)

def atPower (t : ℝ) := R.scale (Multiplicative.ofAdd t)

theorem at_zero (p : R.Rep) : R.atPower 0 p = p := by
  change R.scale 1 p = p
  rw [map_one]
  rfl

theorem at_add (t u : ℝ) (p : R.Rep) : R.atPower (t+u) p = R.atPower t (R.atPower u p) := by
  change R.scale (Multiplicative.ofAdd t * Multiplicative.ofAdd u) p = _
  rw [map_mul]
  rfl

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.finite
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.at_add

end
