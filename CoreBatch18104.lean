import CoreBatch16175
import CartanPowers


-- JrLLCCartan
section



/-! # Truncated double-coset coordinates under an isomorphism of fields -/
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

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest

open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
open BUFM.Control.Adeles.SphericalHecke
open LocalLanglands.Journal


namespace Truncated
open BUFM.Jacquet.Factors

abbrev lift (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    GL ι (O b) →* GL ι (panel b).F :=
  GeneralLinearGroup.map (n:=ι) (into (O b))

def representative (b : Place N) (p : (panel b).Fˣ) (k l : GL ι (O b))
    (c : ι → ℤ) : GL ι (panel b).F :=
  lift b ι k * (panel b).fullTorus ι (fun i ↦ p ^ c i) * lift b ι l

theorem compact_lift (b : Place N) (k : (panel b).hyp ι) :
    ∃ u : GL ι (O b), lift b ι u = k.val := by
  obtain ⟨z,hz⟩ := k.prop
  refine ⟨GeneralLinearGroup.map (panelCopy b).symm.toRingHom z,?_⟩
  rw [← hz]
  exact Units.ext (Matrix.ext (fun i j ↦ congrArg Subtype.val
    ((panelCopy b).apply_symm_apply (z.val i j))))

theorem covers (b : Place N) (g : GL ι (panel b).F) :
    ∃ k l : GL ι (O b), ∃ c : ι → ℤ, g = representative b (panel b).uniformizer k l c := by
  obtain ⟨k,l,c,h⟩ := cartan (panelVal b) g
  obtain ⟨u,hu⟩ := compact_lift b k
  obtain ⟨v,hv⟩ := compact_lift b l
  rw [← hu,← hv] at h
  exact ⟨u,v,c,h⟩

variable {a : O y ≃+* O x}

theorem over_power (hd : Lifts d a) {p : (panel x).Fˣ}
    (hp : p.val = into (O x) (a (PlaceRing.π y))) (c : ι → ℤ) :
    matrixIso d ι (diagPower (panel y) c) =
      (panel x).fullTorus ι (fun i ↦ p ^ c i) := by
  have h : Units.map d.toMonoidHom (panel y).uniformizer = p :=
    Units.ext ((hd (PlaceRing.π y)).trans hp.symm)
  apply Units.ext
  apply Matrix.ext
  intro i j
  change d (diagonal (fun k ↦ ((panel y).uniformizer ^ c k).val) i j) =
    diagonal (fun k ↦ (p ^ c k).val) i j
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq,diagonal_apply_eq]
    exact congrArg Units.val ((map_zpow (Units.map d.toMonoidHom)
      (panel y).uniformizer (c i)).trans (congrArg (fun u ↦ u ^ c i) h))
  · rw [diagonal_apply_ne _ hij,diagonal_apply_ne _ hij,map_zero]

theorem base_change (hd : Lifts d a) {p : (panel x).Fˣ}
    (hp : p.val = into (O x) (a (PlaceRing.π y))) (k l : GL ι (O y)) (c : ι → ℤ) :
    matrixIso d ι (representative y (panel y).uniformizer k l c) =
      representative x p (GeneralLinearGroup.map a.toRingHom k)
        (GeneralLinearGroup.map a.toRingHom l) c := by
  change matrixIso d ι (lift y ι k * diagPower (panel y) c * lift y ι l) = _
  rw [map_mul,map_mul]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (matrix_lift hd k) (over_power hd hp c))
    (matrix_lift hd l)

/-- Agreement of tests on the pairs of double cosets in (50)–(51).
It suffices to use the same integral exponent vector and the images of
both compact factors modulo the r-th power of the maximal ideal. -/
def atCosets (a : O y ≃+* O x) (p : (panel x).Fˣ) (r : ℕ)
    (T : GL ι (panel y).F → ℂ) (S : GL ι (panel x).F → ℂ) : Prop :=
  ∀ (k l : GL ι (O y)) (u v : GL ι (O x)) (c : ι → ℤ),
    GeneralLinearGroup.map (truncation a r).toRingHom (GeneralLinearGroup.map (reduceAt y r) k)
      = GeneralLinearGroup.map (reduceAt x r) u →
    GeneralLinearGroup.map (truncation a r).toRingHom (GeneralLinearGroup.map (reduceAt y r) l)
      = GeneralLinearGroup.map (reduceAt x r) v →
      S (representative x p u v c) = T (representative y (panel y).uniformizer k l c)

theorem atCosets.pullback (hd : Lifts d a) {p : (panel x).Fˣ}
    (hp : p.val = into (O x) (a (PlaceRing.π y))) {r : ℕ}
    {T : GL ι (panel y).F → ℂ} {S : GL ι (panel x).F → ℂ} (h : atCosets a p r T S) :
    ∀ g, S (matrixIso d ι g) = T g := by
  intro g
  obtain ⟨k,l,c,rfl⟩ := covers y g
  rw [base_change hd hp]
  exact h _ _ _ _ c (reduce_matrix a r k) (reduce_matrix a r l)

end Truncated

end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- JrLLCQuotient
section


/-! # Comparing the two arrows in the close-fields diagram -/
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

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest

open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
open BUFM.Control.Adeles.SphericalHecke
open LocalLanglands.Journal


namespace Truncated

/-- The compact factors of a bi-invariant test only matter modulo
the r-th power of the maximal ideal. -/
theorem change_factors (b : Place N) (r : ℕ) (p : (panel b).Fˣ)
    (T : GL ι (panel b).F → ℂ)
    (left : ∀ g, ∀ t : principal b ι r, T (t.val * g) = T g)
    (right : ∀ g, ∀ t : principal b ι r, T (g * t.val) = T g)
    (k l u v : GL ι (O b)) (c : ι → ℤ)
    (hk : GeneralLinearGroup.map (reduceAt b r) k = GeneralLinearGroup.map (reduceAt b r) u)
    (hl : GeneralLinearGroup.map (reduceAt b r) l = GeneralLinearGroup.map (reduceAt b r) v) :
    T (representative b p u v c) = T (representative b p k l c) := by
  have hm : lift b ι (u*k⁻¹) ∈ principal b ι r := by
    refine ⟨u*k⁻¹,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_mul,map_inv,hk,mul_inv_cancel]
  have hn : lift b ι (l⁻¹*v) ∈ principal b ι r := by
    refine ⟨l⁻¹*v,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_mul,map_inv,hl,inv_mul_cancel]
  let m : principal b ι r := ⟨_,hm⟩
  let n : principal b ι r := ⟨_,hn⟩
  have he : representative b p u v c =
      m.val * representative b p k l c * n.val := by
    change _ = lift b ι (u*k⁻¹) * representative b p k l c * lift b ι (l⁻¹*v)
    simp only [representative,map_mul,map_inv]
    group
  rw [he,right,left]

def sameHecke (a : O y ≃+* O x) (p : (panel x).Fˣ) (r : ℕ)
    (U : LocalSpace (panel y) ι) (V : LocalSpace (panel x) ι) : Prop :=
  letI := (placeTopology y).top
  letI := (placeTopology y).ring
  letI := (placeTopology x).top
  letI := (placeTopology x).ring
  ∃ E : CongruenceTest.fixed (principal y ι r) U.r ≃ₗ[ULift.{u} ℂ]
      CongruenceTest.fixed (principal x ι r) V.r,
    ∀ (T : Test (principal y ι r)) (S : Test (principal x ι r)),
      atCosets a p r T.value S.value →
      ∀ v, E (CongruenceTest.Journal.integrate U.r T v) =
        CongruenceTest.Journal.integrate V.r S (E v)

theorem sameHecke_iff {a : O y ≃+* O x} (hd : Lifts d a) {p : (panel x).Fˣ}
    (hp : p.val = into (O x) (a (PlaceRing.π y))) {r : ℕ}
    {U : LocalSpace (panel y) ι} {V : LocalSpace (panel x) ι} :
    sameHecke a p r U V ↔ congruent d r U V := by
  letI := (placeTopology y).top
  letI := (placeTopology y).ring
  letI := (placeTopology x).top
  letI := (placeTopology x).ring
  constructor
  · rintro ⟨E,hE⟩
    refine ⟨E,fun T S hTS ↦ hE T S ?_⟩
    intro k l u v c hk hl
    rw [reduce_matrix] at hk hl
    rw [change_factors x r p S.value S.left S.right _ _ _ _ c hk hl,
      ← base_change hd hp,hTS]
  · rintro ⟨E,hE⟩
    exact ⟨E,fun T S hTS ↦ hE T S (hTS.pullback hd hp)⟩

/-- Equivalence of the two parameter classes after passage to an absolute
Galois quotient, (63)–(66). Only existence of a quotient is needed. -/
def sameClass (d : FractionRing (O y) ≃+* FractionRing (O x))
    (φ : Phi y n) (ψ : Phi x n) : Prop :=
  ∃ (q : Ω y ≃+* Ω x) (hq : aboveMap d q) (N : Subgroup (AlgebraicUnits.Chart.Loc x))
    (_ : N.Normal) (H : (readAt hq N).range = (atQuotient N).range)
    (θ : (atQuotient N).range × Two →* GL (Fin n) ℂ) (S : GL (Fin n) ℂ),
    (∀ g t, φ (g,t) * S = S * θ (pulls (N:=N) hq H.le g,t)) ∧
    ∀ k t, ψ (k,t) = θ ((atQuotient N).rangeRestrict k,t)

theorem sameClass.pullback {φ : Phi y n} {ψ : Phi x n} (h : sameClass d φ ψ) :
    ∃ q : Ω y ≃+* Ω x, aboveMap d q ∧ conjugateAcross q φ ψ := by
  obtain ⟨q,hq,N,hN,H,θ,S,hφ,hψ⟩ := h
  refine ⟨q,hq,S,?_⟩
  intro g k hc t
  rw [hφ,hψ,pulls_eq (N:=N) hq H.le hc]

/-- Aubert–Baum–Plymen–Solleveld, Theorem 6.1, specialized to the
truncations induced by a field isomorphism and its integral restriction. -/
def theorem61 (C : LocalLanglands.Journal.Table.{u}) (R : LocalWeil.Reciprocity R₁) : Prop :=
  ∀ {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L}
    (d : FractionRing (O y) ≃+* FractionRing (O x)) (a : O y ≃+* O x), Lifts d a →
    _root_.Irreducible (PlaceRing.π y) → _root_.Irreducible (a (PlaceRing.π y)) →
    ∀ p : (panel x).Fˣ, p.val = into (O x) (a (PlaceRing.π y)) →
    ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
      {U : LocalSpace (panel y) ι} {V : LocalSpace (panel x) ι}
      (hU : U.simple) (hV : V.simple) (r l : ℕ), 0 < r → 2 ^ (Fintype.card ι - 1) * r < l →
    ∀ t : O y ⧸ maximalIdeal (O y) ^ l ≃+* O x ⧸ maximalIdeal (O x) ^ l,
      (∀ z, t (reduceAt y l z) = reduceAt x l (a z)) →
      HasVector U r → HasVector V r → sameHecke a p r U V →
    ∀ (D : Parameter (reference y) (Fintype.card ι))
      (P : Parameter (reference x) (Fintype.card ι)),
      LocalLanglands.Journal.Matches (C.recAt y) U hU D → LocalLanglands.Journal.Matches (C.recAt x) V hV P →
    ∀ (φ : Phi y (Fintype.card ι)) (ψ : Phi x (Fintype.card ι)),
      JM R φ D → JM R ψ P → sameClass d φ ψ


theorem theorem61.diagram {C : LocalLanglands.Journal.Table.{u}}
    {R : LocalWeil.Reciprocity R₁} (h : theorem61 C R) : diagram C R := by
  intro F L _ _ _ _ x y d a ha _ _ _ ι _ _ _ U V hU hV r l hr hl t ht u v c D P hd hp φ ψ hφ hψ
  have h1 := π_irreducible y
  have h2 := (MulEquiv.irreducible_iff a.toMulEquiv).mpr h1
  let p : (panel x).Fˣ := Units.mk0 (into (O x) (a (PlaceRing.π y)))
    ((map_ne_zero_iff _ into_inj).mpr h2.ne_zero)
  have eq : p.val = into (O x) (a (PlaceRing.π y)) := rfl
  exact (h d a ha h1 h2 p eq hU hV r l hr hl t ht u v
    ((sameHecke_iff ha eq).mpr c) D P hd hp φ ψ hφ hψ).pullback

end Truncated
end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end
