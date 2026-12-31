import CoreBatch10894
import UnramifiedImage
import CoreBatch10895
import CoreBatch00635
import CoreBatch10750
import CoreBatch10838
import CoreBatch10465
import CoreBatch10177


-- ConductorProof
section



/-! # The unit criterion from single finite local symbols -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent


namespace Conductor

variable {A B : Layer (FractionRing R)}

omit [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem killing_field (A : Layer (FractionRing R)) {α : LocalGroup R}
    (hα : ResiduePower R α (Nat.card (ResidueField R))) :
    ∃ E : IntermediateField (FractionRing R) (Coefficient.Closure R),
      FiniteDimensional (FractionRing R) E ∧ α ∈ E.fixingSubgroup ∧
      ∀ β ∈ E.fixingSubgroup, ResiduePower R β 1 → A.res β = 1 := by
  letI : CommGroup A.Automorphism :=
    { (inferInstance : Group A.Automorphism) with mul_comm := A.ab }
  obtain ⟨f,hf,ha,hI⟩ := prescribe hα (A.res α)
  let χ : LocalGroup R →* A.Automorphism := A.res
  let ρ : LocalGroup R →* A.Automorphism := χ / f
  have hρ : IsLocallyConstant ρ := (show IsLocallyConstant χ from A.locally).div hf
  have ho : IsOpen (ρ.ker : Set (LocalGroup R)) := hρ.isOpen_fiber 1
  let E := fixedField ρ.ker
  have hk : E.fixingSubgroup = ρ.ker :=
    fixingSubgroup_fixedField ⟨ρ.ker,ρ.ker.isClosed_of_isOpen ho⟩
  have hm := (isOpen_and_normal_iff_finite_and_isGalois E).mp
    (by rw [hk]; exact ⟨ho,inferInstance⟩)
  refine ⟨E,hm.1,?_,?_⟩
  · rw [hk]
    change χ α / f α = 1
    exact div_eq_one.mpr ha.symm
  · intro β hb hβ
    rw [hk] at hb
    change A.res β / f β = 1 at hb
    exact (div_eq_one.mp hb).trans (hI _ hβ)

omit [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem common_norm {e : Iso A} {f : Iso B} (he : normalized e) (hf : normalized f)
    (h : ∀ γ : LocalGroup R, ResiduePower R γ 1 → B.res γ = 1) {α : LocalGroup R}
    (hα : ResiduePower R α (Nat.card (ResidueField R))) :
    ∃ x, art e x = (A.res α)⁻¹ ∧ art f x = (B.res α)⁻¹ := by
  obtain ⟨E,hE,ha,hi⟩ := killing_field A hα
  obtain ⟨d,hd⟩ := integer_model E
  rw [← hd] at ha hi
  obtain ⟨β,hβ⟩ := ha
  obtain ⟨y,hy⟩ := IsDiscreteValuationRing.exists_irreducible d.S
  have hb : ResiduePower R (d.resHom β) (Nat.card (ResidueField R)) := by rw [hβ]; exact hα
  have hb' : ResiduePower d.S β (Nat.card (ResidueField d.S)) := by
    rw [d.same_card β hb]
    exact (d.power_iff β _).mp hb
  have hu (γ : LocalGroup d.S) (hg : ResiduePower d.S γ 1) :=
    hi (d.resHom γ) ⟨γ,rfl⟩ ((d.power_iff γ 1).mpr hg)
  haveI := FiniteDVR.is_local d.finite.to_isIntegral
  rw [← hβ]
  exact ⟨d.norm (parameterUnit y hy),
    he d.j d.f d.relative d.over d.J hu β hb' y hy,
    hf d.j d.f d.relative d.over d.J (fun γ hg ↦ h _ ((d.power_iff γ 1).mpr hg)) β hb' y hy⟩

variable {H : Type u} [Group H] {p : (FractionRing R)ˣ →* H}

omit [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem on_units :
    (∀ u, p (unitsInto R u) = 1) ↔
    ∀ a b : R, ∀ ha : Irreducible a, ∀ hb : Irreducible b,
      p (parameterUnit a ha) = p (parameterUnit b hb) := by
  constructor
  · intro h a b ha hb
    obtain ⟨u,hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R ha hb
    have he : parameterUnit b hb = parameterUnit a ha * unitsInto R u := by
      apply Units.ext
      change into R b = into R a * into R u.val
      rw [← map_mul,hu]
    rw [he,map_mul,h,mul_one]
  intro h u
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hb := (irreducible_mul_units u).mpr ha
  have he : parameterUnit (a*u.val) hb = parameterUnit a ha * unitsInto R u :=
    Units.ext (map_mul (into R) a u.val)
  have he' := h a _ ha hb
  rw [he,map_mul] at he'
  exact mul_left_cancel ((he'.symm).trans (mul_one _).symm)

variable (symbols : ∀ B : Layer (FractionRing R), ∃ e : Iso B, normalized e)

include symbols in
theorem unit_frobenius {e : Iso A} (he : normalized e)
    (hu : ∀ u, art e (unitsInto R u) = 1) (a : R) (ha : Irreducible a)
    (α : LocalGroup R) (hα : ResiduePower R α (Nat.card (ResidueField R))) :
    art e (parameterUnit a ha) = (A.res α)⁻¹ := by
  letI : CommGroup A.Automorphism :=
    { (inferInstance : Group A.Automorphism) with mul_comm := A.ab }
  obtain ⟨f,hf,hα',hI⟩ := prescribe hα (art e (parameterUnit a ha))⁻¹
  obtain ⟨χ,hχ,hχ'⟩ := Global.abelian (χ:=f) hf
  let t : Test (Target R) := { H:=A.Automorphism, χ:=χ, locally:=hχ }
  let D := cut t
  have hev (x : LocalGroup R) : D.i (D.layer.res x) = f x := (D.eval x).trans (hχ' x)
  have hr : ∀ g : LocalGroup R, ResiduePower R g 1 → D.layer.res g = 1 := by
    intro g hg
    exact D.inj ((hev g).trans ((hI g hg).trans (map_one _).symm))
  obtain ⟨j,hj⟩ := symbols D.layer
  have heq : art e = D.i.comp (art j) := by
    apply ext_on_prime_elements
    intro b hb
    change art e (parameterUnit b hb) = D.i (art j (parameterUnit b hb))
    rw [base_frobenius hj hr b hb α hα,map_inv,hev,hα',inv_inv]
    exact on_units.mp hu b a hb ha
  obtain ⟨x,hx,hy⟩ := common_norm he hj hr hα
  rw [← hx,heq]
  exact congrArg D.i ((base_frobenius hj hr a ha α hα).trans hy.symm)

include symbols in
theorem unit_criterion (B : Layer (FractionRing R)) :
    (∀ x : Rˣ, unitsInto R x ∈ B.normGroup) ↔
      ∀ a : LocalGroup R, ResiduePower R a 1 → B.res a = 1 := by
  obtain ⟨ℓ,hℓ⟩ := CharP.exists (ResidueField R)
  haveI : Fact ℓ.Prime := ⟨CharP.char_is_prime (ResidueField R) ℓ⟩
  obtain ⟨β,hβ⟩ := TameGeometry.MatrixTheorem.arithmetic_lift (A:=R) ℓ
  obtain ⟨e,he⟩ := symbols B
  rw [← kernel e]
  change (∀ x : Rˣ, art e (unitsInto R x) = 1) ↔ _
  constructor
  · intro hu γ hγ
    obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible R
    have h : ResiduePower R (γ * β) (Nat.card (ResidueField R)) := by
      rw [TameTower.residue_test,map_mul,(TameTower.inertial _).mp hγ,one_mul]
      exact (TameTower.residue_test _ _).mp hβ
    have hv := (unit_frobenius symbols he hu a ha β hβ).symm.trans
      (unit_frobenius symbols he hu a ha (γ*β) h)
    rw [map_mul,inv_inj] at hv
    exact mul_right_cancel (hv.symm.trans (one_mul _).symm)
  intro h
  apply on_units.mpr
  intro a b ha hb
  exact (base_frobenius he h _ ha β hβ).trans (base_frobenius he h _ hb β hβ).symm

end Conductor
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- FiniteReciprocity
section


/-! # Two finite local reciprocity statements for each field -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent



structure BareSymbols : Prop where
  existence : ∀ D : Subgroup (FractionRing R)ˣ, D.FiniteIndex →
    IsOpen ((unitsInto R) ⁻¹' (D : Set (FractionRing R)ˣ)) →
    ∃ B : Layer (FractionRing R), B.normGroup = D
  single : ∀ B : Layer (FractionRing R), ∃ e : Iso B, normalized e


theorem BareSymbols.finiteLaws (F : BareSymbols (R:=R)) : FiniteLaws (R:=R) :=
  { F with conductor := Conductor.unit_criterion F.single }

def FiniteReciprocity.{a} : Prop :=
  ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R],
    BareSymbols (R:=R)


theorem FiniteReciprocity.every (F : FiniteReciprocity.{u}) : EveryField.{u} :=
  fun R _ _ _ _ _ _ _ _ _ _ ↦ (F R).finiteLaws

end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- FiniteSymbolAction
section



/-! # Comparing the arithmetic symbol over a finite extension with the complete geometric symbol -/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison

namespace Independent

/-- Any normalized finite-level comparison gives the restriction of
the complete symbol. No choice of a compatible tower of isomorphisms
at the finite levels is required. -/
theorem FiniteLaws.at_layer (F : FiniteLaws (R:=R))
    (A : Layer (FractionRing R)) {e : Iso A} (he : normalized e)
    (x : (FractionRing R)ˣ) (g : LocalGroup R)
    (hg : projection _ g = F.symbol.art x) : A.res g = art e x := by
  have h : art e = F.localData.symbol A :=
    congrArg art (Independent.unique F he (F.single A).choose_spec)
  rw [h]
  obtain ⟨q,rfl⟩ := realizes A
  apply (cut q).inj
  refine ((cut q).eval g).trans ?_
  exact (congrArg q.χ hg).trans (DFunLike.congr_fun (F.evaluations q) x)

/-- The arithmetic source convention sends a uniformizer to arithmetic 
Frobenius in the unramified quotient. -/
theorem FiniteLaws.arithmetic (F : FiniteLaws (R:=R))
    (A : Layer (FractionRing R)) {e : Iso A} (he : normalized e)
    (x : (FractionRing R)ˣ) :
    ∃ g : LocalGroup R, projection _ g = F.symbol.art x ∧ A.res g⁻¹ = (art e x)⁻¹ := by
  obtain ⟨g,hg⟩ := Global.projection_onto (FractionRing R) (F.symbol.art x)
  refine ⟨g,hg,?_⟩
  rw [map_inv,F.at_layer A he x g hg]

/-- The converse for any continuous map to a discrete finite abelian group.
The field of the finite test may depend on the map. -/
theorem FiniteLaws.finite_action (F : FiniteLaws (R:=R))
    {H : Type u} [CommGroup H] [Finite H]
    (χ : LocalGroup R →* H) (hχ : IsLocallyConstant χ) :
    ∃ A : Layer (FractionRing R), ∃ e : Iso A, normalized e ∧
      ∀ (x : (FractionRing R)ˣ) (g : LocalGroup R), A.res g = (art e x)⁻¹ →
        ∀ b : LocalGroup R, projection _ b = F.symbol.art x → χ g = (χ b)⁻¹ := by
  obtain ⟨t,ht,he⟩ := Global.abelian (K:=FractionRing R) (χ:=χ) hχ
  let q : Test (Target R) := { H := H, χ := t, locally := ht }
  let A := (cut q).layer
  obtain ⟨e,h⟩ := F.single A
  refine ⟨A,e,h,?_⟩
  intro x g hg b hb
  have hg' : A.res g = A.res b⁻¹ := by rw [map_inv,F.at_layer A h x b hb,hg]
  have h₀ (z : LocalGroup R) : (cut q).i (A.res z) = χ z :=
    ((cut q).eval z).trans (he z)
  exact (h₀ g).symm.trans ((congrArg (cut q).i hg').trans ((h₀ _).trans (map_inv χ _)))

end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.FiniteLaws.arithmetic
#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.FiniteLaws.finite_action


end


-- ArithmeticClasses
section


/-! # Global reciprocity using only the action at finite local layers

Both symbols in the compatibility test have the arithmetic convention.
The finite layers and the chosen isomorphisms at two distinct extensions
are independent. This formulation does not choose a map on the full
local Galois group. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}

namespace NormClasses

open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent

/-- Compatibility for a single finite abelian extension, tested on
one finite local layer at each finite place. -/
def AtFiniteLayers [IsGalois K L] (Z : FieldView K L)
    (f : classes K → (L ≃ₐ[K] L)) : Prop :=
  ∀ v : Place K, ∃ A : Layer (FractionRing (O v)), ∃ e : Iso A, normalized e ∧
    ∀ (x : (panel v).Fˣ) (g : LocalGroup (O v)), A.res g = (art e x)⁻¹ →
      f (project K (finitePart K (slot v x))) =
        Step.restriction Z ((chart v).2.ρ g)

structure ArithmeticClasses (K : Type u) [Field K] [NumberField K] : Prop where
  symbol : ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    commutative K L → ∃ Z : FieldView K L,
    InQuotient (T:=(L ≃ₐ[K] L)) (classNorm K L) (AtFiniteLayers Z)
  existence : ∀ (D : Subgroup (classes K)), D.FiniteIndex → IsClosed (D : Set (classes K)) →
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L), commutative K L ∧ D = classNorm K L


/-- Reverse the convention without changing the norm subgroup. -/
theorem InQuotient.inverse {G T : Type u} [CommGroup G] [TopologicalSpace G] [Group T]
    {D : Subgroup G} {P Q : (G → T) → Prop} (s : InQuotient D P)
    (h : ∀ f, P f → Q (fun x ↦ (f x)⁻¹)) : InQuotient D Q := by
  obtain ⟨ho,f,hf⟩ := s
  refine ⟨ho,(MulEquiv.inv (G ⧸ D)).trans f,?_⟩
  convert h _ hf using 1
  funext x
  exact map_inv f (QuotientGroup.mk' D x)

variable (F : EveryField.{u})

/-- Invert the arithmetic isomorphism on the quotient, deducing simultaneous
compatibility with the complete system used in the local arguments. -/
theorem ArithmeticClasses.geometric (h : ArithmeticClasses K) :
    ClassNormLaw F.theorems.fields.allFields K where
  symbol L _ _ _ _ hc := by
    obtain ⟨Y,hY⟩ := h.symbol L hc
    refine ⟨Y,hY.inverse ?_⟩
    intro f hf
    intro v x
    obtain ⟨A,e,he,ha⟩ := hf v
    obtain ⟨g,hg,hr⟩ := (F (O v)).arithmetic A he x
    refine ⟨(chart v).2.ρ g,?_,?_⟩
    · exact congrArg (mapAb (chart v).2.ρ (chart v).2.cont) hg
    · have h₀ := ha x g⁻¹ hr
      rw [map_inv,map_inv] at h₀
      exact (congrArg Inv.inv h₀).trans (inv_inv _)
  existence := h.existence

/-- Conversely, cut the action on the given global extension out of the
local absolute Galois group. The finite layer works for all local units and
all valuations simultaneously. -/
theorem ArithmeticClasses.of_geometric
    (h : ClassNormLaw F.theorems.fields.allFields K) : ArithmeticClasses K where
  symbol L _ _ _ _ hc := by
    obtain ⟨Y,hY⟩ := h.symbol L hc
    refine ⟨Y,hY.inverse ?_⟩
    intro f hf
    intro v
    letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
    let χ := (Step.restriction Y).comp (chart v).2.ρ
    have hl : IsLocallyConstant χ := (restrict_locally Y).comp_continuous (chart v).2.cont
    obtain ⟨A,e,he,ha⟩ := (F (O v)).finite_action χ hl
    refine ⟨A,e,he,?_⟩
    intro x g hg
    obtain ⟨b,hb,_⟩ := (F (O v)).arithmetic A he x
    obtain ⟨σ,hσ,h⟩ := hf v x
    have hb' : projection _ ((chart v).2.ρ b) =
        F.theorems.fields.allFields.contribution v x :=
      congrArg (mapAb (chart v).2.ρ (chart v).2.cont) hb
    have h' : f (project K (finitePart K (slot v x))) = χ b :=
      h.trans (unique_symbol Y Y hc (hσ.trans hb'.symm))
    exact (congrArg Inv.inv h').trans (ha x g hg b hb).symm
  existence := h.existence

theorem ArithmeticClasses.iff_geometric :
    ArithmeticClasses K ↔ ClassNormLaw F.theorems.fields.allFields K :=
  ⟨geometric F,of_geometric F⟩

def FiniteArtin.{a} : Prop := ∀ (K : Type a) [Field K] [NumberField K], ArithmeticClasses K

theorem FiniteArtin.toGlobal (h : FiniteArtin.{u}) :
    ∀ (K : Type u) [Field K] [NumberField K], ClassNormLaw F.theorems.fields.allFields K :=
  fun K _ _ ↦ ArithmeticClasses.geometric F (h K)

theorem FiniteArtin.iff_global :
    FiniteArtin.{u} ↔ ∀ (K : Type u) [Field K] [NumberField K],
      ClassNormLaw F.theorems.fields.allFields K :=
  ⟨toGlobal F, fun H K _ _ ↦ ArithmeticClasses.of_geometric F (H K)⟩

end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

#print axioms BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.FiniteArtin.toGlobal
#print axioms BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.FiniteArtin.iff_global


end


-- CyclicBrauer
section




/-! # The local Brauer invariant on a finite cyclic extension -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent



open CompactSupport CompactSupport.Segment IntegralBoundary
open Primes.Catalogue

local notation "IdK" => MonoidHom.id (GK (FractionRing R))

/-- The only test is an isomorphism of a finite cyclic Galois group
with the standard group of its order. The finite norm isomorphism
in the formula is exactly the one used to define local reciprocity. -/
structure CyclicInvariant (D : BareSymbols (R:=R)) where
  inv : NormSymbol.Invariant IdK
  inj : Function.Injective inv
  formula : ∀ (A : Layer (FractionRing R)) {n : ℕ} [NeZero n]
      (i : A.Automorphism ≃* Multiplicative (ZMod n)) (a : (FractionRing R)ˣ),
    inv (qTwo _ (cyclic IdK (scalar a) (fun g ↦ (actOn g).commutes a.val)
      (fun g ↦ (i (A.res g)).toAdd) (A.locally.comp fun x ↦ (i x).toAdd)
      (fun g h ↦ by simp only [map_mul,toAdd_mul]))) =
    fraction n (i ((art (D.single A).choose a)⁻¹)).toAdd

variable {D : BareSymbols (R:=R)}

def CyclicInvariant.pair (I : CyclicInvariant D) : ClassPair D.finiteLaws.symbol.art⁻¹ where
  inv := I.inv
  inj := I.inj
  evaluation a ψ hm hl b hb he z hz := by
    haveI : CompactSpace (TopologicalAbelianization (GK (FractionRing R))) := target_compact (R:=R)
    obtain ⟨n,hn,χ,hχ,hs,hv⟩ := IntegralBoundary.denominator ψ hm hl
    letI := hn
    let e : ULift.{u} (Multiplicative (ZMod n)) ≃* Multiplicative (ZMod n) :=
      MulEquiv.ulift
    let q : Test (Target R) := {
      H := ULift.{u} (Multiplicative (ZMod n))
      χ := e.symm.toMonoidHom.comp χ
      locally := hχ.comp e.symm }
    let C := cut q
    have onto_i : Function.Surjective C.i := by
      intro y
      obtain ⟨w,hw⟩ := hs (e y)
      obtain ⟨g,rfl⟩ := projection_onto (FractionRing R) w
      refine ⟨C.layer.res g, (C.eval g).trans ?_⟩
      exact (congrArg e.symm hw).trans (e.symm_apply_apply y)
    let i := (MulEquiv.ofBijective C.i ⟨C.inj,onto_i⟩).trans e
    let t := fun g ↦ (i (C.layer.res g)).toAdd
    have ht : IsLocallyConstant t := C.layer.locally.comp fun x ↦ (i x).toAdd
    have ht' : ∀ g h, t (g*h) = t g + t h := by
      intro g h
      simp only [t,map_mul,toAdd_mul]
    have eq (g) : i (C.layer.res g) = χ (projection _ g) := by
      exact (congrArg e (C.eval g)).trans (e.apply_symm_apply _)
    have lift (g) : (b g : CompactSupport.Circle) =
        (rationalLift t g : CompactSupport.Circle) := by
      rw [he, ← hv,← eq, fraction_apply]
      rfl
    have hr : IsLocallyConstant (rationalLift t) :=
      ht.comp fun x ↦ (x.val : ℚ) / (n:ℚ)
    rw [lift_independent a b (rationalLift t) hb hr lift z _ hz (IntegralBoundary.cup (l:=IdK) (scalar a) (fun g ↦ (actOn g).commutes a.val) ht ht')]
    refine (I.formula C.layer i a).trans ?_
    rw [← hv]
    apply congrArg (fun x : Multiplicative (ZMod n) ↦ fraction n x.toAdd)
    have hp : i (art (D.single C.layer).choose a) = χ (D.finiteLaws.symbol.art a) :=
      (congrArg e (DFunLike.congr_fun (D.finiteLaws.evaluations q) a).symm).trans
        (e.apply_symm_apply _)
    rw [map_inv,hp]
    exact (map_inv χ _).symm

end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.CyclicInvariant.pair

end


-- CyclicArithmetic
section



/-! # The invariant in degree two with the same finite norm isomorphisms -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

namespace Published
open PlaceRing.DirectArtin


open PlaceRing Primes.Catalogue Sites Completions
open FiniteComparison.FiniteExtensions.Independent

variable {K : Type u} [Field K] [NumberField K]
variable {d : FiniteReciprocity.{u}}

def traceOfCyclic {v : Place K} (I : CyclicInvariant (d (O v))) :
    PlaceTrace v where
  C := (d (O v)).finiteLaws.symbol
  test := (d (O v)).finiteLaws.prime
  pair := I.pair

structure CyclicPairings (d : FiniteReciprocity.{u}) (K : Type u) [Field K] [NumberField K] :
    Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : ∀ v : Place K, CyclicInvariant (d (O v)), RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], FinalArrow.ExactPerPlace
      (fun v ↦ traceOfCyclic (d:=d) (v:=v) (I v)) p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.FiniteRing.EachRing K p

theorem CyclicPairings.full (P : CyclicPairings d K) : PerPlacePairings K := by
  obtain ⟨I,hI⟩ := P.exactness
  exact {P with exactness :=
    ⟨(fun v ↦ traceOfCyclic (d:=d) (v:=v) (I v)),hI⟩}

structure CyclicArithmetic.{a} (D : FiniteReciprocity.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.ConjugacyDensity F
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], CyclicPairings D K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Separate.{a} p
  products : TensorCompletion.LemmaThree.{a}

theorem CyclicArithmetic.full (P : CyclicArithmetic d) : DensityArithmetic.{u} :=
  {P with dual := fun K _ _ ↦ (P.dual K).full}

end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CyclicArithmetic.full

end


-- TameComponents
section



/-! # The geometry of the local framed lift, with representability proved -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 310000
namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top
namespace UnitType

open FiniteComparison.FiniteExtensions.Independent

/-- The two statements of Thorne, Proposition 3.16, on a representing
object. The finite reciprocity input determines the Artin map. -/
def Components (d : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {A ι : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [CharP (ResidueField A) p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    [TopologicalSpace V.D] [CompactSpace V.D] [T2Space V.D] [IsTopologicalRing V.D]
    {a : A} {q : ℕ},
    PadicIntegers p A → PadicIntegers ℓ V.D → ℓ ≠ p →
    Irreducible a → IsPrimePow q → q ≡ 1 [MOD p] → Nat.card (ResidueField V.D) = q →
    ∀ (χ : ι → V.Dˣ →* Aˣ),
    (∀ i, IsLocallyConstant (χ i) ∧ (∀ u, residue A (χ i u) = 1) ∧ (Set.range (χ i)).Finite) →
    ∀ (X : Yoneda.Source A), Presented (d V.D).finiteLaws.symbol χ X →
      (((∀ i, χ i = 1) ∨ Function.Injective χ) →
        Whole X.R (X.l a) (Fintype.card ι ^ 2)) ∧
      ((∀ i, χ i = 1) → UniqueLift X.R (X.l a)) ∧
      (Function.Injective χ → IrreducibleSpectrum X.R)

theorem Components.separate {p : ℕ} [Fact p.Prime] {d : FiniteReciprocity.{u}}
    (H : Components d p) : Separate.{u} p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ ℓ _ V _ _ _ _ _ a q ha hv hne hu hq he hn χ hχ ht
  let D := (d V.D).finiteLaws
  have hp : (Nat.card (ResidueField V.D)).Coprime p := by
    rw [hn]
    exact he.gcd_eq.trans (Nat.gcd_one_left _)
  obtain ⟨X,hX⟩ := presentation (χ:=χ) PositiveBG.Published.deriveTame.localTame
    D.symbol hne hp (fun i ↦ (hχ i).2)
  obtain ⟨hw,hr,hi⟩ := H ha hv hne hu hq he hn χ hχ X hX
  exact ⟨D.symbol,D.prime,X,hX,hw ht,hr,hi⟩

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem
end

noncomputable section
namespace BUFM.PositiveBG.Published
open TameGeometry MatrixTheorem
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 360000
open Primes Primes.Marking Geometry Incidence Series

structure FramedArithmetic.{a} (D : FiniteReciprocity.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.ConjugacyDensity F
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], CyclicPairings D K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Components D p
  products : TensorCompletion.LemmaThree.{a}

theorem FramedArithmetic.full {d : FiniteReciprocity.{u}} (E : FramedArithmetic d) :
    CyclicArithmetic d :=
  {E with old := fun p _ ↦ FixedResidue.UnitType.Components.separate (d:=d) (E.old p)}

end BUFM.PositiveBG.Published
end

#print axioms BUFM.PositiveBG.Published.FramedArithmetic.full

end


-- JrRecBoundary
section



/-! # Additivity of the positive carry in both variables -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
open CompactSupport CompactSupport.Segment IntegralBoundary
open Primes.Catalogue
namespace Carry

variable {K : Type u} [Field K] {n m : ℕ} [NeZero n] [NeZero m]
local notation "Id₀" => MonoidHom.id (GK K)

structure Character (K : Type u) [Field K] (n : ℕ) where
  val : GK K → ZMod n
  lc : IsLocallyConstant val
  law : ∀ g h, val (g*h) = val g + val h

namespace Character

variable (χ : Character K n)

def classAt (a : Kˣ) : ZTwo (algebraic Id₀) :=
  cyclic Id₀ (scalar a) (fun g ↦ (actOn g).commutes a.val) χ.val χ.lc χ.law

def value (a : Kˣ) : HTwo (algebraic Id₀) :=
  qTwo _ (χ.classAt a)

theorem value_mul (a b : Kˣ) : χ.value (a*b) = χ.value a + χ.value b := by
  rw [value,value,value,← map_add]
  apply congrArg (qTwo _)
  apply Subtype.ext
  funext g h
  apply Additive.toMul.injective
  change (scalar (a*b))^(carry χ.val g h) =
    (scalar a)^(carry χ.val g h) * (scalar b)^(carry χ.val g h)
  rw [show scalar (a*b) = scalar a * scalar b from map_mul (Units.map _) a b,mul_pow]

def evaluate (I : NormSymbol.Invariant Id₀) : Kˣ →* Multiplicative CompactSupport.Circle :=
  MonoidHom.mk' (fun a ↦ .ofAdd (I (χ.value a)))
    (fun a b ↦ by dsimp only; rw [χ.value_mul,map_add,ofAdd_add])

theorem value_lift (a : Kˣ) (g h : GK K) :
    ∃ k : ℤ, rationalLift χ.val g + rationalLift χ.val h - rationalLift χ.val (g*h) = k ∧
      (χ.classAt a).val g h = k • (Additive.ofMul (scalar a) : Scalars K) :=
  IntegralBoundary.cup (l:=Id₀) (scalar a) (fun g ↦ (actOn g).commutes a.val) χ.lc χ.law g h

omit [NeZero n] in
theorem lc_lift : IsLocallyConstant (rationalLift χ.val) :=
  χ.lc.comp (fun x ↦ (x.val : ℚ) / (n : ℚ))

theorem value_eq (ψ : Character K m)
    (e : ∀ g, fraction n (χ.val g) = fraction m (ψ.val g)) (a : Kˣ) :
    χ.value a = ψ.value a := by
  exact lift_independent a _ _ χ.lc_lift ψ.lc_lift
    (fun g ↦ by simpa only [fraction_apply,rationalLift] using e g)
    _ _ (χ.value_lift a) (ψ.value_lift a)

omit [NeZero n] in
def plus (ψ : Character K n) : Character K n where
  val g := χ.val g + ψ.val g
  lc := χ.lc.comp₂ ψ.lc (· + ·)
  law g h := by rw [χ.law,ψ.law]; abel

theorem value_add (ψ : Character K n) (a : Kˣ) :
    (χ.plus ψ).value a = χ.value a + ψ.value a := by
  rw [value,value,value,← map_add]
  refine lift_independent a _ (fun g ↦ rationalLift χ.val g + rationalLift ψ.val g)
    (χ.plus ψ).lc_lift (χ.lc_lift.comp₂ ψ.lc_lift (· + ·)) ?_ _ _
    ((χ.plus ψ).value_lift a) ?_
  · intro g
    simpa only [fraction_apply,rationalLift,AddCircle.coe_add] using
      map_add (fraction n) (χ.val g) (ψ.val g)
  intro g h
  obtain ⟨k,hk,ek⟩ := χ.value_lift a g h
  obtain ⟨j,hj,ej⟩ := ψ.value_lift a g h
  refine ⟨k+j,?_,?_⟩
  · dsimp only; rw [Int.cast_add,← hk,← hj]; ring
  change (χ.classAt a).val g h + (ψ.classAt a).val g h = _
  rw [ek,ej]
  exact (add_smul k j (Additive.ofMul (scalar a) : Scalars K)).symm

def times (b : ℕ) : Character K n where
  val g := b • χ.val g
  lc := χ.lc.comp (b • ·)
  law g h := by rw [χ.law,smul_add]

theorem value_times (a : Kˣ) (b : ℕ) :
    (χ.times b).value a = b • χ.value a := by
  induction b with
  | zero =>
    rw [zero_smul]
    have h : ((χ.times 0).plus (χ.times 0)).value a = (χ.times 0).value a :=
      value_eq _ _ (by intro g; simp only [plus,times,zero_smul,zero_add]) a
    rw [value_add] at h
    exact left_eq_add.mp h.symm
  | succ b ih =>
    have h : (χ.times (b+1)).value a = ((χ.times b).plus χ).value a :=
      value_eq _ _ (by intro g; simp only [plus,times,succ_nsmul]) a
    rw [h,value_add,ih,succ_nsmul]

end Character
end Carry
end FiniteComparison.FiniteExtensions.Independent
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.Carry.Character.value_times
#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.Carry.Character.value_mul

end


-- JrRecNorm
section


/-! # A norm kills the positive cyclic factor set

The partial products of the conjugates of a norm preimage are the
components of a continuous one-cochain. This works in every degree.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
open CompactSupport CompactSupport.Segment IntegralBoundary
open Primes.Catalogue
namespace Carry

open Finset
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} [NeZero n]
local notation "Id₀" => MonoidHom.id (GK K)

def fromLayer (A : Layer K) (i : A.Automorphism ≃* Multiplicative (ZMod n)) : Character K n where
  val g := (i (A.res g)).toAdd
  lc := A.locally.comp fun z ↦ (i z).toAdd
  law g h := by simp only [map_mul,toAdd_mul]

def residues (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := i.val
  invFun j := ⟨j.val,ZMod.val_lt j⟩
  left_inv x := Fin.ext (by dsimp only; rw [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt])
  right_inv x := ZMod.natCast_zmod_val x

def partialSum {M : Type u} [AddCommGroup M] (b : ZMod n → M) (k : ℕ) : M :=
  ∑ j ∈ range k, b j

omit [NeZero n] in
theorem partialSum_cycle {M : Type u} [AddCommGroup M] (b : ZMod n → M) (k t : ℕ) :
    partialSum b (k+n*t) = t • partialSum b n + partialSum b k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm _ n]
    have e (r : ℕ) : partialSum b (n+r) = partialSum b n + partialSum b r := by
      simp only [partialSum,sum_range_add,Nat.cast_add,ZMod.natCast_self,zero_add]
    rw [e,ih,succ_nsmul]
    abel

omit [CharZero K] in
theorem sum_sc {I : Type*} (s : Finset I) (b : I → Scalars K) :
    valSc (∑ i ∈ s, b i) = ∏ i ∈ s, valSc (b i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; rfl
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,valSc_add,ih]

variable (A : Layer K) (i : A.Automorphism ≃* Multiplicative (ZMod n)) (u : A.Eˣ)

def conjugate (j : ZMod n) : Scalars K :=
  let emb := (FieldView.fromSubfield A.E).subfield
  let σ := i.symm (.ofAdd j)
  Additive.ofMul (Units.map emb.toRingHom.toMonoidHom
    (Units.map σ.toAlgHom.toRingHom.toMonoidHom u))

omit [NeZero n] in
theorem translate (g : GK K) (j : ZMod n) :
    algebraic Id₀ g (conjugate A i u j) = conjugate A i u ((fromLayer A i).val g + j) := by
  apply sc_injective
  let emb := (FieldView.fromSubfield A.E).subfield
  change actOn g (emb ((i.symm (.ofAdd j)) u.val)) =
    emb (i.symm (.ofAdd ((i (A.res g)).toAdd + j)) u.val)
  rw [← Step.commutes,ofAdd_add,ofAdd_toAdd,map_mul,i.symm_apply_apply]
  rfl

theorem sum_norm :
    partialSum (conjugate A i u) n =
      (Additive.ofMul (scalar (Units.map (Algebra.norm K (S:=A.E)) u)) : Scalars K) := by
  let emb := (FieldView.fromSubfield A.E).subfield
  let e : Fin n ≃ A.Automorphism := (residues n).trans
    (Multiplicative.ofAdd.trans i.symm.toEquiv)
  apply sc_injective
  rw [partialSum,← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ conjugate A i u j) n,sum_sc]
  change _ = algebraMap K (AlgebraicClosure K) (Algebra.norm K u.val)
  rw [← emb.commutes,Algebra.norm_eq_prod_automorphisms,map_prod]
  exact Fintype.prod_equiv e _ _ (fun j ↦ rfl)

theorem norm_zero (a : Kˣ) (ha : a ∈ A.normGroup) :
    (fromLayer A i).value a = 0 := by
  obtain ⟨z,rfl⟩ := ha
  let χ := fromLayer A i
  let b := conjugate A i z
  rw [Character.value,qTwo,zero_iff]
  refine ⟨fun g ↦ partialSum b (χ.val g).val,χ.lc.comp (fun x ↦ partialSum b x.val),?_⟩
  funext g h
  have e : algebraic Id₀ g (partialSum b (χ.val h).val) =
      ∑ j ∈ range (χ.val h).val, b ((χ.val g).val+j : ℕ) := by
    rw [partialSum,map_sum]
    apply sum_congr rfl
    intro j hj
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
    exact translate A i z g j
  have m : partialSum b (χ.val g).val + algebraic Id₀ g (partialSum b (χ.val h).val) =
      partialSum b ((χ.val g).val + (χ.val h).val) := by
    rw [e]
    exact (sum_range_add (fun j : ℕ ↦ b j) _ _).symm
  let a := Units.map (Algebra.norm K (S:=A.E)) z
  have c : (χ.classAt a).val g h =
      carry χ.val g h • (Additive.ofMul (scalar a) : Scalars K) := by
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    rfl
  change (χ.classAt a).val g h =
    partialSum b (χ.val g).val + algebraic Id₀ g (partialSum b (χ.val h).val)
      - partialSum b (χ.val (g*h)).val
  rw [m,← carry_identity χ.law,partialSum_cycle,add_sub_cancel_right,c]
  exact congrArg (fun x ↦ carry χ.val g h • x) (sum_norm A i z).symm

end Carry
end FiniteComparison.FiniteExtensions.Independent
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.Carry.norm_zero

end


-- JrRecLayers
section


/-! # Cutting out a cyclic layer and evaluating the kernel of reciprocity -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
open CompactSupport CompactSupport.Segment IntegralBoundary
open Primes.Catalogue
namespace Carry

variable {K : Type u} [Field K] [CharZero K] {n : ℕ} [NeZero n]

theorem represent (χ : GK K →* Multiplicative (ZMod n)) (hl : IsLocallyConstant χ)
    (hs : Function.Surjective χ) :
    ∃ (A : Layer K) (i : A.Automorphism ≃* Multiplicative (ZMod n)),
      ∀ g, i (A.res g) = χ g := by
  let e : ULift.{u} (Multiplicative (ZMod n)) ≃* Multiplicative (ZMod n) :=
    MulEquiv.ulift
  let t := e.symm.toMonoidHom.comp χ
  have ht : IsLocallyConstant t := hl.comp e.symm
  obtain ⟨b,hb,he⟩ := Global.abelian (K:=K) (χ:=t) ht
  let q : Test (TopologicalAbelianization (GK K)) :=
    { H := ULift.{u} (Multiplicative (ZMod n)), χ := b, locally := hb }
  let D := cut q
  have hd (g) : D.i (D.layer.res g) = e.symm (χ g) := (D.eval g).trans (he g)
  have hu : Function.Surjective D.i := by
    intro y
    obtain ⟨g,hg⟩ := hs (e y)
    exact ⟨D.layer.res g,(hd g).trans ((congrArg e.symm hg).trans (e.symm_apply_apply _))⟩
  refine ⟨D.layer,(MulEquiv.ofBijective D.i ⟨D.inj,hu⟩).trans e,?_⟩
  exact fun g ↦ (congrArg e (hd g)).trans (e.apply_symm_apply _)

theorem faithful (χ : Character K n) :
    ∃ (m : ℕ) (_ : NeZero m) (A : Layer K) (i : A.Automorphism ≃* Multiplicative (ZMod m)),
      ∀ g, fraction n (χ.val g) = fraction m ((fromLayer A i).val g) := by
  letI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨m,hm,z,hz,hs,e⟩ := IntegralBoundary.denominator
    (fun g ↦ fraction n (χ.val g))
    (fun g h ↦ by dsimp only; rw [χ.law,map_add]) (χ.lc.comp (fraction n))
  letI := hm
  obtain ⟨A,i,h⟩ := represent z hz hs
  refine ⟨m,hm,A,i,fun g ↦ ?_⟩
  change fraction n (χ.val g) = fraction m (i (A.res g)).toAdd
  rw [h,e]

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "Ab₀" => TopologicalAbelianization (GK F₀)

theorem zero_at_kernel (D : BareSymbols (R:=R)) (χ : Character F₀ n)
    (a : F₀ˣ) (g : LocalGroup R)
    (hg : projection _ g = (D.finiteLaws.symbol.art a)⁻¹) (hk : χ.val g = 0) :
    χ.value a = 0 := by
  obtain ⟨m,hm,A,i,e⟩ := faithful χ
  letI := hm
  have hz : A.res g = 1 := by
    have h : fraction m (i (A.res g)).toAdd = fraction m 0 := by
      rw [map_zero]
      exact (e g).symm.trans (by rw [hk,map_zero])
    apply i.injective
    rw [map_one]
    exact Multiplicative.toAdd.injective (CompactSecond.FiniteRing.fraction_injective m h)
  rw [χ.value_eq (fromLayer A i) e]
  apply norm_zero
  obtain ⟨f,hf⟩ := D.single A
  have he := D.finiteLaws.at_layer A hf a g⁻¹ (by rw [map_inv,hg,inv_inv])
  rw [map_inv,hz,inv_one] at he
  rw [← kernel f,MonoidHom.mem_ker]
  exact he.symm

theorem canonical_unramified (D : BareSymbols (R:=R)) (β : LocalGroup R)
    (hβ : ResiduePower R β (Nat.card (ResidueField R))) (n : ℕ) [NeZero n] :
    ∃ (A : Layer F₀) (i : A.Automorphism ≃* Multiplicative (ZMod n)),
      (∀ g : LocalGroup R, ResiduePower R g 1 → A.res g = 1) ∧ (i (A.res β)).toAdd = 1 := by
  let e : ULift.{u} (Multiplicative (ZMod n)) ≃* Multiplicative (ZMod n) := MulEquiv.ulift
  obtain ⟨b,hb,he,hk⟩ := unramified_value D.finiteLaws hβ (e.symm (.ofAdd 1))
  let z := e.toMonoidHom.comp b
  have hv : z β = .ofAdd 1 := (congrArg e he).trans (e.apply_symm_apply _)
  have hs : Function.Surjective z := by
    intro y
    refine ⟨β ^ y.toAdd.val,?_⟩
    rw [map_pow,hv]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  obtain ⟨A,i,h⟩ := represent z (hb.comp e) hs
  refine ⟨A,i,?_,?_⟩
  · intro g hg
    apply i.injective
    rw [map_one,h]
    exact (congrArg e (hk g hg)).trans (map_one e)
  exact congrArg Multiplicative.toAdd ((h β).trans hv)

end Carry
end FiniteComparison.FiniteExtensions.Independent
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.Carry.zero_at_kernel
#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.Carry.canonical_unramified

end


-- JrRecCarry
section


/-! # The unramified invariant determines the general carry formula

The input on cyclic algebras is the case of Theorem 5 in Böckle and
Gvirtz with uniformizer parameter. No formula on ramified extensions
or choice of compatible characters is included in the input.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
open CompactSupport CompactSupport.Segment IntegralBoundary
open Primes.Catalogue
namespace Carry
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "Ab₀" => TopologicalAbelianization (GK F₀)

local notation "Id₀" => MonoidHom.id (GK F₀)

/-- In the unramified extension of degree n, the standard factor set
given by arithmetic Frobenius and a uniformizer has invariant 1/n. -/
def Unramified (I : NormSymbol.Invariant Id₀) : Prop :=
  ∀ (A : Layer F₀), (∀ g : LocalGroup R, ResiduePower R g 1 → A.res g = 1) →
    ∀ (β : LocalGroup R), ResiduePower R β (Nat.card (ResidueField R)) →
    ∀ {n : ℕ} [NeZero n] (i : A.Automorphism ≃* Multiplicative (ZMod n)),
      (i (A.res β)).toAdd = 1 →
      ∀ (π : R) (hπ : Irreducible π),
        I ((fromLayer A i).value (parameterUnit π hπ)) = fraction n 1

variable {I : NormSymbol.Invariant (MonoidHom.id (GK (FractionRing R)))}
    {n : ℕ} [NeZero n]

theorem prime (D : BareSymbols (R:=R)) (H : Unramified (R:=R) I)
    (χ : Character F₀ n) (π : R) (hπ : Irreducible π)
    (g : LocalGroup R) (hg : projection _ g = (D.finiteLaws.symbol.art (parameterUnit π hπ))⁻¹) :
    I (χ.value (parameterUnit π hπ)) = fraction n (χ.val g) := by
  obtain ⟨ℓ,hℓ⟩ := CharP.exists (ResidueField R)
  haveI : Fact ℓ.Prime := ⟨CharP.char_is_prime (ResidueField R) ℓ⟩
  obtain ⟨β,hβ⟩ := TameGeometry.MatrixTheorem.arithmetic_lift (A:=R) ℓ
  obtain ⟨A,i,ha,hi⟩ := canonical_unramified D β hβ n
  let x := parameterUnit π hπ
  let η := fromLayer A i
  have he : η.val g = 1 := by
    obtain ⟨e,hn⟩ := D.single A
    have hr : A.res g⁻¹ = (A.res β)⁻¹ := by
      apply Eq.trans (D.finiteLaws.at_layer A hn x g⁻¹ (by rw [map_inv,hg,inv_inv]))
      exact base_frobenius hn ha π hπ β hβ
    rw [map_inv,inv_inj] at hr
    change (i (A.res g)).toAdd = 1
    rw [hr,hi]
  let b := (-χ.val g).val
  have hb : b • (1 : ZMod n) = -χ.val g := by
    rw [nsmul_eq_mul,mul_one]
    exact ZMod.natCast_zmod_val _
  have hz : (χ.plus (η.times b)).val g = 0 := by
    change χ.val g + b • η.val g = 0
    rw [he,hb,add_neg_cancel]
  have ho := congrArg I (zero_at_kernel D _ x g hg hz)
  rw [Character.value_add,Character.value_times,map_add,map_nsmul,map_zero] at ho
  have hu : I (η.value x) = fraction n 1 := H A ha β hβ i hi π hπ
  rw [hu,← map_nsmul,hb,map_neg,← sub_eq_add_neg,sub_eq_zero] at ho
  exact ho

theorem formula (D : BareSymbols (R:=R)) (H : Unramified (R:=R) I)
    (A : Layer F₀) (i : A.Automorphism ≃* Multiplicative (ZMod n)) (a : F₀ˣ) :
    I ((fromLayer A i).value a) =
    fraction n (i ((art (D.single A).choose a)⁻¹)).toAdd := by
  let e := (D.single A).choose
  let q : F₀ˣ →* Multiplicative CompactSupport.Circle := MonoidHom.mk'
    (fun x ↦ .ofAdd (fraction n (i ((art e x)⁻¹)).toAdd))
    (by intro x y; dsimp only; rw [map_mul,mul_inv_rev,map_mul,toAdd_mul,map_add,
       add_comm,ofAdd_add])
  have h : (fromLayer A i).evaluate I = q := by
    apply ext_on_prime_elements
    intro π hπ
    obtain ⟨t,ht,hr⟩ :=
      D.finiteLaws.arithmetic A (D.single A).choose_spec (parameterUnit π hπ)
    have he := prime D H (fromLayer A i) π hπ t⁻¹ (by rw [map_inv,ht])
    change I ((fromLayer A i).value _) = fraction n (i (A.res t⁻¹)).toAdd at he
    rw [hr] at he
    exact congrArg Multiplicative.ofAdd he
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h a)

def realize (D : BareSymbols (R:=R)) (I : NormSymbol.Invariant Id₀)
    (h : Function.Injective I) (H : Unramified (R:=R) I) : CyclicInvariant D where
  inv := I
  inj := h
  formula A _ _ i a := formula D H A i a

end Carry
end FiniteComparison.FiniteExtensions.Independent
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.Carry.realize

end


-- JrRecLocal
section



/-! # Independent arithmetic local Artin maps give the finite geometric tests -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open PlaceRing PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
/-- Arithmetic notation. No topology on the coefficient DVR occurs here. -/
abbrev Arithmetic (R : Type u) [CommRing R] [IsDomain R] :=
  (FractionRing R)ˣ →* TopologicalAbelianization (GK (FractionRing R))

/-- Yoshida, Theorem A(i). The uniformizer condition is stated using a lift
to the absolute group acting as the arithmetic Frobenius on the residue field. -/
def IsArtin {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero R] (s : Arithmetic R) : Prop :=
  (∀ π : R, ∀ hπ : Irreducible π, ∃ β : LocalGroup R,
    ResiduePower R β (Nat.card (ResidueField R)) ∧
    projection _ β = s (parameterUnit π hπ)) ∧
  ∀ (A : Layer (FractionRing R)) (x : (FractionRing R)ˣ), x ∈ A.normGroup →
    ∀ g : LocalGroup R, projection _ g = s x → A.res g = 1

/-- Yoshida, *Local class field theory via Lubin-Tate theory*,
Ann. Fac. Sci. Toulouse (2008), Theorem A(i),(ii) and the existence
theorem (iv) on p. 428. Each field occurs individually. -/
structure Yoshida.{a} : Prop where
  characterization : ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R],
    ∃! s : Arithmetic R, IsArtin s
  quotient : ∀ {R : Type a} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    {s : Arithmetic R}, IsArtin s → ∀ A : Layer (FractionRing R),
    ∃ e : Iso A, ∀ (x : (FractionRing R)ˣ) (g : LocalGroup R),
      projection _ g = s x → A.res g = art e x
  transfer : ∀ {R S : Type a}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S]
    {s : Arithmetic R} {t : Arithmetic S}, IsArtin s → IsArtin t →
    ∀ (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S),
    f.Finite → (∀ x, f (into R x) = into S (j x)) →
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S)) (x : (FractionRing S)ˣ),
      mapAb J.emb J.continuous (t x) = s (Units.map (Algebra.norm (FractionRing R)) x)
  existence : ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    (D : Subgroup (FractionRing R)ˣ), D.FiniteIndex →
    (∃ k : ℕ, 0 < k ∧ ∀ x : Rˣ, x.val - 1 ∈ (maximalIdeal R)^k → unitsInto R x ∈ D) →
    ∃ B : Layer (FractionRing R), B.normGroup = D

namespace Yoshida

variable (Y : Yoshida.{u})
variable (R : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R]

def localAt : Arithmetic R := (Y.characterization R).exists.choose

theorem isLocalAt : IsArtin (Y.localAt R) := (Y.characterization R).exists.choose_spec

theorem identify {s : Arithmetic R} (hs : IsArtin s) : s = Y.localAt R :=
  (Y.characterization R).unique hs (Y.isLocalAt R)

variable {R}

omit [Finite (ResidueField R)] [CharZero R] in
theorem inertia_difference {g b : LocalGroup R} {n : ℕ}
    (hg : ResiduePower R g n) (hb : ResiduePower R b n) : ResiduePower R (g * b⁻¹) 1 := by
  intro x
  have he : integralAction b (integralAction b⁻¹ x) = x :=
    Subtype.ext (AlgEquiv.apply_symm_apply b x.val)
  have ht := hb (integralAction b⁻¹ x)
  rw [he] at ht
  rw [pow_one]
  exact (hg (integralAction b⁻¹ x)).trans ht.symm

/-- Arbitrary finite quotients of the arithmetic Artin map satisfy the
geometric tests after inversion. The Frobenius lifts need not coincide. -/
theorem inverseNormalized (A : Layer (FractionRing R)) (e : Iso A)
    (he : ∀ (x : (FractionRing R)ˣ) (g : LocalGroup R),
      projection _ g = Y.localAt R x → A.res g = art e x) :
    normalized ((MulEquiv.inv ((FractionRing R)ˣ ⧸ A.normGroup)).trans e) := by
  intro S _ _ _ _ _ _ _ _ _ _ j _ f h hf
  letI := f.toAlgebra
  intro J hi β hβ y hy
  obtain ⟨γ,hγ,hg⟩ := (Y.isLocalAt S).1 y hy
  have ha := he _ (J.emb γ) ((congrArg (mapAb J.emb J.continuous) hg).trans
    (Y.transfer (Y.isLocalAt R) (Y.isLocalAt S) j f h hf J _))
  have hb := hi _ (inertia_difference hγ hβ)
  rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one] at hb
  change e ((QuotientGroup.mk' A.normGroup _)⁻¹) = _
  rw [map_inv]
  exact congrArg Inv.inv (ha.symm.trans hb)

variable [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]

omit [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R] in
theorem open_congruence (D : Subgroup (FractionRing R)ˣ)
    (h : IsOpen ((unitsInto R) ⁻¹' (D : Set (FractionRing R)ˣ))) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : Rˣ, x.val - 1 ∈ (maximalIdeal R)^k → unitsInto R x ∈ D := by
  haveI : CompactSpace Rˣ := units_compact _
  let V : Set R := (fun x : Rˣ ↦ x.val) '' ((unitsInto R) ⁻¹' (D : Set (FractionRing R)ˣ))ᶜ
  have hv : IsClosed V := (h.isClosed_compl.isCompact.image Units.continuous_val).isClosed
  have ha : IsOpen ((fun x : R ↦ x + 1) ⁻¹' Vᶜ) :=
    hv.isOpen_compl.preimage (continuous_id.add continuous_const)
  have hz : (0 : R) ∈ (fun x : R ↦ x + 1) ⁻¹' Vᶜ := by
    rintro ⟨x,hx,h₁⟩
    have hx' : x = 1 := Units.ext (h₁.trans (zero_add 1))
    exact hx (show unitsInto R x ∈ D by rw [hx',map_one]; exact D.one_mem)
  obtain ⟨m,hm⟩ := Scaling.cofinal R _ (ha.mem_nhds hz)
  refine ⟨m+1,Nat.succ_pos m,?_⟩
  intro x hx
  refine Classical.byContradiction fun hn ↦ ?_
  exact hm (Ideal.pow_le_pow_right (Nat.le_succ m) hx) ⟨x,hn,(sub_add_cancel x.val 1).symm⟩

theorem finite (Y : Yoshida.{u}) : FiniteReciprocity.{u} := by
  intro R _ _ _ _ _ _ _ _ _ _
  constructor
  · intro D hd ho
    exact Y.existence R D hd (open_congruence D ho)
  · intro A
    obtain ⟨e,he⟩ := Y.quotient (Y.isLocalAt R) A
    exact ⟨_,Y.inverseNormalized A e he⟩

end Yoshida
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Yoshida.finite

end


-- JrRecGlobal
section



/-! # Passage from idèle classes to arbitrary finite local tests -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open PlaceRing PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison

open SinglePlace.BaseChange.Satake.Cuspidal
open SinglePlace.Induction.CMNorm GlobalArtin Completions
open Dwork.Hecke NormClasses FiniteComparison

/-- The map on the norm quotient induced by reciprocity. -/
def Induced {G H T : Type u} [CommGroup G] [Group T] (D : Subgroup G)
    (P : G → H → Prop) (r : H → T) : Prop :=
  ∃ e : (G ⧸ D) ≃* T, ∀ (a : G) (σ : H), P a σ → r σ = e (QuotientGroup.mk' D a)

/-- Fesenko, EMS Surveys in Mathematical Sciences 8 (2021),
pp. 110–111, §3, Parts I–II. A single slot is the local factor of the
global product of reciprocity maps. Norms here are the images of idèles,
formed by multiplying all the Galois conjugates, including at infinity. -/
structure Fesenko.{a} : Prop where
  reciprocity : ∀ (K : Type a) [Field K] [NumberField K],
    ∃ Ψ : classes K →* TopologicalAbelianization (GK K), Continuous Ψ ∧
      (∀ v : Place K, ∃ s : Arithmetic (O v), IsArtin s ∧ ∀ x : (panel v).Fˣ,
        Ψ (project K (finitePart K (slot v x))) = mapAb (chart v).2.ρ (chart v).2.cont (s x)) ∧
      (∀ (L : Type a) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
        commutative K L → ∃ Z : FieldView K L,
          Induced (NormClasses.image K L) (fun a σ ↦ projection _ σ = Ψ a) (Step.restriction Z))
  existence : ∀ (K : Type a) [Field K] [NumberField K] (D : Subgroup (classes K)),
    D.FiniteIndex → IsOpen (D : Set (classes K)) →
      ∃ (L : Type a) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (_ : IsGalois K L), commutative K L ∧ D = NormClasses.image K L

namespace Yoshida

/-- A locally constant abelian action factors through one of the finite
layers. First cut out the layer, then choose a quotient map over it.
Every other lift producing the same finite element acts identically. -/
theorem restriction_at (Y : Yoshida.{u})
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    {H : Type u} [CommGroup H] [Finite H]
    (χ : LocalGroup R →* H) (hχ : IsLocallyConstant χ) :
    ∃ A : Layer (FractionRing R), ∃ e : Iso A, normalized e ∧
      ∀ (x : (FractionRing R)ˣ) (g : LocalGroup R), A.res g = (art e x)⁻¹ →
        ∀ b : LocalGroup R, projection _ b = Y.localAt R x → χ g = χ b := by
  obtain ⟨t,ht,he⟩ := Global.abelian (K:=FractionRing R) (χ:=χ) hχ
  let q : Test (Target R) := { H := H, χ := t, locally := ht }
  let A := (FiniteComparison.FiniteExtensions.cut q).layer
  obtain ⟨e,h⟩ := Y.quotient (Y.isLocalAt R) A
  refine ⟨A,_,Y.inverseNormalized A e h,?_⟩
  intro x g hg b hb
  have hg' : A.res g = A.res b := by
    rw [h _ b hb]
    change A.res g = (e ((QuotientGroup.mk' A.normGroup x)⁻¹))⁻¹ at hg
    rw [map_inv,inv_inv] at hg
    exact hg
  have h₀ (z : LocalGroup R) : (FiniteComparison.FiniteExtensions.cut q).i (A.res z) = χ z :=
    ((FiniteComparison.FiniteExtensions.cut q).eval z).trans (he z)
  exact (h₀ g).symm.trans ((congrArg (FiniteComparison.FiniteExtensions.cut q).i hg').trans (h₀ b))

end Yoshida
namespace Fesenko

theorem descend {G H T : Type u} [CommGroup G] [TopologicalSpace G] [Group T]
    {D : Subgroup G} {P : G → H → Prop} {r : H → T}
    (hI : Induced D P r)
    {f : G → T} (hf : IsLocallyConstant f) (hfb : ∀ a, ∃ σ, P a σ ∧ f a = r σ)
    {C : (G → T) → Prop} (hC : ∀ g, (∀ a σ, P a σ → r σ = g a) → C g) :
    InQuotient D C := by
  obtain ⟨e,he⟩ := hI
  refine ⟨?_,e,hC _ he⟩
  have h₀ : (D : Set G) = f ⁻¹' {1} := by
    ext a
    obtain ⟨σ,hσ,h⟩ := hfb a
    change a ∈ D ↔ f a = 1
    rw [h,he _ _ hσ, map_eq_one_iff e e.injective]
    exact (QuotientGroup.eq_one_iff a).symm
  rw [h₀]
  exact hf.isOpen_fiber 1

/-- On each local slot compare the factor with the chosen arithmetic
map by its characterization, then pass to the finite test above. -/
theorem finite (F : Fesenko.{u}) (Y : Yoshida.{u}) : FiniteArtin.{u} := by
  intro K _ _
  obtain ⟨Ψ,hΨ,hl,hg⟩ := F.reciprocity K
  constructor
  · intro L _ _ _ _ hc
    obtain ⟨Z,hI⟩ := hg L hc
    refine ⟨Z,?_⟩
    rw [classNorm_eq]
    letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
    obtain ⟨r,hr,hr₀⟩ := Global.abelian (χ:=Step.restriction Z) (restrict_locally Z)
    refine descend hI (hr.comp_continuous hΨ) ?_ ?_
    · intro a
      obtain ⟨σ,hσ⟩ := Global.projection_onto _ (Ψ a)
      exact ⟨σ,hσ,(congrArg r hσ.symm).trans (hr₀ σ)⟩
    intro f he v
    let χ := (Step.restriction Z).comp (chart v).2.ρ
    have hχ : IsLocallyConstant χ := (restrict_locally Z).comp_continuous (chart v).2.cont
    obtain ⟨A,e',hen,hh⟩ := Y.restriction_at χ hχ
    refine ⟨A,e',hen,?_⟩
    intro x g hg'
    obtain ⟨s,hs,hx⟩ := hl v
    obtain ⟨b,hb⟩ := Global.projection_onto _ (Y.localAt (O v) x)
    have h₁ : projection _ ((chart v).2.ρ b) = Ψ (project K (finitePart K (slot v x))) := by
      rw [hx,Y.identify _ hs]
      exact congrArg (mapAb (chart v).2.ρ (chart v).2.cont) hb
    exact (he _ _ h₁).symm.trans (hh x g hg' b hb).symm
  · intro D hd h
    obtain ⟨L,f,n,a,i,hc,hD⟩ := F.existence K D hd (D.isOpen_of_isClosed_of_finiteIndex h)
    exact ⟨L,f,n,a,i,hc,hD.trans classNorm_eq.symm⟩

end Fesenko
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Fesenko.finite

end
