import CoreBatch10902
import CoreBatch10919
import CoreBatch10926


-- CyclicCenter
section


/-! # Descent of an invariant character through a cyclic quotient -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BUFM.Kummer
open Subgroup
variable {G H C A : Type*} [Group G] [Group H] [Group C] [Group A]

theorem central_kernel (i : H →* G) (q : H →* A)
    (p : G →* C) [IsCyclic C] (hp : i.range = p.ker)
    (hc : ∀ s : G, ∀ a : H, ∃ b : H, i b = s * i a * s⁻¹ ∧ q b = q a) :
    (q.ker.map i).Normal ∧ ∀ x y : G, x*y*(y*x)⁻¹ ∈ q.ker.map i := by
  let N := q.ker.map i
  haveI hN : N.Normal := by
    constructor
    rintro _ ⟨a,ha,rfl⟩ s
    obtain ⟨b,hb,h⟩ := hc s a
    exact ⟨b,h.trans ha,hb⟩
  have hle : N ≤ p.ker := by
    rw [← hp]
    rintro _ ⟨a,_,rfl⟩
    exact ⟨a,rfl⟩
  let r := QuotientGroup.lift N p hle
  let f := QuotientGroup.mk' N
  have hk : r.ker ≤ center (G ⧸ N) := by
    intro z hz
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N z
    have hu : u ∈ p.ker := hz
    rw [← hp] at hu
    obtain ⟨a,rfl⟩ := hu
    apply mem_center_iff.mpr
    intro g
    obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective N g
    obtain ⟨b,hb,h⟩ := hc s a
    have hw : b * a⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker,map_mul,h,map_inv,mul_inv_cancel]
    have he : f (i (b * a⁻¹)) = 1 := (QuotientGroup.eq_one_iff (N:=N) _).mpr ⟨_,hw,rfl⟩
    rw [map_mul i, map_inv i, hb, map_mul, map_inv, mul_inv_eq_one,
      map_mul, map_inv, mul_inv_eq_iff_eq_mul, map_mul] at he
    exact he
  refine ⟨hN,fun x y ↦ ?_⟩
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  change f (x*y*(y*x)⁻¹) = 1
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
  exact commutative_of_cyclic_center_quotient r hk _ _

end BUFM.Kummer

end


-- FieldTower
section


/-! # A two-stage fixed field, viewed inside the first algebraic closure -/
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
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single

variable {K L : Type u} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
variable (V : FieldView K L) (A : Layer L)


def inclusionOf : ↥A.E →ₐ[K] AlgebraicClosure K :=
  V.e.symm.toAlgHom.comp (A.E.val.restrictScalars K)

theorem tower_kernel :
    (inclusionOf V A).fieldRange.fixingSubgroup = A.res.ker.map V.emb := by
  rw [A.ker]
  ext s
  constructor
  · intro hs
    have hfix (x : A.E) : actOn s (V.e.symm x.val) = V.e.symm x.val :=
      hs ⟨_,x,rfl⟩
    have hm : s ∈ V.emb.range := by
      apply (V.mem_range s).mpr
      intro y
      exact hfix (algebraMap L A.E y)
    obtain ⟨a,rfl⟩ := hm
    refine ⟨a,?_,rfl⟩
    intro x
    have hx := congrArg V.e (hfix x)
    rw [V.compat,V.e.apply_symm_apply] at hx
    exact hx
  · rintro ⟨a,ha,rfl⟩ ⟨_,x,rfl⟩
    change actOn (V.emb a) (V.e.symm x.val) = V.e.symm x.val
    apply V.e.injective
    rw [V.compat,V.e.apply_symm_apply]
    exact ha x

variable [FiniteDimensional K L]

theorem field_finite : FiniteDimensional K (inclusionOf V A).fieldRange := by
  haveI : FiniteDimensional K A.E := Module.Finite.trans L _
  exact Module.Finite.equiv (AlgEquiv.ofInjectiveField (inclusionOf V A)).toLinearEquiv

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- AbelianTower
section


/-! # Norm descent along a cyclic extension

For an invariant finite character upstairs, its kernel in the absolute
group defines an abelian extension downstairs. Its norm subgroup is
contained in the image of the given norm subgroup under the lower norm.
-/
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
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single

variable {K L : Type u} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
variable (V : FieldView K L) (A : Layer L)


variable [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]

theorem abelian_tower {H : Type*} [Group H] (q : GK L →* H)
    (hk : q.ker = A.res.ker)
    (hc : ∀ s : GK K, ∀ a : GK L, ∃ b, V.emb b = s * V.emb a * s⁻¹ ∧ q b = q a) :
    ∃ B : Layer K, B.normGroup ≤ A.normGroup.map (Units.map (Algebra.norm K)) := by
  obtain ⟨hN,hC⟩ := BUFM.Kummer.central_kernel V.emb q (Step.restriction V) (Step.kernel V).symm hc
  let M := (inclusionOf V A).fieldRange
  have hM : M.fixingSubgroup = q.ker.map V.emb := by
    rw [hk]; exact tower_kernel V A
  haveI : FiniteDimensional K M := field_finite V A
  haveI : IsGalois K M := (InfiniteGalois.normal_iff_isGalois M).mp (by rw [hM]; exact hN)
  let Z := FieldView.fromSubfield M
  let ρ := Step.restriction Z
  have hr : ρ.ker = q.ker.map V.emb := by
    rw [Step.kernel,FieldView.range_eq,FieldView.natural_range,hM]
  have ha (a b : M ≃ₐ[K] M) : a*b = b*a := by
    obtain ⟨x,rfl⟩ := Step.onto Z a
    obtain ⟨y,rfl⟩ := Step.onto Z b
    have h : x*y*(y*x)⁻¹ ∈ ρ.ker := by rw [hr]; exact hC x y
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul] at h
    exact h
  let B : Layer K := ⟨M,ha⟩
  refine ⟨B,?_⟩
  let e : M ≃ₐ[K] A.E := (AlgEquiv.ofInjectiveField (inclusionOf V A)).symm
  rintro _ ⟨x,rfl⟩
  let y := Units.map e.toAlgHom.toMonoidHom x
  refine ⟨Units.map (Algebra.norm L (S:=↥A.E)) y, ⟨y,rfl⟩,Units.ext ?_⟩
  change Algebra.norm K (Algebra.norm L (e x.val)) = Algebra.norm K (show M from x.val)
  rw [Algebra.norm_norm,Algebra.norm_eq_of_algEquiv]

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- CyclicDescent
section



/-! # Passing from one local field to the preceding field in a cyclic tower -/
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

namespace Single

set_option linter.unusedSectionVars false
def Realizes (R : Type u) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) : Prop :=
  ∀ D : Subgroup (FractionRing R)ˣ, D.FiniteIndex →
    (∀ x : (FractionRing R)ˣ, x^n ∈ D) → ∃ B : Layer (FractionRing R), B.normGroup = D

variable {n : ℕ}

theorem descend (F : Normal (R:=R)) (d : LocalSymbols.Comparison.Over R)
    (G : Normal (R:=d.S)) (h : Realizes d.S n) :
    letI := d.f.toAlgebra
    ∀ [_g : IsGalois (FractionRing R) (FractionRing d.S)]
      [_c : IsCyclic (FractionRing d.S ≃ₐ[FractionRing R] FractionRing d.S)], Realizes R n := by
  letI := d.f.toAlgebra
  haveI : FiniteDimensional (FractionRing R) (FractionRing d.S) := d.relative
  intro g c D hd hn
  haveI : Finite ((FractionRing R)ˣ ⧸ D) := Subgroup.finite_quotient_of_finiteIndex
  let ν : (FractionRing d.S)ˣ →* (FractionRing R)ˣ := Units.map (Algebra.norm (FractionRing R))
  let θ := (QuotientGroup.mk' D).comp ν
  have hp (x : (FractionRing d.S)ˣ) : x^n ∈ θ.ker := by
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hn _)
  obtain ⟨A,hA⟩ := h θ.ker inferInstance hp
  obtain ⟨q,hq,hk,hm⟩ := realize (H:=(FractionRing R)ˣ ⧸ D) (θ:=θ) G A hA
  have hc (s : GK (FractionRing R)) (a : GK (FractionRing d.S)) :
      ∃ b, d.J.emb b = s * d.J.emb a * s⁻¹ ∧ q b = q a := by
    obtain ⟨m,hw,hu⟩ := conjugation d.j d.finite d.f d.over d.J s
    exact ⟨m.act a, hu a, hm.invariant m G hq (fun x ↦ congrArg (QuotientGroup.mk' D) (hw x)) a⟩
  obtain ⟨B,hB⟩ := abelian_tower d.J A q hk hc
  refine sharpen F B (hB.trans ?_)
  rintro _ ⟨x,hx,rfl⟩
  rw [hA] at hx
  exact (QuotientGroup.eq_one_iff _).mp hx

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- CyclicFactor
section

/-! # A nontrivial cyclic factor without any classification of abelian groups -/
set_option autoImplicit false
namespace BUFM.Kummer
open Subgroup

theorem cyclic_factor (C : Type*) [CommGroup C] [Finite C] [Nontrivial C] :
    ∃ N : Subgroup C, N ≠ ⊤ ∧ IsCyclic (C ⧸ N) := by
  classical
  obtain ⟨N,hN⟩ := IsCoatomic.exists_coatom (α:=Subgroup C)
  obtain ⟨g,hg⟩ : ∃ g : C, g ∉ N := by
    by_contra! h
    exact hN.1 (top_unique (fun g _ ↦ h g))
  let p := QuotientGroup.mk' N
  let P := (zpowers (p g)).comap p
  have hle : N ≤ P := by
    intro x hx
    change p x ∈ zpowers (p g)
    rw [show p x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact one_mem _
  have hlt : N < P := lt_of_le_of_ne hle (fun h ↦ hg (by rw [h]; exact Subgroup.mem_zpowers _))
  have ht := hN.2 P hlt
  refine ⟨N,hN.1,⟨p g, ?_⟩⟩
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
  exact (show x ∈ P by rw [ht]; exact mem_top x)
end BUFM.Kummer

end


-- CyclicModel
section


/-! # A cyclic extension in the integral model of a local field -/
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

namespace Single

set_option linter.unusedSectionVars false
theorem cyclic_model {C : Type*} [Group C] [IsCyclic C]
    (p : LocalGroup R →* C) (hp : IsLocallyConstant p) :
    ∃ d : LocalSymbols.Comparison.Over R,
      d.resHom.range = p.ker ∧
      letI := d.f.toAlgebra
      IsGalois (FractionRing R) (FractionRing d.S) ∧
        IsCyclic (FractionRing d.S ≃ₐ[FractionRing R] FractionRing d.S) := by
  have ho : IsOpen (p.ker : Set (LocalGroup R)) := hp.isOpen_fiber 1
  let M := fixedField p.ker
  have hk : M.fixingSubgroup = p.ker :=
    fixingSubgroup_fixedField ⟨p.ker,p.ker.isClosed_of_isOpen ho⟩
  haveI : FiniteDimensional (FractionRing R) M :=
    (InfiniteGalois.isOpen_iff_finite M).mp (by rw [hk]; exact ho)
  obtain ⟨d,hd⟩ := integer_model M
  letI := d.f.toAlgebra
  have hr : d.J.emb.range = p.ker := hd.trans hk
  refine ⟨d,hr,?_⟩
  haveI : IsGalois (FractionRing R) d.J.subfield.fieldRange :=
    (InfiniteGalois.normal_iff_isGalois _).mp
      (by rw [← FieldView.range_eq,hr]; exact inferInstance)
  haveI : IsGalois (FractionRing R) (FractionRing d.S) :=
    IsGalois.of_algEquiv (E:=↥d.J.subfield.fieldRange) (AlgEquiv.ofInjectiveField d.J.subfield).symm
  refine ⟨inferInstance,?_⟩
  let r := Step.restriction d.J
  have hkr : r.ker = p.ker := (Step.kernel d.J).trans hr
  obtain ⟨g,hg⟩ := factor_onto r (Step.onto d.J) p hkr.le
  apply isCyclic_of_injective g
  apply g.ker_eq_bot_iff.mp
  apply bot_unique
  intro a ha
  obtain ⟨x,rfl⟩ := Step.onto d.J a
  have hx : x ∈ p.ker := (hg x).symm.trans ha
  rw [← hkr] at hx
  exact (show r x = 1 from hx)

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- CycloCharacter
section


/-! # One finite abelian character detects the action on all n-th roots -/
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
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single


variable (K : Type u) [Field K] [CharZero K] (n : ℕ) [NeZero n]

abbrev cycloTarget := (ZMod (Fintype.card {x // x ∈ rootsOfUnity n (AlgebraicClosure K)}))ˣ

theorem cyclo_character :
    ∃ p : GK K →* cycloTarget K n, IsLocallyConstant p ∧
      ∀ ζ : AlgebraicClosure K, IsPrimitiveRoot ζ n → ∀ g, p g = 1 → actOn g ζ = ζ := by
  let L := AlgebraicClosure K
  let a := MulSemiringAction.toRingAut (L ≃ₐ[K] L) L
  let p := (ModularCyclotomicCharacter' L n).comp a
  let W := Set.range (fun z : rootsOfUnity n L ↦ z.val.val)
  let E := adjoin K W
  haveI : FiniteDimensional K E := finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have ho := (InfiniteGalois.isOpen_iff_finite E).mpr ‹FiniteDimensional K E›
  have hl : E.fixingSubgroup ≤ p.ker := by
    intro g hg
    rw [MonoidHom.mem_ker,← map_one p]
    apply Units.ext
    apply (ModularCyclotomicCharacter'.unique' L n (a g) (c:=(p 1).val) _).symm
    intro z hz
    have he : actOn g z.val = z.val :=
      (E.mem_fixingSubgroup_iff g).mp hg _ (subset_adjoin _ _ ⟨⟨z,hz⟩,rfl⟩)
    exact he.trans (ModularCyclotomicCharacter'.spec' L n (a 1) hz)
  refine ⟨p, BUFM.Marked.lc_of_open (p.ker.isOpen_of_mem_nhds
    (g:=1) (Filter.mem_of_superset (ho.mem_nhds (E.fixingSubgroup.one_mem)) hl)),?_⟩
  intro ζ hz g hg
  have hζ := hz.toRootsOfUnity.property
  have x := ModularCyclotomicCharacter'.spec' L n (a g) hζ
  have y := ModularCyclotomicCharacter'.spec' L n (a 1) hζ
  rw [show ModularCyclotomicCharacter' L n (a g) = ModularCyclotomicCharacter' L n (a 1)
      from hg.trans (map_one p).symm] at x
  exact x.trans y.symm

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- SingleExistence
section



/-! # Existence of norm subgroups from single normalized symbols

Descend in the cardinal of a finite abelian group detecting the action
on a primitive root. A cyclic quotient supplies the next integral model.
-/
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

namespace Single

set_option linter.unusedSectionVars false
def NormalizedSymbols.{a} : Prop :=
  ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R],
    Normal (R:=R)



theorem smaller {C : Type} [CommGroup C] [Finite C] (N : Subgroup C) (h : N ≠ ⊤) :
    Nat.card N < Nat.card C := by
  classical
  letI := Fintype.ofFinite C
  letI := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : N → C) Subtype.val_injective
  intro hs
  apply h
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := hs x
  exact y.property

variable (F : NormalizedSymbols.{u})
include F

theorem inductive_kummer {n : ℕ} (hn : 0 < n) (m : ℕ)
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]
    {C : Type} [CommGroup C] [Finite C]
    (p : GK (FractionRing R) →* C) (hp : IsLocallyConstant p) (hm : Nat.card C ≤ m)
    (z : AlgebraicClosure (FractionRing R)) (hz : IsPrimitiveRoot z n)
    (hfix : ∀ g, p g = 1 → actOn g z = z) : Realizes R n := by
  induction m using Nat.strong_induction_on generalizing R C with
  | h m ih =>
    rcases subsingleton_or_nontrivial C with hC | hC
    · have hi : z ∈ (⊥ : IntermediateField (FractionRing R) (AlgebraicClosure (FractionRing R))) := by
        rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
        exact fun g _ ↦ hfix g (Subsingleton.elim _ _)
      obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hi
      have hr : IsPrimitiveRoot x n := IsPrimitiveRoot.of_map_of_injective
        (f:=algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))
        (hx.symm ▸ hz) (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective
      intro D hd hD
      exact kummer (F R) hn hr hD
    obtain ⟨N,hN,cyc⟩ := BUFM.Kummer.cyclic_factor C
    let u := (QuotientGroup.mk' N).comp p
    have hu : IsLocallyConstant u := hp.comp _
    obtain ⟨d,hd,hg,hdc⟩ := cyclic_model (R:=R) u hu
    letI := d.f.toAlgebra
    have hsub (a : GK (FractionRing d.S)) : p (d.J.emb a) ∈ N := by
      have h : d.resHom a ∈ u.ker := by rw [← hd]; exact ⟨a,rfl⟩
      exact (QuotientGroup.eq_one_iff _).mp h
    let t : GK (FractionRing d.S) →* N := (p.comp d.J.emb).codRestrict N hsub
    have ht : IsLocallyConstant t := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      filter_upwards [(hp.comp_continuous d.J.continuous).eventually_eq x] with y hy
      exact Subtype.ext hy
    have htfix (g : GK (FractionRing d.S)) (h : t g = 1) :
        actOn g (d.J.e z) = d.J.e z := by
      rw [← d.J.compat,hfix _ (congrArg Subtype.val h)]
    have hsm : Nat.card N < m := (smaller N hN).trans_le hm
    have hstep := ih _ hsm (R:=d.S) t ht le_rfl (d.J.e z)
      (hz.map_of_injective d.J.e.injective) htfix
    exact descend (F R) d (F d.S) hstep

theorem all_powers {n : ℕ} (hn : 0 < n) : Realizes R n := by
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : CharZero (FractionRing R) := IsFractionRing.charZero R
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (FractionRing R)) n
  obtain ⟨p,hp,hfix⟩ := cyclo_character (FractionRing R) n
  exact inductive_kummer F hn _ p hp le_rfl z hz (hfix z hz)

theorem NormalizedSymbols.complete : FiniteReciprocity.{u} := by
  intro R _ _ _ _ _ _ _ _ _ _
  refine ⟨?_,F R⟩
  intro D hd _
  haveI : Finite ((FractionRing R)ˣ ⧸ D) := Subgroup.finite_quotient_of_finiteIndex
  apply all_powers F (n:=Nat.card ((FractionRing R)ˣ ⧸ D)) Nat.card_pos D hd
  intro x
  apply (QuotientGroup.eq_one_iff (N:=D) _).mp
  change QuotientGroup.mk' D (x ^ _) = 1
  rw [map_pow]
  exact pow_card_eq_one'

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

#print axioms BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.Single.NormalizedSymbols.complete

end


-- RedIBTower
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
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
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


variable {M : Type u} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

variable [IsGalois K L] [IsGalois K M] [IsGalois L M]

def composeAuto (s : (L ≃ₐ[K] L) × (M ≃ₐ[L] M)) : M ≃ₐ[K] M :=
  s.1.liftNormal M * s.2.restrictScalars K

lemma composeAuto_apply (s : L ≃ₐ[K] L) (t : M ≃ₐ[L] M) (x : L) :
    composeAuto (s,t) (algebraMap L M x) = algebraMap L M (s x) := by
  change s.liftNormal M (t (algebraMap L M x)) = _
  rw [t.commutes,AlgEquiv.liftNormal_commutes]

lemma composeAuto_bijective : Function.Bijective (composeAuto (K:=K) (L:=L) (M:=M)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨s,t⟩ ⟨s',t'⟩ h
    have hs : s = s' := by
      ext x
      apply (algebraMap L M).injective
      rw [← composeAuto_apply s t,← composeAuto_apply s' t',h]
    subst s'
    have ht : t = t' := by
      have he : t.restrictScalars K = t'.restrictScalars K := mul_left_cancel h
      exact AlgEquiv.ext fun x => DFunLike.congr_fun he x
    rw [ht]
  rw [Fintype.card_prod,IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank,Module.finrank_mul_finrank K L M]

lemma product_tower (b : fullGroup M) :
    extendFull L M (productFull K (normFull L b)) = productFull K b := by
  let e := Equiv.ofBijective _ (composeAuto_bijective (K:=K) (L:=L) (M:=M))
  let f (s : M ≃ₐ[K] M) := conjugateFull (s.restrictScalars ℚ) b
  change extendFull L M (∏ s : L ≃ₐ[K] L, conjugateFull (s.restrictScalars ℚ) (normFull L b)) =
    ∏ s, f s
  rw [← e.prod_comp f,Fintype.prod_prod_type,map_prod]
  apply Finset.prod_congr rfl
  intro s _
  rw [← extend_conjugate (s.restrictScalars ℚ) ((s.liftNormal M).restrictScalars ℚ)
    (s.liftNormal_commutes M),normFull_spec]
  unfold productFull
  rw [map_prod]
  exact Finset.prod_congr rfl fun t _ => conjugate_mul _ _ _

theorem normFull_tower (b : fullGroup M) :
    normFull K (normFull L b) = normFull K b := by
  apply extend_injective (L:=M)
  rw [← extend_tower (L:=L),normFull_spec,product_tower,normFull_spec]

theorem normClass_tower (b : classes M) :
    normClass K L (normClass L M b) = normClass K M b := by
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal M).range b
  change normClass K L (normClass L M (project M b)) = normClass K M (project M b)
  rw [normClass_project,normClass_project,normClass_project,normFull_tower]


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBCyclic
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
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
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


variable {M : Type u} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

lemma compositeView (V : FieldView K L) (Y : FieldView L M) :
    ∃ Z : FieldView K M, Z.emb = V.emb.comp Y.emb := by
  haveI : IsScalarTower K L (AlgebraicClosure M) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply K M (AlgebraicClosure M),
        IsScalarTower.algebraMap_apply L M (AlgebraicClosure M), IsScalarTower.algebraMap_apply K L M]
  let W : FieldView K M := ⟨V.e.trans (Y.e.restrictScalars K)⟩
  refine ⟨W,MonoidHom.ext fun a => ?_⟩
  apply AlgEquiv.ext
  intro x
  apply W.e.injective
  rw [W.compat]
  change actOn a (Y.e (V.e x)) = Y.e (V.e (actOn (V.emb (Y.emb a)) x))
  rw [V.compat,Y.compat]

def FixedBy (V : FieldView K L) {H : Type u} [CommGroup H] (q : GK L →* H) : Prop :=
  ∀ s : GK K, ∀ a : GK L, ∃ b : GK L, V.emb b = s * V.emb a * s⁻¹ ∧ q b = q a

lemma abelianTower [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (V : FieldView K L) (Y : FieldView L M)
    {H : Type u} [CommGroup H] {q : GK L →* H} (hq : Y.emb.range = q.ker)
    (hc : FixedBy V q) :
    ∃ _ : IsGalois K M, commutative K M := by
  obtain ⟨Z,hZ⟩ := compositeView V Y
  obtain ⟨hN,hC⟩ := BUFM.Kummer.central_kernel V.emb q (Step.restriction V) (Step.kernel V).symm hc
  have hM : Z.emb.range = q.ker.map V.emb := by
    rw [hZ,← hq]
    exact MonoidHom.range_comp _ _
  have hN' : Z.subfield.fieldRange.fixingSubgroup.Normal := by rw [← Z.range_eq,hM]; exact hN
  haveI := (InfiniteGalois.normal_iff_isGalois Z.subfield.fieldRange).mp hN'
  let e : M ≃ₐ[K] Z.subfield.fieldRange := AlgEquiv.ofInjectiveField Z.subfield
  letI := IsGalois.of_algEquiv e.symm
  refine ⟨inferInstance,?_⟩
  intro a b
  obtain ⟨s,rfl⟩ := Step.onto Z a
  obtain ⟨t,rfl⟩ := Step.onto Z b
  have h : s*t*(t*s)⁻¹ ∈ (Step.restriction Z).ker := by
    rw [Step.kernel,hM]
    exact hC _ _
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul] at h
  exact h


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBMotion
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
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
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


structure Motion (K : Type u) [Field K] [NumberField K] where
  s : K ≃ₐ[ℚ] K
  c : AlgebraicClosure K ≃+* AlgebraicClosure K
  base : ∀ x, algebraMap K _ (s x) = c (algebraMap K _ x)
  act : GK K →* GK K
  equiv : ∀ a x, c (actOn (act a) x) = actOn a (c x)

theorem Motion.continuous (m : Motion K) : Continuous m.act :=
  krull_continuous _ m.c m.equiv

lemma motion_of [IsGalois K L] (V : FieldView K L) (g : GK K) :
    ∃ m : Motion L, (∃ s : L ≃ₐ[K] L, m.s = s.restrictScalars ℚ) ∧
      ∀ a, V.emb (m.act a) = g * V.emb a * g⁻¹ := by
  let c := V.e.autCongr (actOn g⁻¹)
  let σ := c.restrictNormal L
  have ht (x : L) : algebraMap L _ (σ x) = c (algebraMap L _ x) := c.restrictNormal_commutes L x

  obtain ⟨A,ha⟩ := Single.twisted_view σ.toRingEquiv.toRingHom c.toRingEquiv ht
  let a : GK L →* GK L := @FieldView.emb L L _ _ σ.toRingEquiv.toRingHom.toAlgebra A
  refine ⟨⟨σ.restrictScalars ℚ,c.toRingEquiv,ht,a,ha⟩,⟨σ,rfl⟩,?_⟩
  intro b
  change V.emb (a b) = g * V.emb b * g⁻¹
  have hc (x) : c.toRingEquiv (V.e x) = V.e (actOn g⁻¹ x) :=
    congrArg (fun z => V.e (actOn g⁻¹ z)) (V.e.symm_apply_apply x)
  have hconj : g⁻¹ * V.emb (a b) = V.emb b * g⁻¹ := by
    apply AlgEquiv.ext
    intro x
    change actOn g⁻¹ (actOn (V.emb (a b)) x) = actOn (V.emb b) (actOn g⁻¹ x)
    apply V.e.injective
    rw [← hc,V.compat,ha,hc,V.compat]
  simpa only [← mul_assoc,mul_inv_cancel,one_mul] using congrArg (g * ·) hconj


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBChart
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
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
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open NumberField ConjugateArtin FiniteUnits
open SinglePlace.BaseChange.Conjugation
variable {s : K ≃ₐ[ℚ] K} {v w : Place K}

lemma shift_chart (m : Motion K) (h : ConjugateArtin.Over m.s v w)
    {l : RootIdeal K} (C : Chart v l) :
    letI := (fieldShift h).toRingHom.toAlgebra
    ∀ J : FieldView (FractionRing (O v)) (FractionRing (O w)),
      ∃ (l' : RootIdeal K) (D : Chart w l'), ∀ τ : LocalGroup (O w), m.act (D.ρ τ) = C.ρ (J.emb τ) := by
  letI := (fieldShift h).toRingHom.toAlgebra
  intro J
  let i : AlgebraicClosure K →+* Ω w :=
    J.e.toRingHom.comp (C.i.comp m.c.symm.toRingHom)
  have hi (x : AlgebraicClosure K) : i (m.c x) = J.e (C.i x) := by
    change J.e (C.i (m.c.symm (m.c x))) = _
    rw [m.c.symm_apply_apply]
  have he (x : K) : i (algebraMap K _ x) = ground w x := by
    obtain ⟨x,rfl⟩ := m.s.surjective x
    rw [m.base,hi,C.onK]
    change J.e (algebraMap (FractionRing (O v)) _ (PlaceRing.atField v x)) =
      algebraMap (FractionRing (O w)) _ (PlaceRing.atField w (m.s x))
    rw [J.e.commutes,← shift_global h]
    rfl
  let D : Chart w (AlgebraicUnits.prime i) := ⟨i,he,fun _ => Iff.rfl⟩
  refine ⟨_,D,?_⟩
  intro τ
  apply AlgEquiv.ext
  intro x
  apply m.c.injective
  rw [m.equiv]
  apply i.injective
  have hd (z : AlgebraicClosure K) : i (actOn (D.ρ τ) z) = τ (i z) := (D.ρ_apply τ z).symm
  rw [hd,hi,hi,← C.ρ_apply]
  exact (J.compat τ (C.i x)).symm


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBInvariant
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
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
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open NumberField ConjugateArtin FiniteUnits
open SinglePlace.BaseChange.Conjugation
variable {s : K ≃ₐ[ℚ] K} {v w : Place K}

lemma shift_surj (h : ConjugateArtin.Over s v w) : Function.Surjective (shift h) := by
  intro y
  exact ⟨Units.map (fieldShift h).symm.toMonoidHom y,
    Units.ext ((fieldShift h).apply_symm_apply y.val)⟩

lemma projected_at {l : RootIdeal K} (C : Chart v l) {x : (panel v).Fˣ}
    {τ : LocalGroup (O v)} (hτ : projection _ τ = (P.localMap (O v)).art x) :
    projection (GK K) (C.ρ τ) = P.contribution v x :=
  (C.projected (chart v).2 τ).trans
    (congrArg (mapAb (chart v).2.ρ (chart v).2.cont) hτ)

lemma move_pair (N : P.FiniteNorm) (m : Motion K) (w : Place K) (y : (panel w).Fˣ) :
    ∃ (v : Place K) (x : (panel v).Fˣ) (a : GK K),
      conjugateClass m.s (placeClass v x) = placeClass w y ∧
      projection _ a = P.contribution w y ∧ projection _ (m.act a) = P.contribution v x := by
  let v := source m.s w
  let h := source_over m.s w
  letI := (fieldShift h).toRingHom.toAlgebra
  obtain ⟨x,rfl⟩ := shift_surj h y
  obtain ⟨J⟩ := localView (fieldShift h)
  obtain ⟨l',D,hD⟩ := shift_chart m h (chart v).2 J
  obtain ⟨τ,hτ⟩ := Global.projection_onto _ ((P.localMap (O w)).art (shift h x))
  refine ⟨v,x,D.ρ τ,conjugate_place h x,projected_at D hτ,?_⟩
  rw [hD]
  exact projected_at (chart v).2 (norm_test N h J x τ hτ)

variable {H : Type u} [CommGroup H] {r : classes L →* H} {q : GK L →* H}

lemma Matches.invariant [IsGalois K L] (N : P.FiniteNorm) (S : Symbols P L) (V : FieldView K L)
    (hq : IsLocallyConstant q) (hm : Matches P r q)
    (hr : ∀ (s : L ≃ₐ[K] L) (x : classes L), r (conjugateClass (s.restrictScalars ℚ) x) = r x) :
    FixedBy V q := by
  intro g a
  obtain ⟨m,⟨s,hs⟩,ha⟩ := motion_of V g
  have he : q.comp m.act = q := by
    refine S.agree (hq.comp_continuous m.continuous) hq ?_
    intro w y
    obtain ⟨v,x,b,h,hb,hb'⟩ := move_pair N m w y
    refine ⟨b,hb,?_⟩
    rw [MonoidHom.comp_apply,← hm v x (m.act b) hb',← hm w y b hb,← h,hs,hr]
  exact ⟨_,ha a,DFunLike.congr_fun he a⟩


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBDescend
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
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
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


/-- Every smooth finite quotient of exponent dividing n comes from a class norm. -/
def Realizes (K : Type u) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∀ {H : Type u} [CommGroup H] [Finite H] (r : classes K →* H),
    IsLocallyConstant r → (∀ a, r a ^ n = 1) → NormGroup r.ker

variable {n : ℕ}

theorem descend [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (N : P.FiniteNorm) (S : Symbols P K) (T : Symbols P L) (h : Realizes L n) :
    Realizes K n := by
  intro H _ _ r hr hn
  let θ := r.comp (normClass K L)
  have ht : IsLocallyConstant θ := hr.comp_continuous normClass_continuous
  obtain ⟨M,f,b,a,i,hc,hk⟩ := h θ ht (fun x => hn _)
  let Y := FieldView.choose L M
  let V := FieldView.choose K L
  letI : CommGroup (M ≃ₐ[L] M) := { (inferInstance : Group (M ≃ₐ[L] M)) with mul_comm := hc }
  obtain ⟨A,hA,hB⟩ := T M Y hc
  have hm : Matches P A (Step.restriction Y) := hA.compatible
  have hfix : FixedBy V (Step.restriction Y) := by
    apply hm.invariant N T V (restrict_locally Y)
    intro s x
    apply div_eq_one.mp
    rw [← map_div,← MonoidHom.mem_ker,hB,← hk,MonoidHom.mem_ker,map_div,div_eq_one]
    exact congrArg r (norm_invariant s x)
  letI : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hG,hAb⟩ := abelianTower V Y (Step.kernel Y).symm hfix
  refine S.sharpen (hr.isOpen_fiber 1) M hAb ?_
  rw [← normClass_range]
  rintro _ ⟨x,rfl⟩
  rw [← normClass_tower (L:=L)]
  change normClass L M x ∈ θ.ker
  rw [hk,← normClass_range]
  exact ⟨x,rfl⟩


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBLaw
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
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
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


def AllSymbols (P : LocalSymbols.{u}) : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], Symbols P K

def KummerBase.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K] (n : ℕ), 0 < n → 4 ∣ n →
    ∀ z : K, IsPrimitiveRoot z n → Realizes K n

lemma quotient_finite {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) [D.FiniteIndex] (h : IsClosed (D : Set G)) :
    ∃ (H : Type u) (_ : CommGroup H) (_ : Finite H) (r : G →* H),
      IsLocallyConstant r ∧ r.ker = D := by
  have ho := D.isOpen_of_isClosed_of_finiteIndex h
  haveI : Finite (G ⧸ D) := Subgroup.finite_quotient_of_finiteIndex
  exact ⟨G ⧸ D,inferInstance,inferInstance,QuotientGroup.mk' D,
    smoothQuotient D ho id,QuotientGroup.ker_mk' D⟩

lemma Symbols.law (S : Symbols P K) (h : ∀ n : ℕ, 0 < n → 4 ∣ n → Realizes K n) :
    ClassNormLaw P K where
  symbol L _ _ _ _ hc := by
    let Z := FieldView.choose K L
    obtain ⟨r,hr,hk⟩ := S L Z hc
    refine ⟨Z,?_⟩
    rw [← hk]
    refine ⟨hr.smooth.isOpen_fiber 1,QuotientGroup.quotientKerEquivOfSurjective r hr.onto,?_⟩
    intro v x
    obtain ⟨a,ha⟩ := Global.projection_onto K (P.contribution v x)
    exact ⟨a,ha,hr.compatible v x a ha⟩
  existence D hi hc := by
    obtain ⟨H,g,f,r,hr,he⟩ := quotient_finite (G:=classes K) D hc
    rw [← he]
    refine h (4 * Nat.card H) (Nat.mul_pos (by decide) Nat.card_pos) (dvd_mul_right _ _) r hr ?_
    intro a
    rw [Nat.mul_comm,pow_mul,pow_card_eq_one',one_pow]

theorem ClassNormLaw.symbols (S : ClassNormLaw P K) : Symbols P K := by
  intro L _ _ _ _ Z hc
  obtain ⟨r,hr,hk⟩ := S.quotients.artin Z hc
  refine ⟨r,hr,?_⟩
  ext x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal K).range x
  exact (hk a).trans (classNorm_iff a).symm


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBCharacterField
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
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
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


lemma with_cyclic {C : Type} [CommGroup C] [IsCyclic C] (p : GK K →* C)
    (hp : IsLocallyConstant p) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L) (_ : IsCyclic (L ≃ₐ[K] L)) (V : FieldView K L),
      V.emb.range = p.ker := by
  obtain ⟨Y⟩ := realization (H:=p.ker) (hp.isOpen_fiber 1)
  have hn : Y.view.emb.range.Normal := by rw [Y.image]; infer_instance
  rw [Y.view.range_eq] at hn
  haveI := (InfiniteGalois.normal_iff_isGalois Y.view.subfield.fieldRange).mp hn
  let e : Y.E ≃ₐ[K] Y.view.subfield.fieldRange := AlgEquiv.ofInjectiveField Y.view.subfield
  letI := IsGalois.of_algEquiv e.symm
  let r := Step.restriction Y.view
  have hk : r.ker = p.ker := (Step.kernel Y.view).trans Y.image
  let f := MonoidHom.liftOfSurjective (G₃:=C) r (Step.onto Y.view)
  let g := f ⟨p,hk.le⟩
  have hg : g.comp r = p := congrArg Subtype.val (f.symm_apply_apply ⟨p,hk.le⟩)
  have hi : Function.Injective g := by
    apply g.ker_eq_bot_iff.mp
    apply bot_unique
    intro a ha
    obtain ⟨x,rfl⟩ := Step.onto Y.view a
    have hx : x ∈ p.ker := by rw [← hg]; exact ha
    rw [← hk] at hx
    exact (show r x = 1 from hx)
  exact ⟨Y.E,inferInstance,inferInstance,inferInstance,inferInstance,
    isCyclic_of_injective g hi,Y.view,Y.image⟩


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
