import CoreBatch00312
import CoreBatch00425
import BUFM.UnipotentExhaustion
import BUFM.InertiaTransition
import CoreBatch00496
import BUFM.CompletedPairs
import BUFM.AdicLimit
import Mathlib.RingTheory.AdicCompletion.Algebra


-- Positive.InductionOfAnInjectiveIntertwinerOfParabolicRepresentations
section


/-! # Induction of an injective map preserves smoothness and equivariance -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W} 

variable (f : V →ₗ[F] W) (he : ∀ p : P, ∀ x, f (ρ p x) = τ p (f x))

def injectSections (he : ∀ p : P, ∀ x, f (ρ p x) = τ p (f x)) :
    smoothVectors ρ →ₗ[F] smoothVectors τ where
  toFun y := ⟨fun g ↦ f (y.val g),by
    intro p g
    dsimp only
    rw [y.prop.1,he],by
    filter_upwards [y.prop.2] with t ht using fun g ↦ congrArg f (ht g)⟩
  map_add' x y := Subtype.ext (funext fun g ↦ map_add f (x.val g) (y.val g))
  map_smul' a x := Subtype.ext (funext fun g ↦ map_smul f a (x.val g))

include he
omit [IsTopologicalGroup G] in
theorem injectSections_injective (hf : Function.Injective f) :
    Function.Injective (injectSections f he) :=
  fun _ _ h ↦ Subtype.ext (funext fun g ↦ hf (congrFun (congrArg Subtype.val h) g))

theorem injectSections_equivariant (g : G) (x : smoothVectors ρ) :
    injectSections f he (translate ρ g x) = translate τ g (injectSections f he x) := rfl

end BUFM.Jacquet.Parabolic

end
end


-- Positive.MappingASubquotientIntoALargerAmbientRepresentation
section


/-! # Transporting a subquotient under an equivariant injection -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W} 

variable {Y : Type u} [AddCommGroup Y] [Module F Y]

def appears (a : G →* End F V) (r : G →* End F Y) : Prop :=
  ∃ (U : Submodule F V) (h : Preserved a U) (p : U →ₗ[F] Y),
    Function.Surjective p ∧ ∀ g x, p (h.subaction g x) = r g (p x)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem appears.inject {a : G →* End F V} {b : G →* End F W} {r : G →* End F Y}
    (h : appears a r) (f : V →ₗ[F] W) (hf : Function.Injective f)
    (he : ∀ g x, f (a g x) = b g (f x)) : appears b r := by
  obtain ⟨U,hU,p,hp,ht⟩ := h
  obtain ⟨Z,hZ,q,hq,hu⟩ := DiagonalLevi.subquotient_of_injection (a:=hU.subaction)
    (b:=b) (f.comp U.subtype) (hf.comp Subtype.val_injective)
    (fun g x ↦ he g x.val)
  refine ⟨Z,hZ,p.comp q,hp.comp hq,?_⟩
  intro g x
  rw [LinearMap.comp_apply,hu,ht]
  rfl

end BUFM.Jacquet.Parabolic

end
end


-- Positive.MappingAConstituentThroughParabolicInduction
section



/-! # Preserving a subquotient when the inducing module embeds into a larger one -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W} 

variable {Y : Type u} [AddCommGroup Y] [Module F Y]

theorem appears.induce {r : G →* End F Y} (h : appears (translate ρ) r)
    (f : V →ₗ[F] W) (hf : Function.Injective f)
    (he : ∀ p : P, ∀ x, f (ρ p x) = τ p (f x)) : appears (translate τ) r :=
  h.inject (injectSections f he) (injectSections_injective f he hf)
    (injectSections_equivariant f he)

end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheEntryConditionsForTheUnipotentRadicalOfAStandardParabolic
section


/-! # The upper unipotent radical in standard coordinates -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

variable (d : Blocks ι D)

theorem block_identity (g : d.group P) (i : I) :
    d.project P i g = 1 ↔ ∀ x y, g.val.val (d.row i x) (d.row i y) = if x = y then 1 else 0 := by
  rw [Units.ext_iff]
  change (g.val.val.submatrix (d.row i) (d.row i)) = (1 : Matrix (D i) (D i) P.F) ↔ _
  constructor
  · intro h x y
    exact (congrFun (congrFun h x) y).trans Matrix.one_apply
  · intro h
    ext x y
    exact (h x y).trans Matrix.one_apply.symm

theorem entry_rule (g : GL ι P.F) :
    g ∈ d.unipotentPart P ↔
      (∀ a b, d.tag b ≤ d.tag a → b ≠ a → g.val a b = 0) ∧ ∀ a, g.val a a = 1 := by
  rw [d.mem_unipotentPart]
  constructor
  · rintro ⟨hg,hn⟩
    have he i := (d.block_identity ⟨g,hg⟩ i).mp (hn i)
    constructor
    · intro a b hba h
      rcases lt_or_eq_of_le hba with hlt|heq
      · exact hg hlt
      let i := d.tag a
      obtain ⟨x,hx⟩ := d.exists_row (show d.tag a = i from rfl)
      obtain ⟨y,hy⟩ := d.exists_row (show d.tag b = i from heq)
      have hxy : x ≠ y := fun e ↦ h (hy.symm.trans ((congrArg (d.row i) e.symm).trans hx))
      rw [← hx,← hy,he i,if_neg hxy]
    · intro a
      obtain ⟨x,hx⟩ := d.exists_row (show d.tag a = d.tag a from rfl)
      simpa only [hx,if_pos rfl] using he _ x x
  · rintro ⟨h,h₁⟩
    have hg : g ∈ d.group P := by
      intro a b hb
      exact h a b hb.le (fun e ↦ hb.ne (congrArg d.tag e))
    refine ⟨hg,fun i ↦ (d.block_identity ⟨g,hg⟩ i).mpr ?_⟩
    intro x y
    by_cases hxy : x = y
    · subst y
      rw [if_pos rfl]
      exact h₁ _
    rw [if_neg hxy]
    exact h _ _ (by simp) (fun e ↦ hxy ((d.row i).injective e.symm))

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.ADecompositionOfASingleCoordinateHasOnlyOneNonemptyBlock
section


/-! # A partition of a single coordinate has exactly one block of size one -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

variable (d : Blocks ι D) [Subsingleton ι]
include d

omit [Fintype ι] [Fintype I] [∀ i, Fintype (D i)] [∀ i, LinearOrder (D i)] in
theorem one_block [∀ i, Nonempty (D i)] : Subsingleton I := by
  constructor
  intro i j
  obtain ⟨a⟩ := (inferInstance : Nonempty (D i))
  obtain ⟨b⟩ := (inferInstance : Nonempty (D j))
  exact (d.tag_row i a).symm.trans ((congrArg d.tag
    (Subsingleton.elim (d.row i a) (d.row j b))).trans (d.tag_row j b))

omit [Fintype ι] [Fintype I] [∀ i, LinearOrder (D i)] in
theorem one_coordinate [∀ i, Nonempty (D i)] (i : I) : Fintype.card (D i) = 1 := by
  haveI : Subsingleton (D i) := (d.row i).injective.subsingleton
  letI : Unique (D i) := uniqueOfSubsingleton (Classical.arbitrary _)
  exact Fintype.card_unique

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.CentralElementsOnTheSmoothInductionOfAParabolicModule
section


/-! # A central element acts by the same scalar before and after smooth induction -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


theorem central_on_induction (z : P) (a : F) (hz : ∀ y : G, Commute z.val y)
    (ha : ∀ x, ρ z x = a • x) (f : smoothVectors ρ) :
    translate ρ z.val f = a • f := by
  apply Subtype.ext
  apply funext
  intro y
  change f.val (y*z.val) = a • f.val y
  rw [← (hz y).eq,f.prop.1 z y,ha]

end BUFM.Jacquet.Parabolic

end
end


-- Positive.CountingTheFibreOfABlockInAnyOrderedListing
section


/-! # Counting a Levi block independently of the label order -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

variable (d : Blocks ι D)

omit [Fintype I] [Fintype ι] [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)] in
theorem rows_count {n : ℕ} (e : I ≃o Fin n) (j : Fin n) :
    Nat.card {a : ι // e (d.tag a) = j} = Nat.card (D (e.symm j)) := by
  let f : D (e.symm j) → {a : ι // e (d.tag a) = j} :=
    fun x ↦ ⟨d.row _ x,by simp⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h ↦ (d.row _).injective (congrArg Subtype.val h)
    · rintro ⟨a,ha⟩
      obtain ⟨x,hx⟩ := d.exists_row ((e.apply_eq_iff_eq_symm_apply _ _).mp ha)
      exact ⟨x,Subtype.ext hx⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.EvaluatingIntoTheInducingSpaceGivesNonzeroCoinvariants
section



/-! # Evaluation and nonvanishing of coinvariants for a map into smooth induction -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {r : G →* Module.End F W}

theorem survives_by_evaluation (hB : B ≤ P)
    (hk : ∀ b : B, ρ (⟨b.val,hB b.prop⟩ : P) = 1)
    (f : W →ₗ[F] smoothVectors ρ) (hf : f ≠ 0)
    (he : ∀ g x, f (r g x) = translate ρ g (f x)) :
    Nontrivial (W ⧸ coinvKer r B) := by
  let L : W →ₗ[F] V := {
    toFun := fun x ↦ (f x).val 1
    map_add' := by intro x y; rw [map_add]; rfl
    map_smul' := by intro a x; rw [map_smul]; rfl }
  have hx (g : G) (x : W) : L (r g x) = (f x).val g := by
    change (f (r g x)).val 1 = _
    rw [he]
    change (f x).val (1*g) = _
    rw [one_mul]
  have hl : coinvKer r B ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,x,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero]
    change L (r b.val x) = _
    rw [hx,eval_rule (f x) (⟨b.val,hB b.prop⟩ : P),hk]
    rfl
  rw [← not_subsingleton_iff_nontrivial]
  intro ht
  apply hf
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply funext
  intro g
  have hm : r g x ∈ coinvKer r B :=
    (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
  exact (hx g x).symm.trans (hl hm)

end BUFM.Jacquet.Parabolic

end
end


-- Positive.DensityOfPowersModuloTheWildSubgroupOnInertia
section


/-! # Powers modulo the kernel are dense in the entire inertia subgroup -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Primes Topology Filter
open scoped Classical
universe u v w
set_option maxHeartbeats 2300000

namespace CyclicInertia
variable {I G B : Type u} [Group I] [Group G] [Group B] {L : Type v} [Group L]
    {i : I →* G} {β : G →* B} {τ : I}

variable [TopologicalSpace I] [IsTopologicalGroup I] [CompactSpace I]
    [TopologicalSpace G] [T2Space G] [TopologicalSpace B]

theorem dense (hi : Continuous i) (he : Function.Injective i)
    (ho : IsQuotientMap β) (hk : β.ker ≤ i.range)
    (ht : ∀ x, β (i x) ∈ closure (Subgroup.zpowers (β (i τ)) : Set B)) :
    Dense (↑((Subgroup.zpowers (β (i τ))).comap (β.comp i)) : Set I) := by
  let D := (Subgroup.zpowers (β (i τ))).comap (β.comp i)
  let U := D.topologicalClosure.map i
  have hc : IsClosed (U : Set G) :=
    (D.isClosed_topologicalClosure.isCompact.image hi).isClosed
  have hK : β.ker ≤ U.comap (MonoidHom.id G) := by
    intro x hx
    obtain ⟨y,hy⟩ := hk hx
    refine ⟨y,D.le_topologicalClosure ?_,hy⟩
    change β (i y) ∈ Subgroup.zpowers _
    rw [hy,MonoidHom.mem_ker.mp hx]
    exact Subgroup.one_mem _
  have hτ : MonoidHom.id G (i τ) ∈ U :=
    ⟨τ,D.le_topologicalClosure (Subgroup.mem_zpowers _),rfl⟩
  intro x
  obtain ⟨y,hy,he'⟩ := tame_mem (τ:=i τ) ho (continuous_id : Continuous (MonoidHom.id G))
    hc hK hτ (ht x)
  exact (he (show i y = i x from he')) ▸ (show y ∈ closure (D : Set I) from hy)

end CyclicInertia
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.FiniteDiscrepancyOnTheInverseImageOfIntegerPowers
section


/-! # The quotient of two representations takes finitely many values above integer powers -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Primes Topology Filter
open scoped Classical
universe u v w
set_option maxHeartbeats 2300000

namespace CyclicInertia
variable {I G B : Type u} [Group I] [Group G] [Group B] {L : Type v} [Group L]
    {i : I →* G} {β : G →* B} {τ : I}

variable (f g : I →* L) {m : ℕ} {u : I →* B}

def difference (x : I) := f x * (g x)⁻¹

theorem period (x y : I) (h : f y = g y) :
    difference f g (x*y) = difference f g x := by
  rw [difference,map_mul,map_mul,mul_inv_rev,h,mul_assoc,← mul_assoc (g y),mul_inv_cancel,
    one_mul]
  rfl

theorem on_powers (hm : 0 < m) (h : f (τ^m) = g (τ^m)) :
    (Set.range fun a : ℤ ↦ difference f g (τ^a)).Finite := by
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  apply ((Set.finite_Ico (0:ℤ) m).image (fun a ↦ difference f g (τ^a))).subset
  rintro _ ⟨a,rfl⟩
  refine ⟨a%m,⟨Int.emod_nonneg a hm'.ne',Int.emod_lt_of_pos a hm'⟩,?_⟩
  have he : f ((τ^m)^(a/(m:ℤ))) = g ((τ^m)^(a/(m:ℤ))) := by rw [map_zpow,map_zpow,h]
  have hp := period f g (τ^(a%(m:ℤ))) _ he
  rw [← zpow_natCast τ m,← zpow_mul,← zpow_add,Int.emod_add_ediv] at hp
  exact hp.symm

theorem finitely_many (hm : 0 < m) (h : f (τ^m) = g (τ^m))
    (hk : (u.ker.map f : Set L).Finite) (ht : u.ker ≤ g.ker) :
    (difference f g '' (↑((Subgroup.zpowers (u τ)).comap u) : Set I)).Finite := by
  apply (hk.image2 (· * ·) (on_powers f g hm h)).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := Subgroup.mem_zpowers_iff.mp (show u x ∈ Subgroup.zpowers (u τ) from hx)
  let y := x * (τ^a)⁻¹
  have hy : y ∈ u.ker := by rw [MonoidHom.mem_ker]; dsimp [y]; rw [map_mul,map_inv,map_zpow,ha,mul_inv_cancel]
  have he : g y = 1 := ht hy
  refine ⟨f y,⟨y,hy,rfl⟩,difference f g (τ^a),⟨a,rfl⟩,?_⟩
  have hr : y * τ ^ a = x := inv_mul_cancel_right _ _
  calc
    _ = difference f g (y*τ^a) := by
      change f y * difference f g (τ^a) = _
      rw [difference,difference,map_mul f y,map_mul g y,he,one_mul,mul_assoc]
    _ = _ := by rw [hr]

end CyclicInertia
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.OpennessOfAgreementFromOneTamePowerAndClosedFibres
section


/-! # An open subgroup of agreement from the power of the generator and finite wild inertia -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Primes Topology Filter
open scoped Classical
universe u v w
set_option maxHeartbeats 2300000

namespace CyclicInertia
variable {I G B : Type u} [Group I] [Group G] [Group B] {L : Type v} [Group L]
    {i : I →* G} {β : G →* B} {τ : I}

variable [TopologicalSpace I] {f g : I →* L} {m : ℕ} {u : I →* B}

omit [Group I] in
theorem open_fibre {α : Type v} {d : I → α} {S : Set I} (hd : Dense S)
    (hf : (d '' S).Finite) (hc : ∀ a, IsClosed (d ⁻¹' {a})) (a : α) : IsOpen (d ⁻¹' {a}) := by
  have he : IsClosed (⋃ b ∈ d '' S, d ⁻¹' {b}) :=
    hf.isClosed_biUnion (fun b _ ↦ hc b)
  have hsub : S ⊆ ⋃ b ∈ d '' S, d ⁻¹' {b} := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨d x,Set.mem_image_of_mem d hx,rfl⟩
  have hU : (d ⁻¹' {a})ᶜ = ⋃ b ∈ (d '' S) \ {a}, d ⁻¹' {b} := by
    ext x
    obtain ⟨b,hb,hx⟩ := Set.mem_iUnion₂.mp (closure_minimal hsub he (hd x))
    change d x = b at hx
    subst b
    simp
    exact fun _ ↦ hb
  rw [← isClosed_compl_iff,hU]
  exact hf.diff.isClosed_biUnion fun b _ ↦ hc b

theorem agree (hm : 0 < m) (h : f (τ^m) = g (τ^m))
    (hd : Dense (↑((Subgroup.zpowers (u τ)).comap u) : Set I))
    (hk : (u.ker.map f : Set L).Finite) (ht : u.ker ≤ g.ker)
    (hc : ∀ b, IsClosed {x | f x = b * g x}) :
    IsOpen (f.eqLocus g : Set I) := by
  have hf (b : L) : IsClosed (difference f g ⁻¹' {b}) := by
    have he : difference f g ⁻¹' {b} = {x | f x = b * g x} := by
      ext x
      exact mul_inv_eq_iff_eq_mul
    rw [he]
    exact hc b
  have he : (f.eqLocus g : Set I) = difference f g ⁻¹' {1} := by
    ext x
    exact mul_inv_eq_one.symm
  rw [he]
  exact open_fibre hd (finitely_many f g hm h hk ht) hf _

end CyclicInertia
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.AllRationalEigenvectorsFromTheTwoEndsAndTheGradedMaps
section


/-! # The two endpoints and the graded maps give the rational eigenbasis -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

theorem frameFromGrades [Fintype H] [CharZero E] (T : Comparison a (action b w) (RingHom.id E))
    (n : ℕ) (hl : T.fil 0 = ⊤) (hu : T.fil n = ⊥) (hw : ∀ i, 0 ≤ w i ∧ w i < (n:ℤ)) :
    ∃ Y : Eigenframe a (RingHom.id E) b, ∀ j, Graded.slice Y.L w j = T.fil j := by
  let e := Fintype.equivOfCardEq (sizeFromGrades T n hl hu hw)
  have h : IsUnit (Fintype.card H : E) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  refine T.splitting (standard b w) ((1 : Matrix I I E).submatrix e (Equiv.refl I))
    ((1 : Matrix I I E).submatrix (Equiv.refl I) e) ?_ h.val_inv_mul
  rw [submatrix_mul_equiv,Matrix.one_mul,submatrix_one_equiv]

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.CongruencesForEvaluationOnAnArbitraryAdicCompletion
section




/-! # Compatibility of evaluations and reductions over arbitrary rings -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open AdicCompletion IsLocalRing Patch Filter
universe u
set_option maxHeartbeats 1200000

variable {B R : Type u} [CommRing B] [CommRing R] {J : Ideal B} {M : Ideal R}
    {f : B →+* R} {g : AdicCompletion J B →+* R}

theorem earlier {i j : ℕ} (h : i ≤ j) (x : AdicCompletion J B) (a : B)
    (ha : evalₐ J j x = Ideal.Quotient.mk (J^j) a) :
    evalₐ J i x = Ideal.Quotient.mk (J^i) a := by
  obtain ⟨s,rfl⟩ := mk_surjective J B x
  rw [evalₐ_mk] at ha ⊢
  exact (AdicCompletion.Ideal.mk_eq_mk J h s).symm.trans
    (Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right h (Ideal.Quotient.eq.mp ha)))

theorem maps_equal (hf : J ≤ Ideal.comap f M) {n : ℕ} {a b : B}
    (h : Ideal.Quotient.mk (J^n) a = Ideal.Quotient.mk (J^n) b) :
    Ideal.Quotient.mk (M^n) (f a) = Ideal.Quotient.mk (M^n) (f b) := by
  have hs := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hf) n
  rw [← Ideal.map_pow] at hs
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  exact hs (Ideal.mem_map_of_mem f (Ideal.Quotient.eq.mp h))

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.TheValueOfAContinuousExtensionAtEveryFiniteLevel
section


/-! # Constructing the image of a completed element from compatible residues -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open AdicCompletion IsLocalRing Patch Filter
universe u
set_option maxHeartbeats 1200000

variable {B R : Type u} [CommRing B] [CommRing R] {J : Ideal B} {M : Ideal R}
    {f : B →+* R} {g : AdicCompletion J B →+* R}

def level (hf : J ≤ Ideal.comap f M) (n : ℕ) : AdicCompletion J B →+* R ⧸ M^n :=
  (Ideal.Quotient.lift (J^n) ((Ideal.Quotient.mk (M^n)).comp f) (by
    intro a ha
    have e := maps_equal hf (Ideal.Quotient.eq.mpr
      (show a - 0 ∈ J^n by simpa using ha))
    rw [_root_.map_zero, _root_.map_zero] at e
    exact e)).comp (evalₐ J n).toRingHom

theorem level_eq (hf : J ≤ Ideal.comap f M) {n : ℕ} {x : AdicCompletion J B} {a : B}
    (ha : evalₐ J n x = Ideal.Quotient.mk (J^n) a) :
    level hf n x = Ideal.Quotient.mk (M^n) (f a) := by
  rw [level, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ha]
  rfl

theorem value [IsPrecomplete M R] (hf : J ≤ Ideal.comap f M) (x : AdicCompletion J B) :
    ∃ y : R, ∀ n, Ideal.Quotient.mk (M^n) y = level hf n x := by
  choose a ha using fun n ↦ Ideal.Quotient.mk_surjective (evalₐ J n x)
  obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I := M) (f ∘ a) (by
    intro i j hij
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
    exact maps_equal hf ((ha i).trans (earlier hij x _ (ha j).symm)))
  refine ⟨y,fun n ↦ ?_⟩
  have e := hy n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq] at e
  exact e.symm.trans (level_eq hf (ha n).symm).symm

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.UniquenessAndExistenceOfTheMapFromAnAdicCompletion
section


/-! # Existence and uniqueness with prescribed reductions -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open AdicCompletion IsLocalRing Patch Filter
universe u
set_option maxHeartbeats 1200000

variable {B R : Type u} [CommRing B] [CommRing R] {J : Ideal B} {M : Ideal R}
    {f : B →+* R} {g : AdicCompletion J B →+* R}

def Extends (M : Ideal R) (f : B →+* R) (g : AdicCompletion J B →+* R) : Prop :=
  ∀ (n : ℕ) x (a : B), evalₐ J n x = Ideal.Quotient.mk (J^n) a →
    Ideal.Quotient.mk (M^n) (g x) = Ideal.Quotient.mk (M^n) (f a)

theorem Extends.unique [IsHausdorff M R] (h : Extends M f g)
    {l : AdicCompletion J B →+* R} (h' : Extends M f l) : g = l := by
  refine RingHom.ext fun x ↦ eq_of_precisions M fun n ↦ ?_
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ J n x)
  exact (h n x a ha.symm).trans (h' n x a ha.symm).symm

theorem Extends.base [IsHausdorff M R] (h : Extends M f g) (a : B) :
    g (algebraMap B _ a) = f a :=
  eq_of_precisions M fun n ↦ h n _ a rfl

theorem extension [IsAdicComplete M R] (hf : J ≤ Ideal.comap f M) :
    ∃! l : AdicCompletion J B →+* R, Extends M f l := by
  choose b hb using value hf
  let l : AdicCompletion J B →+* R := {
    toFun := b
    map_one' := eq_of_precisions M fun n ↦ by rw [hb,map_one,map_one]
    map_zero' := eq_of_precisions M fun n ↦ by rw [hb,_root_.map_zero,_root_.map_zero]
    map_add' x y := eq_of_precisions M fun n ↦ by rw [_root_.map_add,hb,hb,hb,_root_.map_add]
    map_mul' x y := eq_of_precisions M fun n ↦ by rw [map_mul,hb,hb,hb,map_mul] }
  have he : Extends M f l := fun n x a h ↦ (hb x n).trans (level_eq hf h)
  exact ⟨l,he,fun _ e ↦ Extends.unique e he⟩

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.CompactnessForAdicCompletionsWithoutNoetherianityOfTheTensor
section


/-! # A simultaneous limit at all tensor precisions -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open AdicCompletion IsLocalRing Patch Filter
universe u
set_option maxHeartbeats 1200000

variable {B R : Type u} [CommRing B] [CommRing R] {J : Ideal B} {M : Ideal R}
    {f : B →+* R} {g : AdicCompletion J B →+* R}

theorem compact [Finite (B ⧸ J)] (hj : J.FG) (x : ℕ → AdicCompletion J B) :
    ∃ y : AdicCompletion J B, ∀ n : ℕ, ∀ᶠ t in track,
      evalₐ J n (x t) = evalₐ J n y := by
  have hs (n : ℕ) : ∃ a : B, ∀ᶠ t in track,
      evalₐ J n (x t) = Ideal.Quotient.mk (J^n) a := by
    haveI := Ideal.finite_quotient_pow hj n
    obtain ⟨q,hq⟩ := eventually_fixed (fun t ↦ evalₐ J n (x t))
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨b,hq⟩
  choose a ha using hs
  have hc : a ∈ AdicCauchySequence.submodule J B := by
    intro i j hij
    obtain ⟨t,hi,hj'⟩ := ((ha i).and (ha j)).exists
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
    exact hi.symm.trans (earlier hij _ _ hj')
  exact ⟨mk J B ⟨a,hc⟩,fun n ↦ (ha n).mono fun _ ht ↦
    ht.trans (evalₐ_mk J n ⟨a,hc⟩).symm⟩

end BUFM.PositiveBG.Deformation.LocalTensor

end
end
