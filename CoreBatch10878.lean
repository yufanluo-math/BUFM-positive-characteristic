import Lean
import Verify
import CoreBatch10877


-- FiniteLocalNorms
section





/-!
# From finite local reciprocity to compatible absolute symbols

Compatible maps to the finite abelian quotients determine an element
of the profinite group by compactness. The image of the units and the
normalization are recovered on all finite tests. The finite norm law
implies the full norm diagram and all of the single-field tests.
-/

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
namespace FiniteComparison
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 520000
variable {G Y : Type u} [Group G] [TopologicalSpace G] [CommGroup Y] [TopologicalSpace Y]

/-- Tests need not be onto. Each factors through its finite image. -/
structure Test (G : Type u) [Group G] [TopologicalSpace G] where
  H : Type u
  [comm : CommGroup H]
  [finite : Finite H]
  χ : G →* H
  locally : IsLocallyConstant χ

attribute [instance] Test.comm Test.finite

namespace Test
def prod (a b : Test G) : Test G where
  H := a.H × b.H
  χ := a.χ.prod b.χ
  locally := a.locally.prodMk b.locally

def trivial (G : Type u) [Group G] [TopologicalSpace G] : Test G where
  H := PUnit.{u+1}
  χ := 1
  locally := (IsLocallyConstant.iff_eventually_eq _).mpr (fun _ ↦ Filter.Eventually.of_forall (fun _ ↦ rfl))
end Test

/-- The finite evaluations commute with maps of the target. -/
def Coherent (a : (t : Test G) → t.H) : Prop :=
  ∀ (q t : Test G) (f : q.H →* t.H), f.comp q.χ = t.χ → f (a q) = a t

theorem evaluated (x : G) : Coherent (fun t : Test G ↦ t.χ x) :=
  fun _ _ _ h ↦ DFunLike.congr_fun h x

theorem Coherent.equal {a b : (t : Test G) → t.H} (ha : Coherent a) (hb : Coherent b)
    (q t : Test G) (h : a (q.prod t) = b (q.prod t)) : a q = b q ∧ a t = b t := by
  have hf := ha (q.prod t) q (MonoidHom.fst q.H t.H) rfl
  have hg := hb (q.prod t) q (MonoidHom.fst q.H t.H) rfl
  have hi := ha (q.prod t) t (MonoidHom.snd q.H t.H) rfl
  have hj := hb (q.prod t) t (MonoidHom.snd q.H t.H) rfl
  exact ⟨hf.symm.trans ((congrArg _ h).trans hg),hi.symm.trans ((congrArg _ h).trans hj)⟩

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
namespace FiniteComparison
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 520000
variable {G Y : Type u} [Group G] [TopologicalSpace G] [CommGroup Y] [TopologicalSpace Y]

theorem joint {X : Type v} [TopologicalSpace X] {C : Set X} (hc : IsCompact C)
    (ht : IsClosed C) (v : X → (q : Test G) → q.H) (hv : ∀ x, Coherent (v x))
    (hl : ∀ q, IsLocallyConstant (fun x ↦ v x q)) (w : (q : Test G) → q.H)
    (hw : Coherent w) (he : ∀ q, ∃ x ∈ C, v x q = w q) :
    ∃ x ∈ C, ∀ q, v x q = w q := by
  haveI : Nonempty (Test G) := ⟨Test.trivial G⟩
  let F := fun q ↦ C ∩ {x | v x q = w q}
  have hd : Directed (· ⊇ ·) F := by
    intro q t
    exact ⟨q.prod t,fun {x} h ↦ ⟨h.1,((hv x).equal hw q t h.2).1⟩,
      fun {x} h ↦ ⟨h.1,((hv x).equal hw q t h.2).2⟩⟩
  have hn (q) : (F q).Nonempty := by
    obtain ⟨x,hx,h⟩ := he q
    exact ⟨x,hx,h⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hd hn
    (fun q ↦ hc.inter_right ((hl q).isClosed_fiber _))
    (fun q ↦ ht.inter ((hl q).isClosed_fiber _))
  rw [Set.mem_iInter] at hx
  exact ⟨x,(hx (Test.trivial G)).1,fun q ↦ (hx q).2⟩

theorem finite_realize [CompactSpace G] (w : (q : Test G) → q.H)
    (hw : Coherent w) (he : ∀ q, ∃ g, q.χ g = w q) : ∃ g, ∀ q, q.χ g = w q := by
  obtain ⟨g,_,hg⟩ := joint isCompact_univ isClosed_univ (fun (x : G) (q : Test G) ↦ q.χ x)
    evaluated (fun q ↦ q.locally) w hw
    (fun q ↦ (he q).imp (fun _ h ↦ ⟨Set.mem_univ _,h⟩))
  exact ⟨g,hg⟩

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
namespace FiniteComparison
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 520000
variable {G Y : Type u} [Group G] [TopologicalSpace G] [CommGroup Y] [TopologicalSpace Y]

def separating (Y : Type u) [CommGroup Y] [TopologicalSpace Y] :=
  ∀ a b : Y, (∀ q : Test Y, q.χ a = q.χ b) → a = b

theorem continuity [CompactSpace Y] (h : separating Y)
    {X : Type v} [TopologicalSpace X] (f : X → Y)
    (hf : ∀ q : Test Y, IsLocallyConstant (q.χ ∘ f)) : Continuous f := by
  letI : ∀ t : Test Y, TopologicalSpace t.H := fun _ ↦ ⊥
  letI : ∀ t : Test Y, DiscreteTopology t.H := fun _ ↦ ⟨rfl⟩
  let p : Y → (q : Test Y) → q.H := fun y q ↦ q.χ y
  have hp : Continuous p := continuous_pi fun t ↦ t.locally.continuous
  have hi : Function.Injective p := fun a b he ↦ h a b (congrFun he)
  apply (hp.isClosedEmbedding hi).isInducing.continuous_iff.mpr
  exact continuous_pi fun t ↦ (hf t).continuous

structure Values (G X : Type u) [Group G] [TopologicalSpace G] [CommGroup X] where
  atTest : ∀ t : Test G, X →* t.H
  compatible : ∀ x, Coherent (fun t ↦ atTest t x)
  range : ∀ t, (atTest t).range = t.χ.range

variable {X : Type u} [CommGroup X]

theorem Values.assemble [CompactSpace Y] (A : Values Y X) (h : separating Y) :
    ∃ f : X →* Y, ∀ t : Test Y, t.χ.comp f = A.atTest t := by
  have hem (x : X) : ∃ y : Y, ∀ t : Test Y, t.χ y = A.atTest t x := by
    apply finite_realize _ (A.compatible x)
    intro t
    have hh : A.atTest t x ∈ (A.atTest t).range := ⟨x,rfl⟩
    rw [A.range] at hh
    exact hh
  choose f hf using hem
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ },fun t ↦ MonoidHom.ext (fun x ↦ hf x t)⟩
  · apply h
    intro t
    rw [hf,map_one,map_one]
  · intro x y
    apply h
    intro t
    rw [hf,map_mul,map_mul,hf,hf]

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
namespace FiniteComparison
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 520000
variable {G Y : Type u} [Group G] [TopologicalSpace G] [CommGroup Y] [TopologicalSpace Y]

variable {X H U : Type u} [CommGroup X] [CommGroup H] [CommGroup U]

theorem factors {p : X →* Y} (t : Test Y) (χ : X →* H)
    (ha : (t.χ.comp p).range = t.χ.range) (hk : (t.χ.comp p).ker ≤ χ.ker) :
    ∃ f : Y →* H, IsLocallyConstant f ∧ f.comp p = χ := by
  have hx (y : Y) : ∃ x, t.χ (p x) = t.χ y := by
    have h : t.χ y ∈ t.χ.range := ⟨y,rfl⟩
    rw [← ha] at h
    exact h
  choose a h using hx
  have he {x z : X} (u : t.χ (p x) = t.χ (p z)) : χ x = χ z := by
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul]
    apply hk
    change t.χ (p (x * z⁻¹)) = 1
    rw [map_mul,map_inv,map_mul,map_inv,u,mul_inv_cancel]
  let f : Y →* H := {
    toFun y := χ (a y)
    map_one' := by
      rw [← map_one χ]
      exact he (by rw [h,map_one p])
    map_mul' y z := by
      rw [← map_mul]
      exact he (by rw [h,map_mul,map_mul,map_mul,h,h]) }
  refine ⟨f,?_,MonoidHom.ext (fun z ↦ he (h _))⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp t.locally y] with z hz
  exact he ((h z).trans (hz.trans (h y).symm))

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
namespace FiniteComparison
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 520000
variable {G Y : Type u} [Group G] [TopologicalSpace G] [CommGroup Y] [TopologicalSpace Y]

variable {X : Type v} [TopologicalSpace X] {U : Type u} [CommGroup U] [TopologicalSpace U]

theorem compact_image (h : separating Y) {C : Set X} (hc : IsCompact C) (ht : IsClosed C)
    {f : X → Y} (hf : Continuous f) (y : Y) :
    (∃ x ∈ C, f x = y) ↔ ∀ t : Test Y, ∃ x ∈ C, t.χ (f x) = t.χ y := by
  constructor
  · rintro ⟨x,hx,rfl⟩ t
    exact ⟨x,hx,rfl⟩
  · intro he
    obtain ⟨x,hx,hu⟩ := joint hc ht (fun x (t : Test Y) ↦ t.χ (f x))
      (fun x ↦ evaluated (f x)) (fun t ↦ t.locally.comp_continuous hf)
      (fun t : Test Y ↦ t.χ y) (evaluated y) he
    exact ⟨x,hx,h _ _ hu⟩

theorem image_units [CompactSpace U] (h : separating Y) (f : U →* Y) (hf : Continuous f)
    (y : Y) : y ∈ f.range ↔ ∀ t : Test Y, t.χ y ∈ (t.χ.comp f).range := by
  constructor
  · rintro ⟨x,rfl⟩ t
    exact ⟨x,rfl⟩
  · intro he
    obtain ⟨x,_,hx⟩ := (compact_image h isCompact_univ isClosed_univ hf y).mpr
      (fun t ↦ (he t).imp (fun _ hz ↦ ⟨Set.mem_univ _,hz⟩))
    exact ⟨x,hx⟩

theorem in_image [CompactSpace U] (h : separating Y) (f : U →* Y) (hf : Continuous f)
    (y : Y) (he : ∀ t : Test Y, (∀ u, t.χ (f u) = 1) → t.χ y = 1) : y ∈ f.range := by
  apply (image_units h f hf y).mpr
  intro t
  let V := (t.χ.comp f).range
  let r := QuotientGroup.mk' V
  let q : Test Y := { H := t.H ⧸ V, χ := r.comp t.χ, locally := t.locally.comp r }
  apply (QuotientGroup.eq_one_iff _).mp
  exact he q (fun u ↦ (QuotientGroup.eq_one_iff _).mpr (show t.χ (f u) ∈ V from ⟨u,rfl⟩))

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

abbrev Target (R : Type u) [CommRing R] [IsDomain R] :=
  TopologicalAbelianization (LocalGroup R)

section Compact
omit [Finite (ResidueField R)] [CompactSpace R] [T2Space R] [IsTopologicalRing R] [TopologicalSpace R]

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem detects : separating (Target R) := by
  intro y z h
  apply mul_inv_eq_one.mp
  apply LocalSymbols.detect (K:=FractionRing R)
  intro H _ _ a ha
  rw [map_mul,map_inv]
  exact mul_inv_eq_one.mpr (h { H:=H,χ:=a,locally:=ha })

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem target_compact : CompactSpace (Target R) := by
  haveI := compact_galois (K:=FractionRing R)
  exact inferInstanceAs (CompactSpace (GK (FractionRing R) ⧸
    (commutator (GK (FractionRing R))).topologicalClosure))

omit [CharZero R] in
theorem residue_closed (d : ℕ) : IsClosed {g : LocalGroup R | ResiduePower R g d} := by
  letI := integral_local R (ValRing R)
  have h (z : ValRing R) : IsLocallyConstant (fun a : LocalGroup R ↦ integralAction a z) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (radical_lc (K:=FractionRing R) z.val) g] with a ha
    exact Subtype.ext ha
  change IsClosed {g : LocalGroup R | ∀ z : ValRing R,
    residue (ValRing R) (integralAction g z) = residue (ValRing R) z ^ d}
  rw [Set.setOf_forall]
  exact isClosed_iInter (fun z ↦ ((h z).comp (residue (ValRing R))).isClosed_fiber _)
end Compact

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

/-- Finite abelian reciprocity with geometric normalization over one field.
The last field asks for cofinal norm kernels without choosing an inverse to
the reciprocity map on the absolute group. -/
structure Over (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    extends Values (Target R) (FractionRing R)ˣ where
  inertia : ∀ (q : Test (Target R)) (y : q.H),
    y ∈ ((atTest q).comp (unitsInto R)).range ↔
    ∃ a : LocalGroup R, ResiduePower R a 1 ∧ q.χ (projection _ a) = y
  unramified : ∀ q : Test (Target R),
    (∀ a : LocalGroup R, ResiduePower R a 1 → q.χ (projection _ a) = 1) →
      ∀ (z : R) (hz : Irreducible z) (b : LocalGroup R),
        ResiduePower R b (Nat.card (ResidueField R)) →
        atTest q (parameterUnit z hz) = (q.χ (projection _ b))⁻¹
  cofinal : ∀ {H : Type u} [CommGroup H] [Finite H] (χ : (FractionRing R)ˣ →* H),
    IsLocallyConstant (χ.comp (unitsInto R)) → ∃ q, (atTest q).ker ≤ χ.ker

variable (A : Over R)

theorem continuous_units (f : (FractionRing R)ˣ →* Target R) :
    Continuous (f.comp (unitsInto R)) := by
  haveI := target_compact (R:=R)
  apply continuity (detects (R:=R))
  intro t
  exact finite_units_lc (t.χ.comp (f.comp (unitsInto R)))

theorem Over.inertia_image (f : (FractionRing R)ˣ →* Target R)
    (h : ∀ t : Test (Target R), t.χ.comp f = A.atTest t) (y : Target R) :
    y ∈ (f.comp (unitsInto R)).range ↔
      ∃ a : LocalGroup R, ResiduePower R a 1 ∧ projection _ a = y := by
  haveI : CompactSpace (LocalGroup R) := compact_galois (K:=FractionRing R)
  haveI : CompactSpace Rˣ := units_compact _
  rw [image_units (detects (R:=R)) _ (continuous_units f)]
  have he := residue_closed (R:=R) 1
  refine (Iff.trans ?_ (compact_image (detects (R:=R)) he.isCompact he (projection_cont (FractionRing R)) y).symm)
  apply forall_congr'
  intro t
  change t.χ y ∈ ((t.χ.comp f).comp (unitsInto R)).range ↔ _
  rw [h]
  exact A.inertia t _

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

variable (A : Over R)

theorem Over.normalize (f : (FractionRing R)ˣ →* Target R)
    (h : ∀ t : Test (Target R), t.χ.comp f = A.atTest t)
    (z : R) (hz : Irreducible z) (b : LocalGroup R)
    (hb : ResiduePower R b (Nat.card (ResidueField R))) :
    f (parameterUnit z hz) * projection _ b ∈ (f.comp (unitsInto R)).range := by
  haveI : CompactSpace Rˣ := units_compact _
  apply in_image (detects (R:=R)) _ (continuous_units f)
  intro q hq
  have hi (γ : LocalGroup R) (hγ : ResiduePower R γ 1) : q.χ (projection _ γ) = 1 := by
    obtain ⟨u,hu⟩ := (A.inertia_image f h _).mpr ⟨γ,hγ,rfl⟩
    rw [← hu,hq]
  have he : q.χ (f (parameterUnit z hz)) = _ := DFunLike.congr_fun (h q) _
  rw [map_mul,he,A.unramified q hi z hz b hb,inv_mul_cancel]

theorem Over.realization :
    ∃ L : CompleteSymbol R, ∀ t : Test (Target R), t.χ.comp L.art = A.atTest t := by
  haveI := target_compact (R:=R)
  obtain ⟨f,h⟩ := A.toValues.assemble (detects (R:=R))
  refine ⟨{ art := f
            units_continuous := continuous_units f
            image := A.inertia_image f h
            normalized := A.normalize f h
            complete := ?_ },h⟩
  intro H _ _ χ hχ
  obtain ⟨t,ht⟩ := A.cofinal χ hχ
  exact factors (p:=f) t χ (by rw [h,A.range]) (by rw [h];exact ht)

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

def pull {S : Type u} [CommRing S] [IsDomain S] [Algebra (FractionRing R) (FractionRing S)]
    (J : FieldView (FractionRing R) (FractionRing S)) (t : Test (Target R)) :
    Test (Target S) where
  H := t.H
  χ := t.χ.comp (mapAb J.emb J.continuous)
  locally := t.locally.comp_continuous (continuous_mapAb J.emb J.continuous)

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem pull_at {S : Type u} [CommRing S] [IsDomain S] [Algebra (FractionRing R) (FractionRing S)]
    (J : FieldView (FractionRing R) (FractionRing S)) (t : Test (Target R))
    (b : LocalGroup S) : (pull J t).χ (projection _ b) = t.χ (projection _ (J.emb b)) :=
  congrArg t.χ (apply_ab J.emb J.continuous b)

/-- Finite local reciprocity and the norm diagram on finite targets. -/
structure Fields.{a} where
  localData : ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R], Over R
  norm : ∀ {R S : Type a}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
    (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S),
    f.Finite → (∀ x, f (into R x) = into S (j x)) →
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S)) (t : Test (Target R)) (x : (FractionRing S)ˣ),
      (localData R).atTest t (Units.map (Algebra.norm (FractionRing R)) x) =
        (localData S).atTest (pull J t) x

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

namespace Fields
variable (d : Fields.{u})

def chosen : CompleteSymbol R := (d.localData R).realization.choose

theorem evaluations (t : Test (Target R)) :
    t.χ.comp (d.chosen (R:=R)).art = (d.localData R).atTest t :=
  (d.localData R).realization.choose_spec t

theorem diagram {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
    (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S)
    (h : f.Finite) (hf : ∀ x, f (into R x) = into S (j x)) :
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S)) (x : (FractionRing S)ˣ),
      (d.chosen (R:=R)).art (Units.map (Algebra.norm (FractionRing R)) x) =
        mapAb J.emb J.continuous ((d.chosen (R:=S)).art x) := by
  letI := f.toAlgebra
  intro J x
  apply detects (R:=R)
  intro t
  exact (DFunLike.congr_fun (d.evaluations t) _).trans
    ((d.norm j f h hf J t x).trans (DFunLike.congr_fun (d.evaluations (pull J t)) x).symm)

theorem prime : (d.chosen (R:=R)).PrimeTest := by
  intro S _ _ _ _ _ _ _ _ _ _ j _ f h hf
  letI := f.toAlgebra
  intro J H _ _ χ hχ hu β hβ y hy
  let q : Test (Target R) := { H := H, χ := χ, locally := hχ }
  have he (γ : LocalGroup S) (hg : ResiduePower S γ 1) :
      (pull J q).χ (projection _ γ) = 1 := (pull_at J q γ).trans (hu γ hg)
  exact (DFunLike.congr_fun (d.evaluations q) _).trans
    ((d.norm j f h hf J q (parameterUnit y hy)).trans
      (((d.localData S).unramified _ he y hy β hβ).trans (congrArg Inv.inv (pull_at J q β))))

def allFields : LocalSymbols.{u} where
  localMap := fun R _ _ _ _ _ _ _ _ _ _ ↦ d.chosen (R:=R)

theorem test : d.allFields.SingleField := by
  intro R _ _ _ _ _ _ _ _ _ _
  exact d.prime (R:=R)

end Fields

end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
open PlaceRing.DirectArtin

def transferForGivenSymbols (W : CuspidalData.{u}) : Prop :=
  W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        baseChangePerClass W.system H W.correspondence


end CuspidalData

open PlaceRing.DirectArtin.FiniteComparison

abbrev correspondenceAt (d : Fields.{u}) := LocalSupport.DiscreteFlags d.allFields.family.weilSystem
abbrev cuspFactors.{a} := Realizations.{a}

def withFiniteData (d : Fields.{u}) (Λ : correspondenceAt d) (W : cuspFactors.{u}) :
    DiscreteCusps.{u} := ⟨d.allFields,Λ,W⟩

theorem withFiniteData.transfer (d : Fields.{u}) (Λ : correspondenceAt d) (W : cuspFactors.{u})
    (h : (withFiniteData d Λ W).core.transferForGivenSymbols) :
    (withFiniteData d Λ W).core.withPrimeTests := ⟨d.test,h⟩

end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (d : PlaceRing.DirectArtin.FiniteComparison.Fields.{u})
    (Λ : Published.correspondenceAt d) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodComparisons (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment (Published.withFiniteData d Λ W).core.packets.spectrum ∧
      LocalWD.Polar.ReferenceWithLocalWeights (Tilt.base P.F).rings.periods (Published.withFiniteData d Λ W).core.packets.spectrum)

variable (A : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      Potential.WithLocalWeights (Rational.theory.{u} (Tilt.base P.F).rings.cris h) (Published.withFiniteData d Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddSheaves (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d Λ W).core.packets.spectrum)
    (e : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} (Tilt.base P.F).rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_finite_local_norms : Boston.Inertial.{u,u} :=
  torsion_from_local_tensor_weights (Published.withFiniteData d Λ W) E₁ L T U iC m₁ B P hs hf hx hΦ hP (Published.withFiniteData.transfer d Λ W hL) hr
    A S T₀ g c' a₀ r e M

theorem away_from_finite_local_norms : Boston.FiniteImage.{u,u} :=
  away_from_local_tensor_weights (Published.withFiniteData d Λ W) E₁ L T U iC m₁ B P hs hf hx hΦ hP (Published.withFiniteData.transfer d Λ W hL) hr
    A S T₀ g c' a₀ r e M

theorem statements_from_finite_local_norms : Boston.FullResults.{u} :=
  statements_from_local_tensor_weights (Published.withFiniteData d Λ W) E₁ L T U iC m₁ B P hs hf hx hΦ hP (Published.withFiniteData.transfer d Λ W hL) hr
    A S T₀ g c' a₀ r e M

theorem witt_from_finite_local_norms : Deformation.FullWittCorollary.{u} :=
  witt_from_local_tensor_weights (Published.withFiniteData d Λ W) E₁ L T U iC m₁ B P hs hf hx hΦ hP (Published.withFiniteData.transfer d Λ W hL) hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- FiniteNormResidues
section





/-!
# Finite norm residue isomorphisms

Pass between finite extensions and arbitrary finite tests. The conductor-zero
criterion on the units suffices for the entire inertia image. The arithmetic
assumptions are collected in FiniteExtensions.Theorems.
-/

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison
namespace FiniteExtensions
variable {K : Type u} [Field K] [CharZero K]

/-- A finite abelian intermediate field of a chosen separable closure in characteristic zero. -/
structure Layer (K : Type u) [Field K] [CharZero K] where
  E : IntermediateField K (AlgebraicClosure K)
  [fd : FiniteDimensional K E]
  [gal : IsGalois K E]
  ab : ∀ a b : E ≃ₐ[K] E, a*b = b*a

attribute [instance] Layer.fd Layer.gal
namespace Layer

variable (B : Layer K)

abbrev Automorphism := B.E ≃ₐ[K] B.E
abbrev res := Step.restriction (FieldView.fromSubfield B.E)

theorem onto : Function.Surjective B.res := Step.onto _

theorem ker : B.res.ker = B.E.fixingSubgroup := by
  rw [res,Step.kernel,FieldView.range_eq,FieldView.natural_range]

theorem locally : IsLocallyConstant B.res := by
  have ho : IsOpen (B.res.ker : Set (GK K)) := by
    rw [B.ker]
    exact (InfiniteGalois.isOpen_iff_finite B.E).mpr B.fd
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hx : x * x⁻¹ ∈ B.res.ker := by rw [mul_inv_cancel];exact Subgroup.one_mem _
  filter_upwards [((continuous_id.mul continuous_const).tendsto x) (ho.mem_nhds hx)] with y hy
  have he : B.res (y * x⁻¹) = 1 := hy
  rwa [map_mul,map_inv,mul_inv_eq_one] at he

end Layer
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison
namespace FiniteExtensions
variable {K : Type u} [Field K] [CharZero K]

/-- The fixed field of the kernel, together with its faithful finite realization. -/
structure Cut (q : Test (TopologicalAbelianization (GK K))) where
  layer : Layer K
  i : layer.Automorphism →* q.H
  inj : Function.Injective i
  eval : ∀ x, i (layer.res x) = q.χ (projection _ x)

theorem exists_cut (q : Test (TopologicalAbelianization (GK K))) : Nonempty (Cut q) := by
  let χ := q.χ.comp (projection (GK K))
  have hc : IsLocallyConstant χ := q.locally.comp_continuous (projection_cont K)
  have ho : IsOpen (χ.ker : Set (GK K)) := hc.isOpen_fiber 1
  let M := fixedField χ.ker
  have hk : M.fixingSubgroup = χ.ker :=
    fixingSubgroup_fixedField ⟨χ.ker,χ.ker.isClosed_of_isOpen ho⟩
  have hj := (isOpen_and_normal_iff_finite_and_isGalois M).mp
    (by rw [hk]; exact ⟨ho,inferInstance⟩)
  haveI := hj.1
  haveI := hj.2
  let Z := FieldView.fromSubfield M
  have hZ : Z.emb.range = χ.ker := by
    rw [FieldView.range_eq,FieldView.natural_range,hk]
  obtain ⟨i,hi,he⟩ := Global.faithful hZ
  let B : Layer K := ⟨M,fun s t ↦ hi (by rw [map_mul,map_mul,mul_comm])⟩
  exact ⟨B,i,hi,he⟩

def cut (q : Test (TopologicalAbelianization (GK K))) : Cut q :=
  (exists_cut q).some
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison
namespace FiniteExtensions
variable {K : Type u} [Field K] [CharZero K]

theorem Cut.ker {q : Test (TopologicalAbelianization (GK K))} (d : Cut q) :
    d.layer.E.fixingSubgroup = (q.χ.comp (projection (GK K))).ker := by
  rw [← d.layer.ker]
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, ← d.eval]
  exact ⟨fun h ↦ by rw [h,map_one],fun h ↦ d.inj (h.trans (map_one d.i).symm)⟩

theorem layer_eq {A B : Layer K} (h : A.E.fixingSubgroup = B.E.fixingSubgroup) : A = B := by
  have he : A.E = B.E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup A.E,h,InfiniteGalois.fixedField_fixingSubgroup]
  cases A
  cases B
  cases he
  rfl

theorem realizes (B : Layer K) :
    ∃ t : Test (TopologicalAbelianization (GK K)), (cut t).layer = B := by
  letI : CommGroup B.Automorphism :=
    { (inferInstance : Group B.Automorphism) with mul_comm := B.ab }
  obtain ⟨f,hf,he⟩ := Global.abelian (χ:=B.res) B.locally
  let t : Test (TopologicalAbelianization (GK K)) :=
    { H:=B.Automorphism, χ:=f, locally:=hf }
  refine ⟨t,layer_eq ?_⟩
  rw [Cut.ker,← B.ker]
  exact congrArg MonoidHom.ker (MonoidHom.ext he)
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison
namespace FiniteExtensions
variable {K : Type u} [Field K] [CharZero K]

def Layer.normGroup (B : Layer K) : Subgroup Kˣ :=
  (Units.map (Algebra.norm K (S:=B.E))).range

/-- The finite norm residue isomorphisms, written with geometric Frobenius.
Restriction is tested by lifting an element through the larger finite group. -/
structure Reciprocity (K : Type u) [Field K] [CharZero K] where
  symbol : ∀ B : Layer K, Kˣ →* B.Automorphism
  onto : ∀ B, Function.Surjective (symbol B)
  kernel : ∀ B, (symbol B).ker = B.normGroup
  restrict : ∀ A B : Layer K, B.E ≤ A.E → ∀ (x : Kˣ) (a : GK K),
    A.res a = symbol A x → B.res a = symbol B x

namespace Reciprocity

variable (F : Reciprocity K) (q : Test (TopologicalAbelianization (GK K)))

def atTest : Kˣ →* q.H := (cut q).i.comp (F.symbol (cut q).layer)

theorem at_restriction (x : Kˣ) (a : GK K) (e : (cut q).layer.res a = F.symbol (cut q).layer x) :
    F.atTest q x = q.χ (projection _ a) := by
  rw [← (cut q).eval, e];rfl

theorem norm : (F.atTest q).ker = (cut q).layer.normGroup := by
  rw [← F.kernel]
  ext x
  simp only [MonoidHom.mem_ker,atTest,MonoidHom.comp_apply]
  exact ⟨fun h ↦ (cut q).inj (h.trans (map_one _).symm),fun h ↦ by rw [h,map_one]⟩

end Reciprocity
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison
namespace FiniteExtensions
variable {K : Type u} [Field K] [CharZero K]

namespace Reciprocity
variable (F : Reciprocity K) (q : Test (TopologicalAbelianization (GK K)))

theorem image : (F.atTest q).range = q.χ.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := (cut q).layer.onto (F.symbol _ x)
    exact ⟨_,(F.at_restriction q x a ha).symm⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := projection_onto K y
    obtain ⟨x,hx⟩ := F.onto (cut q).layer ((cut q).layer.res a)
    exact ⟨x,F.at_restriction q x a hx.symm⟩

theorem smaller (t : Test (TopologicalAbelianization (GK K)))
    (f : q.H →* t.H) (h : f.comp q.χ = t.χ) :
    (cut t).layer.E ≤ (cut q).layer.E := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (cut q).layer.E,
      ← InfiniteGalois.fixedField_fixingSubgroup (cut t).layer.E,
      Cut.ker,Cut.ker]
  have hk : (q.χ.comp (projection (GK K))).ker ≤ (t.χ.comp (projection (GK K))).ker := by
    intro x hx
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,← h,MonoidHom.comp_apply]
    change q.χ (projection _ x) = 1 at hx
    rw [hx,map_one]
  intro z hz x
  exact hz ⟨x.val,hk x.property⟩

end Reciprocity
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison
namespace FiniteExtensions
variable {K : Type u} [Field K] [CharZero K]

namespace Reciprocity
variable (F : Reciprocity K)

theorem coherent (x : Kˣ) :
    Coherent (fun q ↦ F.atTest q x) := by
  intro q t f h
  obtain ⟨a,ha⟩ := (cut q).layer.onto (F.symbol _ x)
  have hb := F.restrict _ _ (smaller q t f h) x a ha
  change f (F.atTest q x) = F.atTest t x
  rw [F.at_restriction q x a ha, F.at_restriction t x a hb]
  exact DFunLike.congr_fun h _

def values : Values (TopologicalAbelianization (GK K)) Kˣ where
  atTest := F.atTest
  compatible := F.coherent
  range := F.image

end Reciprocity
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

section Inertia
omit [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R] [CompactSpace R]
  [T2Space R] [IsTopologicalRing R]

def inertia (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] : Subgroup (LocalGroup R) where
  carrier := {a | ResiduePower R a 1}
  one_mem' := by
    letI := integral_local R (ValRing R)
    intro z
    rw [pow_one]
    rfl
  mul_mem' := by
    letI := integral_local R (ValRing R)
    intro a b ha hb z
    have ea := ha (integralAction b z)
    have eb := hb z
    rw [pow_one] at ea eb ⊢
    exact ea.trans eb
  inv_mem' := by
    letI := integral_local R (ValRing R)
    intro a ha z
    have ea := ha (integralAction a⁻¹ z)
    have he : integralAction a (integralAction a⁻¹ z) = z := by
      apply Subtype.ext
      exact AlgEquiv.apply_symm_apply a _
    rw [he,pow_one] at ea
    rw [pow_one]
    exact ea.symm
end Inertia
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

/-- Local class field theory stated solely for finite abelian extensions.
The condition on the units in existence is openness at the identity. -/
structure Local (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] extends Reciprocity (FractionRing R) where
  existence : ∀ D : Subgroup (FractionRing R)ˣ, D.FiniteIndex →
    IsOpen ((unitsInto R) ⁻¹' (D : Set (FractionRing R)ˣ)) →
    ∃ B : Layer (FractionRing R), B.normGroup = D
  conductor : ∀ B : Layer (FractionRing R),
    (∀ x : Rˣ, unitsInto R x ∈ B.normGroup) ↔
      ∀ a : LocalGroup R, ResiduePower R a 1 → B.res a = 1
  frobenius : ∀ B : Layer (FractionRing R),
    (∀ a : LocalGroup R, ResiduePower R a 1 → B.res a = 1) →
      ∀ (z : R) (hz : Irreducible z) (b : LocalGroup R),
        ResiduePower R b (Nat.card (ResidueField R)) →
        symbol B (parameterUnit z hz) = (B.res b)⁻¹
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

namespace Local
variable (C : Local R) (q : Test (Target R))
omit [CompactSpace R] [T2Space R] [IsTopologicalRing R]

omit [Finite (ResidueField R)] [TopologicalSpace R] in
theorem kills_iff :
    (∀ a : LocalGroup R, ResiduePower R a 1 → q.χ (projection _ a) = 1) ↔
    (∀ a : LocalGroup R, ResiduePower R a 1 → (cut q).layer.res a = 1) := by
  apply forall_congr'
  intro a
  have e : (cut q).i ((cut q).layer.res a) = q.χ (projection (LocalGroup R) a) := (cut q).eval a
  rw [← e]
  exact forall_congr' (fun _ ↦ Iff.intro (fun h ↦ (cut q).inj (h.trans (map_one _).symm))
    (fun h ↦ by rw [h,map_one]))

theorem units_trivial :
    (∀ x : Rˣ, C.atTest q (unitsInto R x) = 1) ↔
    ∀ a : LocalGroup R, ResiduePower R a 1 → q.χ (projection _ a) = 1 := by
  rw [kills_iff,← C.conductor,← C.toReciprocity.norm]
  exact Iff.rfl

theorem normalized (h : ∀ a : LocalGroup R, ResiduePower R a 1 → q.χ (projection _ a) = 1)
    (z : R) (hz : Irreducible z) (b : LocalGroup R)
    (hb : ResiduePower R b (Nat.card (ResidueField R))) :
    C.atTest q (parameterUnit z hz) = (q.χ (projection _ b))⁻¹ := by
  change (cut q).i (C.symbol _ _) = _
  rw [C.frobenius _ ((kills_iff q).mp h) z hz b hb,map_inv,Cut.eval]
  rfl
end Local
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

namespace Local
variable (C : Local R) (q : Test (Target R))
omit [CompactSpace R] [T2Space R] [IsTopologicalRing R]

theorem below (D : Subgroup q.H) :
    (∀ x : Rˣ, C.atTest q (unitsInto R x) ∈ D) ↔
    ∀ a : LocalGroup R, ResiduePower R a 1 → q.χ (projection _ a) ∈ D := by
  let f := QuotientGroup.mk' D
  let t : Test (Target R) := { H:=q.H ⧸ D, χ:=f.comp q.χ, locally:=q.locally.comp f }
  have h (x : (FractionRing R)ˣ) : C.atTest t x = f (C.atTest q x) :=
    (C.toReciprocity.coherent x q t f rfl).symm
  have hk := C.units_trivial t
  have hf (z : q.H) : f z = 1 ↔ z ∈ D := QuotientGroup.eq_one_iff z
  change (∀ x : Rˣ, C.atTest t (unitsInto R x) = 1) ↔
    (∀ a : LocalGroup R, ResiduePower R a 1 → f (q.χ (projection _ a)) = 1) at hk
  simpa only [h,hf] using hk
end Local
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

namespace Local
variable (C : Local R) (q : Test (Target R))
omit [CompactSpace R] [T2Space R] [IsTopologicalRing R]

theorem inertia_image (y : q.H) :
    y ∈ ((C.atTest q).comp (unitsInto R)).range ↔
      ∃ a : LocalGroup R, ResiduePower R a 1 ∧ q.χ (projection _ a) = y := by
  constructor
  · rintro ⟨x,rfl⟩
    let D := (inertia R).map (q.χ.comp (projection _))
    have h : ∀ a : LocalGroup R, ResiduePower R a 1 → q.χ (projection _ a) ∈ D :=
      fun a ha ↦ ⟨a,ha,rfl⟩
    exact (C.below q D).mpr h x
  · rintro ⟨a,ha,rfl⟩
    exact (C.below q ((C.atTest q).comp (unitsInto R)).range).mp (fun x ↦ ⟨x,rfl⟩) a ha

theorem cofinal {H : Type u} [CommGroup H] [Finite H] (χ : (FractionRing R)ˣ →* H)
    (hc : IsLocallyConstant (χ.comp (unitsInto R))) :
    ∃ t, (C.atTest t).ker ≤ χ.ker := by
  obtain ⟨B,hB⟩ := C.existence χ.ker (by infer_instance) (hc.isOpen_fiber 1)
  obtain ⟨t,ht⟩ := realizes B
  refine ⟨t,?_⟩
  rw [C.toReciprocity.norm,ht,hB]

def data : Over R where
  toValues := C.toReciprocity.values
  inertia := C.inertia_image
  unramified := C.normalized
  cofinal := C.cofinal
end Local
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

/- Under restriction the kernel field of a test is replaced by its compositum
with the new base, characterized here by the inverse image of the subgroup. -/
omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem inverse_image {S : Type u} [CommRing S] [IsDomain S] [CharZero S]
    [Algebra (FractionRing R) (FractionRing S)]
    (J : FieldView (FractionRing R) (FractionRing S)) (t : Test (Target R)) :
    (cut (pull J t)).layer.E.fixingSubgroup =
      (cut t).layer.E.fixingSubgroup.comap J.emb := by
  rw [Cut.ker,Cut.ker]
  ext x
  simp only [Subgroup.mem_comap,MonoidHom.mem_ker,MonoidHom.comp_apply]
  exact iff_of_eq (congrArg (· = 1) (pull_at J t x))

/-- Finite abelian class field theory and its norm diagram on composita. -/

structure Theorems.{a} where
  localData : ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R], Local R
  norm : ∀ {R S : Type a}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
    (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S),
    f.Finite → (∀ x, f (into R x) = into S (j x)) →
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S)) 
      (A : Layer (FractionRing R)) (B : Layer (FractionRing S)),
      B.E.fixingSubgroup = A.E.fixingSubgroup.comap J.emb →
      ∀ (x : (FractionRing S)ˣ) (b : LocalGroup S), B.res b = (localData S).symbol B x →
        A.res (J.emb b) = (localData R).symbol A (Units.map (Algebra.norm (FractionRing R)) x)
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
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

def Theorems.fields (F : Theorems.{u}) : Fields.{u} where
  localData R := (F.localData R).data
  norm := by
    intro R S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j _ f hf he
    letI := f.toAlgebra
    intro J t x
    obtain ⟨b,hb⟩ := (cut (pull J t)).layer.onto ((F.localData S).symbol _ x)
    have ha := F.norm j f hf he J _ _ (inverse_image J t) x b hb
    have e := (F.localData R).toReciprocity.at_restriction t _ (J.emb b) ha
    have e' := (F.localData S).toReciprocity.at_restriction (pull J t) x b hb
    exact e.trans ((pull_at J t b).symm.trans e'.symm)
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end


noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodComparisons (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment (Published.withFiniteData d.fields Λ W).core.packets.spectrum ∧
      LocalWD.Polar.ReferenceWithLocalWeights (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      Potential.WithLocalWeights (Rational.theory.{u} (Tilt.base P.F).rings.cris h) (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddSheaves (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} (Tilt.base P.F).rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_finite_abelian_extensions : Boston.Inertial.{u,u} :=
  torsion_from_finite_local_norms d.fields Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_finite_abelian_extensions : Boston.FiniteImage.{u,u} :=
  away_from_finite_local_norms d.fields Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_finite_abelian_extensions : Boston.FullResults.{u} :=
  statements_from_finite_local_norms d.fields Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_finite_abelian_extensions : Deformation.FullWittCorollary.{u} :=
  witt_from_finite_local_norms d.fields Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end
