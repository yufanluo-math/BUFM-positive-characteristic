import CoreBatch10012


-- Positive.TheGenericMapIsDetectedByTheRadicalCovers
section


/-! # Descent of the generic map by finite covers -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 180000

variable [CharZero K] (ha : a ≠ 0)

namespace FiniteFibres
variable (h : FiniteFibres j₀ a w t gen sectionMap)

include h in
theorem kernel : (family j₀ ha w).ker ≤ gen.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply eq_of_covers
  intro U
  obtain ⟨i,θ,y,_,hy,hg',_⟩ := h U
  obtain ⟨b,hb,he⟩ := hg' g
  have hk : kummer j₀ ha i g = 1 := congrFun (MonoidHom.mem_ker.mp hg) i
  have heq := cancel_root j₀ ha i hy (hb.symm.trans (evaluate j₀ ha i g hy))
  rw [he,heq,hk,map_one,map_one]

def descend : GroupAt j₀ ha w →* H :=
  QuotientGroup.lift (family j₀ ha w).ker gen (h.kernel ha)

theorem descend_proj (g : GK F) :
    h.descend ha (proj j₀ ha w g) = gen g := rfl

end FiniteFibres

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.MatchingTheTwoInertiaMapsOnEveryFiniteCover
section


/-! # The generic and section maps agree on every finite cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 180000

variable [CharZero K] (ha : a ≠ 0)

theorem FiniteFibres.specializes (h : FiniteFibres j₀ a w t gen sectionMap)
    (ht : t ≠ 0) (x : inertia w) (b : GroupAt j₀ ha w)
    (hb : ∀ (i : Level w) (r : Fibre t⁻¹ i),
      (rotate r (coord j₀ ha i b)).val = actOn x.val r.val) :
    h.descend ha b = sectionMap x.val := by
  obtain ⟨g,rfl⟩ := proj_surj j₀ ha w b
  apply eq_of_covers
  intro U
  obtain ⟨i,θ,y,r,hy,hg,hx⟩ := h U
  obtain ⟨d,hd,h₁⟩ := hg g
  obtain ⟨c,hc,h₂⟩ := hx x
  have he := cancel_root j₀ ha i hy (hd.symm.trans (evaluate j₀ ha i g hy))
  have h' : kummer j₀ ha i g = c :=
    Covers.rotate_free (inv_ne_zero ht) r (Subtype.ext ((hb i r).trans hc))
  rw [h.descend_proj,h₁,h₂,he,h']

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.AnInertiaHomomorphismOnTheEntireSystemOfRadicals
section


/-! # The inertia homomorphism defined by its action on all roots -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 180000

variable [NumberField K] [CharZero F] (ha : a ≠ 0)
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] {z : R}

theorem by_radicals (j₀ : AlgebraicClosure K →+* F) (hw : Above w v) (ht : Small v 1 t)
    (hz : Irreducible z) (he : a = algebraMap R F z) :
    ∃ f : inertia w →* GroupAt j₀ ha w,
      ∀ (i : Level w) (x : inertia w) (r : Fibre t⁻¹ i),
        (rotate r (coord j₀ ha i (f x))).val = actOn x.val r.val := by
  haveI := compact j₀ ha w
  let C := covers j₀ ha w hz he (inv_ne_zero ht.1)
  let E := C.deckEquiv (inv_ne_zero ht.1) hw.1
  obtain ⟨τ,d,_,_,hτ⟩ := description hw ht
  let f := E.symm.toMonoidHom.comp ((powMonoidHom d).comp τ)
  have hf (x : inertia w) (i : Level w) (r : Fibre t⁻¹ i) :
      (rotate r (coord j₀ ha i (f x))).val = actOn x.val r.val := by
    have heq : C.deckMap (inv_ne_zero ht.1) (f x) = τ x ^ d :=
      E.apply_symm_apply (τ x ^ d)
    change (C.perm i (f x) r).val = _
    rw [C.on_fibre (inv_ne_zero ht.1)]
    change r.val * ((C.deckMap (inv_ne_zero ht.1) (f x)).val i).val.val.val = _
    rw [heq]
    exact (hτ x i r.val r.prop).symm
  exact ⟨f,fun i x ↦ hf x i⟩

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ThePuncturedDiscComparisonFromItsFiniteNormalCovers
section


/-! # Reconstructing the simultaneous comparison on the punctured disc -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 180000

variable [NumberField K] [CharZero F] (ha : a ≠ 0)
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] {z : R}

include ha in
theorem FiniteFibres.pullbacks (h : FiniteFibres j₀ a w t gen sectionMap)
    (hperm : localPermutations gen loop) (hcont : Continuous gen)
    (hw : Above w v) (ht : Small v 1 t) (hz : Irreducible z) (he : a = algebraMap R F z) :
    Nonempty (Pullbacks j₀ a w t sectionMap loop) := by
  haveI := compact_galois (K:=F)
  obtain ⟨u,g,hg⟩ := hperm.path hcont
  obtain ⟨f,hf⟩ := by_radicals ha j₀ hw ht hz he
  refine ⟨{
    B := GroupAt j₀ ha w
    generic := proj j₀ ha w
    special := f
    toBase := h.descend ha
    section_eq := fun x ↦ h.specializes ha ht.1 x (f x) (fun i ↦ hf i x)
    χ := coord j₀ ha
    separates := fun _ _ ↦ coord_inj j₀ ha
    parameter := ?_
    inverse := fun i ↦ ⟨point t⁻¹ i,fun x ↦ (hf i x _).symm⟩
    path := u
    liftLoop := g
    compare := hg }⟩
  intro i
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
    (NeZero.pos i.degree)
  exact ⟨y,hy,fun σ ↦ evaluate j₀ ha i σ hy⟩

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TestingTheLoopAndTheTwoFibresOnFiniteNormalCovers
section


/-! # Testing finite covers at the inverse coordinate -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 180000


def AtFiniteCovers (w : RootIdeal K) (t : K) (sectionMap : GK K →* H) (loop : H) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (f : AlgebraicClosure K →+* L) (g : GK (punctured L) →* H),
    Continuous g ∧ localPermutations g loop ∧
      FiniteFibres (localConstants f) (localParameter L) w t g sectionMap

theorem AtFiniteCovers.disc [NumberField K] (h : AtFiniteCovers w t sectionMap loop)
    (hw : Above w v) (ht : Small v 1 t) : AtDisc w t sectionMap loop := by
  obtain ⟨L,hL,hc,hac,f,g,hg,hp,hf⟩ := h
  haveI : CharZero (PowerSeries L) := (PowerSeries.constantCoeff L).charZero
  haveI : CharZero (punctured L) := IsFractionRing.charZero _
  have hn : localParameter L ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries L) (punctured L))).mpr
      PowerSeries.X_irreducible.ne_zero
  exact ⟨L,hL,hc,hac,f,hf.pullbacks hn hp hg hw ht (z:=PowerSeries.X (R:=L))
    PowerSeries.X_irreducible rfl⟩

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.OneKummerLevelDetectedByEachOpenSubgroupOfTheDisc
section


/-! # Separation by the Kummer covers gives cofinality on the punctured disc -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


/-- The actions on the fibres of the prime-to-residue-characteristic
Kummer covers, with the power maps between them. -/
structure KummerTests (G : Type u) [Group G] [TopologicalSpace G] (w : RootIdeal K) where
  χ : ∀ i : Level w, G →* rootsOfUnity i.degree (AInt K)
  lc : ∀ i, IsLocallyConstant (χ i)
  powers : ∀ (i j : Level w) (n : ℕ), j.degree = n*i.degree →
    ∀ g, (χ i g).val = (χ j g).val ^ n
  separates : ∀ g, (∀ i, χ i g = 1) → g = 1

namespace KummerTests
variable (D : KummerTests G w)

theorem nested (i j : Level w) (n : ℕ) (h : j.degree = n*i.degree) :
    (D.χ j).ker ≤ (D.χ i).ker := by
  intro x hx
  apply Subtype.ext
  change (D.χ i x).val = 1
  rw [D.powers i j n h,MonoidHom.mem_ker.mp hx]
  exact one_pow _

theorem cofinal [CompactSpace G] (hw : w.IsPrime)
    (U : Subgroup G) (hu : IsOpen (U : Set G)) :
    ∃ i : Level w, (D.χ i).ker ≤ U := by
  haveI : Nonempty (Level w) := ⟨⟨1,by rw [Nat.cast_one];exact fun h ↦ hw.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩⟩
  let S (i : Level w) : Set G := ((D.χ i).ker : Set G) ∩ (U : Set G)ᶜ
  have hc (i) : IsClosed (S i) := ((D.lc i).isClosed_fiber 1).inter hu.isClosed_compl
  have hd : Directed (· ⊇ ·) S := by
    intro i j
    refine ⟨i.join hw j,fun x hx ↦ ⟨D.nested i _ j.degree ?_ hx.1,hx.2⟩,
      fun x hx ↦ ⟨D.nested j _ i.degree rfl hx.1,hx.2⟩⟩
    exact Nat.mul_comm _ _
  apply Classical.byContradiction
  intro h
  have hne (i) : (S i).Nonempty := by
    apply Classical.byContradiction
    intro hf
    exact h ⟨i,fun x hx ↦ Classical.byContradiction fun h' ↦ hf ⟨x,hx,h'⟩⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd hne (fun i ↦ (hc i).isCompact) hc
  have h' := Set.mem_iInter.mp hg
  exact (h' (Classical.arbitrary (Level w))).2 ((D.separates g (fun i ↦ (h' i).1)).symm ▸ U.one_mem)
end KummerTests

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.FactorizationThroughAConnectedKummerCoverOfThePuncturedDisc
section



/-! # The common quotient character on a single Kummer cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


namespace KummerTests
variable {D : KummerTests G w}

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem factor [CompactSpace G] (D : KummerTests G w) (hw : w.IsPrime)
    (hs : ∀ i, Function.Surjective (D.χ i))
    {f : G →* H} (hf : Continuous f) (U : OpenNormalSubgroup H) :
    ∃ (i : Level w) (θ : rootsOfUnity i.degree (AInt K) →* H ⧸ U.toSubgroup),
      ∀ x, projAt U (f x) = θ (D.χ i x) := by
  obtain ⟨i,hi⟩ := D.cofinal hw (U.toSubgroup.comap f)
    (U.toOpenSubgroup.isOpen.preimage hf)
  let g := (projAt U).comp f
  have h : (D.χ i).ker ≤ g.ker :=
    fun x hx ↦ (QuotientGroup.eq_one_iff (f x)).mpr (hi hx)
  let θ : rootsOfUnity i.degree (AInt K) →* H ⧸ U.toSubgroup :=
    (D.χ i).liftOfSurjective (hs i) ⟨g,h⟩
  refine ⟨i,θ,fun x ↦ ?_⟩
  change g x = θ (D.χ i x)
  simp [θ]

theorem onto [CharZero K]
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] {z : R}
    (D : KummerTests G w) {s : GK F →* G}
    (h : ∀ i : Level w, ∃ y : AlgebraicClosure F,
      y ^ i.degree = algebraMap F _ a ∧
      ∀ x : GK F, actOn x y = y * constants j₀ (D.χ i (s x)).val.val.val)
    (ha : a ≠ 0) (hz : Irreducible z) (he : a = algebraMap R F z)
    (i : Level w) : Function.Surjective (D.χ i) := by
  obtain ⟨y,hy,h₁⟩ := h i
  intro b
  obtain ⟨x,hx⟩ := kummer_surjective j₀ (ha:=ha) hz he i b
  refine ⟨s x,?_⟩
  apply cancel_root j₀ ha i hy
  rw [← h₁,← hx,evaluate j₀ ha i x hy]

end KummerTests

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheTwoFibresOfTheSameTamePuncturedDisc
section


/-! # The two fibres of the same tame punctured disc -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


/-- Two geometric points, using one system of prime-to-residue-characteristic
root covers. The two arrows are read on the fibres of those covers. -/
structure DiscDiagram (j₀ : AlgebraicClosure K →+* F) (a : F) (w : RootIdeal K) (t : K)
    (sectionMap : GK K →* H) (loop : H) where
  B : Type u
  [group : Group B]
  [top : TopologicalSpace B]
  [compact : CompactSpace B]
  D : KummerTests B w
  f : B →* H
  cont : Continuous f
  generic : GK F →* B
  generic_cont : Continuous generic
  special : inertia w →* B
  section_eq : ∀ x, f (special x) = sectionMap x.val
  turns : localPermutations (f.comp generic) loop
  parameter : ∀ i : Level w, ∃ y : AlgebraicClosure F,
    y ^ i.degree = algebraMap F _ a ∧
    ∀ x : GK F, actOn x y = y * constants j₀ (D.χ i (generic x)).val.val.val
  specialized : ∀ i : Level w, ∃ r : Fibre t⁻¹ i,
    ∀ x : inertia w, actOn x.val r.val = r.val * (D.χ i (special x)).val.val.val

attribute [instance] DiscDiagram.group DiscDiagram.top DiscDiagram.compact

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem DiscDiagram.finite [CharZero K]
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] {z : R}
    (X : DiscDiagram j₀ a w t sectionMap loop)
    (hw : w.IsPrime) (ha : a ≠ 0) (hz : Irreducible z) (he : a = algebraMap R F z) :
    FiniteFibres j₀ a w t (X.f.comp X.generic) sectionMap := by
  intro U
  obtain ⟨i,θ,hθ⟩ := X.D.factor hw (X.D.onto X.parameter ha hz he) X.cont U
  obtain ⟨y,hy,h₁⟩ := X.parameter i
  obtain ⟨r,hr⟩ := X.specialized i
  refine ⟨i,θ,y,r,hy,fun x ↦ ⟨_,h₁ x,hθ _⟩,fun x ↦ ⟨_,hr x,?_⟩⟩
  rw [← X.section_eq,hθ]

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ACommonGeneratorOfAllTheRadicalQuotientsOfTheDisc
section


/-! # A compatible topological generator from independent cyclic generators -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

namespace KummerTests
variable (D : KummerTests B w) (hw : w.IsPrime)
    (hs : ∀ i, Function.Surjective (D.χ i))

omit [TopologicalSpace B] in
theorem through_kernel {A C : Type u} [Group A] [Group C]
    {f : B →* A} {g : B →* C} (h : f.ker ≤ g.ker) {x y : B}
    (he : f x = f y) : g x = g y := by
  have hh : x⁻¹ * y ∈ f.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  simpa only [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] using h hh

include hw hs in
theorem generator [CompactSpace B] :
    ∃ b : B, ∀ (i : Level w) (x : B), ∃ n : ℤ, D.χ i (b ^ n) = D.χ i x := by
  let P (i : Level w) (c : rootsOfUnity i.degree (AInt K)) :=
    ∀ x : B, ∃ n : ℤ, c ^ n = D.χ i x
  let S (i : Level w) := {b : B | P i (D.χ i b)}
  have cl (i) : IsClosed (S i) := by
    have h := ((D.lc i).comp (P i)).isClosed_fiber True
    simpa only [S,Function.comp_def,Set.preimage,Set.mem_singleton_iff,eq_iff_iff,iff_true] using h
  have ne (i : Level w) : (S i).Nonempty := by
    obtain ⟨c,h⟩ := IsCyclic.exists_generator (α:=rootsOfUnity i.degree (AInt K))
    obtain ⟨b,hb⟩ := hs i c
    exact ⟨b,fun x ↦ hb.symm ▸ Subgroup.mem_zpowers_iff.mp (h (D.χ i x))⟩
  have down (i j : Level w) (n : ℕ) (h : j.degree = n * i.degree) : S j ⊆ S i := by
    intro b hb x
    obtain ⟨m,hm⟩ := hb x
    refine ⟨m,?_⟩
    rw [← map_zpow]
    apply through_kernel (D.nested i j n h)
    rwa [map_zpow]
  have hd : Directed (· ⊇ ·) S := by
    intro i j
    exact ⟨i.join hw j,down i _ j.degree (Nat.mul_comm _ _),down j _ i.degree rfl⟩
  haveI : Nonempty (Level w) := ⟨⟨1,by rw [Nat.cast_one];exact fun h ↦ hw.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩⟩
  obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd ne (fun i ↦ (cl i).isCompact) cl
  refine ⟨b,fun i x ↦ ?_⟩
  simpa only [map_zpow] using Set.mem_iInter.mp hb i x

end KummerTests
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.FinitelyManyDiscActionsOnAnyGivenFiniteGroup
section


/-! # Finiteness of the continuous homomorphisms from the punctured disc -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

theorem KummerTests.homs [CompactSpace B] (D : KummerTests B w) (hw : w.IsPrime)
    (hs : ∀ i, Function.Surjective (D.χ i)) (A : Type u) [Group A] [Finite A] :
    Finite {f : B →* A // IsLocallyConstant f} := by
  obtain ⟨b,hb⟩ := D.generator hw hs
  apply Finite.of_injective (fun f : {f : B →* A // IsLocallyConstant f} ↦ f.val b)
  intro f g he
  change f.val b = g.val b at he
  obtain ⟨i,hi⟩ := D.cofinal hw (f.val.ker ⊓ g.val.ker)
    ((f.property.isOpen_fiber 1).inter (g.property.isOpen_fiber 1))
  apply Subtype.ext
  ext x
  obtain ⟨n,hn⟩ := hb i x
  have hf := through_kernel (hi.trans inf_le_left) hn
  have hg := through_kernel (hi.trans inf_le_right) hn
  rw [← hf,← hg,map_zpow,map_zpow,he]
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.FiniteLocalConditionsOnTheImageOfAPuncturedDisc
section


/-! # The two pullbacks of an individual normal cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

namespace SingleCover
variable {X Y : Type u} [Group X] [Group Y]

abbrev MapAt (B : Type u) [Group B] [TopologicalSpace B] (U : OpenNormalSubgroup H) :=
  {f : B →* H ⧸ U.toSubgroup // IsLocallyConstant f}

def fits (s : X →* B) (q : X →* H) (j : Y →* B) (a : H)
    (U : OpenNormalSubgroup H) (f : MapAt B U) : Prop :=
  (∀ x, f.val (s x) = projAt U (q x)) ∧
  ∃ u : H ⧸ U.toSubgroup, ∃ y, u * f.val (j y) = projAt U a * u

def liftSet (s : X →* B) (q : X →* H) (j : Y →* B) (a : H)
    (U : OpenNormalSubgroup H) : Set (B → H) :=
  {z | ∃ f : MapAt B U, fits s q j a U f ∧ ∀ b, projAt U (z b) = f.val b}

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem lift_nonempty (s : X →* B) (q : X →* H) (j : Y →* B) (a : H)
    (f : MapAt B U) (hf : fits s q j a U f) :
    (liftSet s q j a U).Nonempty := by
  choose z hz using fun b ↦ QuotientGroup.mk'_surjective U.toSubgroup (f.val b)
  exact ⟨z,f,hf,hz⟩

omit [TotallyDisconnectedSpace H] in
theorem lift_closed [CompactSpace B] (D : KummerTests B w) (hw : w.IsPrime)
    (hs : ∀ i, Function.Surjective (D.χ i)) (s : X →* B) (q : X →* H)
    (j : Y →* B) (a : H) (U : OpenNormalSubgroup H) : IsClosed (liftSet s q j a U) := by
  haveI : Finite (MapAt B U) := D.homs hw hs _
  let S (f : {f : MapAt B U // fits s q j a U f}) (b : B) :=
    {z : B → H | projAt U (z b) = f.val.val b}
  have eq : liftSet s q j a U = ⋃ f, ⋂ b, S f b := by
    ext z
    simp only [liftSet,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter,S]
    exact ⟨fun ⟨f,h,h'⟩ ↦ ⟨⟨f,h⟩,h'⟩,fun ⟨f,h'⟩ ↦ ⟨f.val,f.property,h'⟩⟩
  rw [eq]
  refine isClosed_iUnion_of_finite fun f ↦ isClosed_iInter fun b ↦ ?_
  have h : Continuous (projAt U) := QuotientGroup.continuous_mk
  exact isClosed_eq (h.comp (continuous_apply b)) continuous_const

end SingleCover
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.DescentOfTheTwoFibreConditionsToEverySmallerCover
section


/-! # Pullback conditions descend from a common normal refinement -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

namespace SingleCover
variable {X Y : Type u} [Group X] [Group Y]
    {s : X →* B} {q : X →* H} {j : Y →* B} {a : H}

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem lift_mono (h : U ≤ V) :
    liftSet s q j a U ⊆ liftSet s q j a V := by
  rintro z ⟨f,⟨hf,u,y,hy⟩,hz⟩
  let r := QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id H)
    (show U.toSubgroup ≤ V.toSubgroup.comap (MonoidHom.id H) from h)
  have rproj (x : H) : r (projAt U x) = projAt V x := rfl
  refine ⟨⟨r.comp f.val,f.property.comp r⟩,⟨fun x ↦ ?_,r u,y,?_⟩,fun b ↦ ?_⟩
  · exact (congrArg r (hf x)).trans (rproj _)
  · simpa only [map_mul,rproj,MonoidHom.comp_apply] using congrArg r hy
  · exact (rproj _).symm.trans (congrArg r (hz b))

theorem common [CompactSpace B] (D : KummerTests B w) (hw : w.IsPrime)
    (hs : ∀ i, Function.Surjective (D.χ i))
    (h : ∀ U, ∃ f : MapAt B U, fits s q j a U f) :
    ∃ z : B → H, ∀ U, z ∈ liftSet s q j a U := by
  let S := liftSet s q j a
  have hd : Directed (· ⊇ ·) S :=
    fun U V ↦ ⟨U ⊓ V,lift_mono inf_le_left,lift_mono inf_le_right⟩
  have hn (U) : (S U).Nonempty := (h U).elim (lift_nonempty s q j a)
  have hc (U) : IsClosed (S U) := lift_closed D hw hs s q j a U
  obtain ⟨U,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    isOpen_univ (Set.mem_univ (1:H))
  haveI : Nonempty (OpenNormalSubgroup H) := ⟨U⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd hn (fun V ↦ (hc V).isCompact) hc
  exact ⟨z,Set.mem_iInter.mp hz⟩

end SingleCover
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheContinuousDiscHomomorphismFromUnrelatedFinitePullbacks
section


/-! # A continuous two-point comparison from independent comparisons on each cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

namespace SingleCover
variable {X Y : Type u} [Group X] [Group Y]
    {s : X →* B} {q : X →* H} {j : Y →* B} {a : H}

theorem assemble [CompactSpace B] (D : KummerTests B w) (hw : w.IsPrime)
    (hs : ∀ i, Function.Surjective (D.χ i))
    (h : ∀ U, ∃ f : MapAt B U, fits s q j a U f) :
    ∃ f : B →* H, Continuous f ∧ (∀ x, f (s x) = q x) ∧
      localPermutations (f.comp j) a := by
  obtain ⟨z,hz⟩ := common D hw hs h
  choose r hr he using hz
  let f : B →* H :=
    { toFun := z
      map_one' := eq_of_covers (fun U ↦ by rw [he,map_one,map_one])
      map_mul' := fun x y ↦ eq_of_covers (fun U ↦ by rw [map_mul,he,he,he,map_mul]) }
  refine ⟨f,?_,fun x ↦ eq_of_covers fun U ↦ (he U _).trans ((hr U).1 x),?_⟩
  · change Continuous z
    rw [continuous_def]
    intro T hT
    refine isOpen_iff_forall_mem_open.mpr fun b hb ↦ ?_
    have hn : IsOpen {h : H | z b * h ∈ T} :=
      hT.preimage (continuous_const.mul continuous_id)
    obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one hn
      (by simpa using (show z b ∈ T from hb))
    refine ⟨_,?_,(r U).property.isOpen_fiber ((r U).val b),rfl⟩
    intro c hc
    have e : projAt U (z b) = projAt U (z c) :=
      (he U b).trans ((show (r U).val c = (r U).val b from hc).symm.trans (he U c).symm)
    have ht : z b * ((z b)⁻¹ * z c) ∈ T := hU (QuotientGroup.eq.mp e)
    simpa using ht
  · intro U
    obtain ⟨u,y,hy⟩ := (hr U).2
    exact ⟨u,y,by change u * projAt U (z (j y)) = _; rw [he]; exact hy⟩

end SingleCover
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ActionOfTheDiscOnTheTwoFibresOfEachRootCover
section


/-! # The two fibres as permutation sets with a map between their points -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

structure RootFibres (B : Type u) [Group B] [TopologicalSpace B]
    (j₀ : AlgebraicClosure K →+* F) (a : F) (w : RootIdeal K) (t : K) where
  generic : GK F →* B
  generic_cont : Continuous generic
  special : inertia w →* B
  perm : ∀ i : Level w, B →* Equiv.Perm (Fibre t⁻¹ i)
  lc : ∀ i x, IsLocallyConstant fun b ↦ perm i b x
  deck : ∀ i b x z, perm i b (rotate x z) = rotate (perm i b x) z
  power : ∀ (i j : Level w) (n : ℕ) (h : j.degree = n*i.degree) b x,
    perm i b (restrict x h) = restrict (perm j b x) h
  detects : ∀ b, (∀ i x, perm i b x = x) → b = 1
  transport : ∀ i : Level w, Fibre t⁻¹ i → AlgebraicClosure F
  root : ∀ i x, (transport i x) ^ i.degree = algebraMap F _ a
  labels : ∀ i x z, transport i (rotate x z) = transport i x * constants j₀ z.val.val.val
  at_generic : ∀ i x g, transport i (perm i (generic g) x) = actOn g (transport i x)
  at_special : ∀ i x g, (perm i (special g) x).val = actOn g.val x.val

theorem RootFibres.inject (X : RootFibres B j₀ a w t) (ha : a ≠ 0) (ht : t ≠ 0)
    (i : Level w) : Function.Injective (X.transport i) := by
  intro x y e
  obtain ⟨b,hb⟩ := transitive (inv_ne_zero ht) x y
  have hb' : b = 1 := by
    apply cancel_root j₀ ha i (X.root i x)
    rw [← X.labels,hb,← e]
    exact (mul_one _).symm.trans (congrArg _ (map_one (constants j₀)).symm)
  rw [← hb,hb',rotate_one]
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheConnectedCoverAndItsCharactersFromGeometricTransport
section


/-! # Connectedness by Eisenstein and the canonical characters of the root covers -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

def RootFibres.covers {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] {z : R}
    (X : RootFibres B j₀ a w t) (ha : a ≠ 0) (ht : t ≠ 0)
    (hz : Irreducible z) (he : a = algebraMap R F z) : Covers B w t⁻¹ where
  perm := X.perm
  continuous := X.lc
  deck := X.deck
  power := X.power
  connected := by
    intro i x y
    obtain ⟨g,hg⟩ := transitive_parameter hz (NeZero.ne i.degree)
      (X.transport i x) (X.transport i y) ((X.root i x).trans (congrArg _ he))
      ((X.root i y).trans (congrArg _ he))
    exact ⟨X.generic g,X.inject ha ht i ((X.at_generic i x g).trans hg)⟩
  detects := by
    intro b c h
    apply inv_mul_eq_one.mp
    apply X.detects
    intro i x
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,← h]
    exact (X.perm i b).symm_apply_apply x

def characters (C : Covers B w t) (ht : t ≠ 0) : KummerTests B w where
  χ i :=
    { toFun := C.scalar ht i
      map_one' := C.one ht i
      map_mul' := C.mul ht i }
  lc i := by
    let x := point t i
    let l := Function.invFun (rotate x)
    have eq : C.scalar ht i = l ∘ (fun b ↦ C.perm i b x) := by
      funext b
      simp only [Function.comp_apply,C.on_fibre ht,l]
      exact ((Function.leftInverse_invFun (Covers.rotate_free ht x)) _).symm
    change IsLocallyConstant (C.scalar ht i)
    rw [eq]
    exact (C.continuous i x).comp l
  powers i j n h b := C.coherent ht b i j n h
  separates b h := C.injective ht (by
    rw [map_one]
    exact Subtype.ext (funext h))
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.GluingIndependentlyChosenFinitePullbacksOverThePuncturedDisc
section


/-! # From unrelated normal covers and permutation fibres to one disc diagram -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


variable {B : Type u} [Group B] [TopologicalSpace B]
    {U V : OpenNormalSubgroup H}

theorem RootFibres.glue [CompactSpace B] [CharZero K]
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] {z : R}
    (X : RootFibres B j₀ a w t) (hw : w.IsPrime)
    (ha : a ≠ 0) (ht : t ≠ 0) (hz : Irreducible z) (he : a = algebraMap R F z)
    (h : ∀ U, ∃ f : SingleCover.MapAt B U,
      SingleCover.fits X.special (sectionMap.comp (inertia w).subtype) X.generic loop U f) :
    Nonempty (DiscDiagram j₀ a w t sectionMap loop) := by
  let C := X.covers ha ht hz he
  let D := characters C (inv_ne_zero ht)
  have e (i) (b : B) (x : Fibre t⁻¹ i) :
      X.perm i b x = rotate x (D.χ i b) := C.on_fibre (inv_ne_zero ht) i b x
  have param : ∀ i : Level w, ∃ y : AlgebraicClosure F,
      y ^ i.degree = algebraMap F _ a ∧
      ∀ g : GK F, actOn g y = y * constants j₀ (D.χ i (X.generic g)).val.val.val := by
    intro i
    let x := point t⁻¹ i
    exact ⟨X.transport i x,X.root i x,fun g ↦ by rw [← X.at_generic,e,X.labels]⟩
  obtain ⟨f,hf,hs,hg⟩ := SingleCover.assemble D hw (D.onto param ha hz he) h
  refine ⟨⟨B,D,f,hf,X.generic,X.generic_cont,X.special,hs,hg,param,?_⟩⟩
  intro i
  let r := point t⁻¹ i
  refine ⟨r,fun g ↦ ?_⟩
  rw [← X.at_special i r g,e]
  rfl
end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
