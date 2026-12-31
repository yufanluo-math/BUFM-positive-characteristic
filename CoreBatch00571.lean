import CoreBatch00232
import BUFM.UniformTraces
import BUFM.NormalTransfer
import BUFM.FlatNeighborhood
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import CoreBatch00345
import BUFM.SpanningCharts
import BUFM.RealWeights
import BUFM.RealCharacter
import CoreBatch00111
import CoreBatch00115


-- Positive.TheRealSignAndAStableResidualAlgebraOnTheCurve
section


/-! # The distinguished sign and the residual adjoint action on one curve -/

noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar CompactSupport Jet Characters Induction Marked
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 5200000

variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {L : T → Type u} {m : Words U L J} {a : T}
    {z : Position ξ ι T J → S} {A : Raw w d ν z} {X : LocalValues L d ν}
    [Fintype T] [Fintype J] {p k h c loss : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] {b : Cells P → U}
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ} {n : ℕ}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
variable [IsTopologicalGroup U] [Finite ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

variable [IsAlgClosed C] [CharZero C] {places : ℕ}
    (hv : Function.Surjective v) (hW : ∀ i, Fintype.card (D.levels i).W = places)
    (he : AdicEquations m A.t X A.Y A.f) (ha : A.Y a = 1) (hk : limit K ≤ A.t.ker)

variable [CompactSpace U] {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)}
    {n₀ : T → ℕ} (Z₀ : LocalCharts X F₀ n₀)
    [IsAdicComplete (maximalIdeal S) S] [CharP (ResidueField S) p]
    {Λ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] [Fintype τ] [IsDomain S]
    {ψ : MvPowerSeries τ Λ →+* S} {rel : Finset (RingHom.ker ψ)}
    {deg : T → ℕ} {b₀ dim : ℕ}

omit [Finite Z] [IsAlgClosed C] [CharZero C] [CompactSpace U]
    [IsAdicComplete (maximalIdeal S) S] [CharP (ResidueField S) p] [IsDomain S] in
include D Y hw in
theorem real_direction :
    d.δ (A.t e).tag = -1 := by
  obtain ⟨j,hj⟩ := (Y.eventually_agree D.move hw).exists
  let M := D.levels j
  have ht := congrArg Point.tag (hj e)
  rw [Point.map_tag,Y.tags,M.over _ _ M.word] at ht
  rw [ht]
  exact (M.real M.arch).sign

end BUFM.SectionNine

end


noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar CompactSupport Jet Characters Induction Marked
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 5200000

variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {L : T → Type u} {m : Words U L J} {a : T}
    {z : Position ξ ι T J → S} {A : Raw w d ν z} {X : LocalValues L d ν}
    [Fintype T] [Fintype J] {p k h c loss : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] {b : Cells P → U}
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ} {n : ℕ}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
variable [IsTopologicalGroup U] [Finite ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

variable [IsAlgClosed C] [CharZero C] {places : ℕ}
    (hv : Function.Surjective v) (hW : ∀ i, Fintype.card (D.levels i).W = places)
    (he : AdicEquations m A.t X A.Y A.f) (ha : A.Y a = 1) (hk : limit K ≤ A.t.ker)

variable [CompactSpace U] {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)}
    {n₀ : T → ℕ} (Z₀ : LocalCharts X F₀ n₀)
    [IsAdicComplete (maximalIdeal S) S] [CharP (ResidueField S) p]
    {Λ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] [Fintype τ] [IsDomain S]
    {ψ : MvPowerSeries τ Λ →+* S} {rel : Finset (RingHom.ker ψ)}
    {deg : T → ℕ} {b₀ dim : ℕ}

include Y hw hd hW he ha hk hv in
theorem extract_stable_fibre (CA : Series.CommutativeAlgebra.{u}) (norm : Curves.Normalize.{u} p)
    (cv : Continuous v) (hm : ∀ i, n₀ i ≤ deg i + 2)
    (hb : ringKrullDim Λ = b₀) (hs : ringKrullDim S = dim)
    (h : ¬ A.Spanning (Ω.q.comp v) (algebraMap S (FractionRing S))) (hψ : Function.Surjective ψ)
    (base : ∀ z, ∃ y, ψ (MvPowerSeries.C τ Λ y) = (ν z).val)
    (det : Detects (ψ.comp (MvPowerSeries.C τ Λ)) A.t A.f (extras A.Y Z₀)) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (ρ : S →+* k)
      (V : Subalgebra k (Mat ι k)), V.toSubmodule < GeneralBUFM.positions k P ∧
      SubDual.Stable ((specialize d ρ ν).comp A.t) V ∧
      dim + places * archRank ρ (A.t e).mat V ≤
        b₀ + Fintype.card ι * Fintype.card J +
          (∑ i, deg i * (use_flags he Z₀).count ρ V i) +
            10 * (Fintype.card T + 1) * Fintype.card ι ^ 4 := by
  have ht (i : (Ω.q.comp v).ker) : (A.t i.val).tag = 1 := by
    have hh := congrArg Point.tag (Y.match_orig i.val)
    rw [Point.map_tag,Y.tags,show Ω.q (v i.val) = 1 from i.property,map_one] at hh
    exact hh
  obtain ⟨I⟩ := Lattice.has_tests
    (A := SubDual.imageAlgebra (Ω.q.comp v) ht (FractionRing S)) (representation A.t (Ω.q.comp v) ht) rfl
  obtain ⟨W,s,_,hv',_⟩ := Curves.through_prime (CA.pit S) norm (Ideal.bot_prime)
    (show I.a ∉ (⊥ : Ideal S) from I.nz)
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective W.D (FractionRing W.D))).mpr hv'
  haveI := (CA.complete Λ τ).1
  obtain ⟨rel,hr⟩ := Jet.exists_full (RingHom.ker ψ)
  choose y hy using hψ
  let Q : Chart ψ rel := ⟨y,hy,hr⟩
  exact ⟨ResidueField W.D,inferInstance,inferInstance,(residue W.D).comp s,_,
    proper_curve h I hn,
    SubDual.stable_fibre (K := FractionRing W.D) (r := (specialize d s ν).comp A.t)
      (μ := induced ((residue W.D).comp s) ν) (Ω.q.comp v) (fun i ↦ ht i)
      residue_surjective (fun _ ↦ rfl),
    tower_dimension D Y hw hd hv hW he ha hk Z₀ Q I CA cv hm hb hs hn base det⟩


end BUFM.SectionNine

end
end


-- Positive.DescendingTheStableAlgebraWithTheEstimateOnItsDimension
section



/-! # Keeping the entire adjoint action when the coefficient ring changes -/

noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar CompactSupport Jet Characters Induction Marked
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 5200000

variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {L : T → Type u} {m : Words U L J} {a : T}
    {z : Position ξ ι T J → S} {A : Raw w d ν z} {X : LocalValues L d ν}
    [Fintype T] [Fintype J] {p k h c loss : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] {b : Cells P → U}
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ} {n : ℕ}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
variable [IsTopologicalGroup U] [Fintype ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

variable [IsAlgClosed C] [CharZero C] {places : ℕ}
    (hv : Function.Surjective v) (hW : ∀ i, Fintype.card (D.levels i).W = places)
    (he : AdicEquations m A.t X A.Y A.f) (ha : A.Y a = 1) (hk : limit K ≤ A.t.ker)

variable [CompactSpace U] {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)}
    {n₀ : T → ℕ} (Z₀ : LocalCharts X F₀ n₀)
    [IsAdicComplete (maximalIdeal S) S] 
    {Λ τ : Type u} [CommRing Λ] [IsLocalRing Λ]
    [IsDomain S]
    {deg : T → ℕ} {b₀ dim : ℕ}

open Series
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) p]
    {o : O →+* S} {ω : Z →* Oˣ} {φ : MvPowerSeries (Position ξ ι T J) Λ →+* S}
    {c₀ : Position ξ ι T J → Λ} [Fintype (Cells P)]

include Y hw hd hW he ha hk hv in
theorem finite_stable_fibre (CA : CommutativeAlgebra.{u}) (norm : Curves.Normalize.{u} p)
    (cv : Continuous v) (hm : ∀ i, n₀ i ≤ deg i + 2)
    (hb : ringKrullDim O = b₀) (hs : ringKrullDim S = dim)
    (ho : Function.Surjective ((residue S).comp o)) (hω : ∀ z, o (ω z).val = (ν z).val)
    (hp : Function.Surjective φ)
    (hC : Z₀.FiniteChart o (φ.comp (MvPowerSeries.C (Position ξ ι T J) Λ)))
    (hc : ∀ i, φ (translated c₀ i) = record w A.t A.Y A.f i)
    (bad : ∀ b : Cells P → U, (∀ i, Ω.q (v (b i)) = 1) → A.basisElement b = 0) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (ρ : S →+* k)
      (V : Subalgebra k (Mat ι k)), V.toSubmodule < GeneralBUFM.positions k P ∧
      SubDual.Stable ((specialize d ρ ν).comp A.t) V ∧
      dim + places * archRank ρ (A.t e).mat V ≤
        b₀ + Fintype.card ι * Fintype.card J +
          (∑ i, deg i * (use_flags he Z₀).count ρ V i) +
            10 * (Fintype.card T + 1) * Fintype.card ι ^ 4 := by
  obtain ⟨W,π,hπ,c,hp',hx⟩ := generated_ring CA ho (table w A.t A.f (extras A.Y Z₀))
  haveI := toward_finite W.f
  haveI := toward_finite W.c
  haveI := Primes.charp_over (p := p) W.c
  let μ := induced W.c ω
  have hf (z) : W.f (μ z).val = (ν z).val := (W.base _).trans (hω z)
  obtain ⟨z',B,X',G',C',H,he'⟩ := descend_table W.inj hf Z₀ hw he (fun i ↦ ⟨_,hx i⟩)
  obtain ⟨Y'⟩ := H.toDescends.origin hf Y hv
  have hs' : ringKrullDim W.A = dim :=
    (H.finite_dim W.inj hf (b := o) (fun _ ⟨y,hy⟩ ↦ ⟨_,(W.base y).trans hy⟩) hp hC hc).symm.trans hs
  have hh := H.nonspanning W.inj hf (K := FractionRing W.A) Y' bad
  have det := from_table (r := B.t) (g := B.f) (Z₀ := extras B.Y C') (c := c) hp' w id
    (fun i ↦ W.inj ((hx i).trans (H.table_map hf i).symm))
  have base (z) : ∃ y, π (MvPowerSeries.C _ O y) = (μ z).val :=
    ⟨(ω z).val, (DFunLike.congr_fun hπ (ω z).val).symm⟩
  let D' := Tower.descend W.inj hf H.old D
  obtain ⟨k,_,_,ρ,V,hV,hV',hr⟩ := extract_stable_fibre D' Y' hw hd hv hW he'
    (H.toDescends.anchor W.inj hf ha) (H.toDescends.kernel W.inj hf hk) C'
    CA norm cv hm hb hs' hh hp' base det
  obtain ⟨r,rfl⟩ := extend_residue (W.surj_res ho) ρ
  refine ⟨k,inferInstance,inferInstance,r,V,hV,?_,?_⟩
  · intro x Z hZ
    have h := hV' x Z hZ
    rw [MonoidHom.comp_apply,← H.rep x]
    exact h
  simp only [H.arch hf r V e,H.flag_rank hf r V he he'] at hr
  exact hr


end BUFM.SectionNine

end
end


-- Positive.ACommonSubsequenceAtAllFinitePrecisions
section


/-! # Simultaneous approximation on the finite power quotients -/
noncomputable section
namespace BUFM.Patch.System
open Marked Filter Topology IsLocalRing
universe u
variable {G I₀ : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Finite I₀] {s : I₀ → G}
variable {S V ι : Type u} [CommRing S] [CommRing V] [Algebra S V]
    [Fintype ι] [DecidableEq ι]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)]
    {I : ℕ → Ideal S} {T : System V ι I}
    {n : ℕ} {t : G → V}

set_option maxHeartbeats 1950000

theorem diagonal_subsequence (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ j in track, P k j) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ k, ∀ᶠ j in atTop, P k (a j) := by
  have he (k m : ℕ) : ∃ j, m < j ∧ ∀ l ∈ Finset.range k, P l j := by
    exact (((eventually_gt_atTop m).filter_mono track_le).and
      ((eventually_all_finset _).mpr fun l _ ↦ h l)).exists
  choose s hs ht using he
  let a : ℕ → ℕ := Nat.rec 0 fun k j ↦ s (k+1) j
  refine ⟨a,strictMono_nat_of_lt_succ (fun k ↦ hs (k+1) (a k)),fun k ↦ ?_⟩
  filter_upwards [eventually_gt_atTop k] with j hj
  cases j with
  | zero => omega
  | succ j => exact ht _ _ _ (Finset.mem_range.mpr hj)

theorem common_at_finite_range {X Y : Type*} (f : X → Y) (hf : (Set.range f).Finite)
    (P : ℕ → X → Prop) (he : ∀ j x y, f x = f y → P j y → P j x)
    (hp : ∀ x, ∀ᶠ j in track, P j x) :
    ∀ᶠ j in track, ∀ x, P j x := by
  haveI := hf.to_subtype
  choose s hs using fun y : Set.range f ↦ y.property
  have ht : ∀ᶠ j in track, ∀ y, P j (s y) := eventually_all.mpr (fun y ↦ hp (s y))
  filter_upwards [ht] with j hj x
  exact he j x _ (hs ⟨f x,x,rfl⟩).symm (hj _)

end BUFM.Patch.System

end

noncomputable section
namespace BUFM.Patch.System
open Marked Filter Topology IsLocalRing
universe u
variable {G I₀ : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Finite I₀] {s : I₀ → G}
variable {S V ι : Type u} [CommRing S] [CommRing V] [Algebra S V]
    [Fintype ι] [DecidableEq ι]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)]
    {I : ℕ → Ideal S} {T : System V ι I}
    {n : ℕ} {t : G → V}

set_option maxHeartbeats 1950000

def Simultaneous (T : System V ι I) (t : G → V) (k j : ℕ) : Prop :=
  ∀ g, ∃ a : I j ≤ maximalIdeal S ^ k,
    descend a (T.act j (t g)) = proj (maximalIdeal S ^ k) (T.op (t g))

theorem Traces.one_precision (h : T.Traces t n)
    (Z : RestrictedBurnside.{u}) (hs : Generates s) (k : ℕ) :
    ∀ᶠ j in track, Simultaneous T t k j := by
  haveI : Finite (S ⧸ maximalIdeal S) := ‹Finite (ResidueField S)›
  haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal S)) k
  let B := Matrix ι ι (S ⧸ maximalIdeal S ^ k)
  have ht := power_lc Z hs (Nat.factorial_pos (width B n))
  unfold Simultaneous
  apply common_at_finite_range _ ht.range_finite
  · intro j x y he h₀
    obtain ⟨a,ha⟩ := h₀
    obtain ⟨c,hc⟩ := h.recurrence j
    have e₁ := (hc.change (descend a)).recurs.uniform ((h.lc j).comp (descend a)) he
    obtain ⟨j',⟨b,hb⟩,⟨d,hd⟩⟩ := ((T.matches_op (t x) k).and (T.matches_op (t y) k)).exists
    obtain ⟨c',hc'⟩ := h.recurrence j'
    have e₂ := (hc'.change (descend b)).recurs.uniform ((h.lc j').comp (descend b)) he
    exact ⟨a,e₁.trans (ha.trans ((hb.symm.trans (e₂.trans hd)).symm))⟩
  · exact fun x ↦ T.matches_op (t x) k

theorem Traces.moving_subsequence (h : T.Traces t n)
    (Z : RestrictedBurnside.{u}) (hs : Generates s)
    {a : ℕ → ℕ} (hk : ∀ k, ∀ᶠ j in atTop, Simultaneous T t k (a j))
    {g : G} {x : ℕ → G} (hx : Tendsto x atTop (𝓝 g)) (k : ℕ) :
    ∀ᶠ j in atTop, ∃ b : I (a j) ≤ maximalIdeal S ^ k,
      descend b (T.act (a j) (t (x j))) = proj (maximalIdeal S ^ k) (T.op (t g)) := by
  have hl := h.locally_constant Z hs k
  filter_upwards [hk k,hx.eventually (hl.eventually_eq g)] with j hj he
  obtain ⟨b,hb⟩ := hj (x j)
  exact ⟨b,hb.trans he⟩

end BUFM.Patch.System

end
end


-- Positive.OneSubsequenceForBothCharactersAndAllMovingWords
section


/-! # A simultaneous subsequence for both actions and every converging sequence of words -/
noncomputable section
namespace BUFM.Patch.System
open Marked Filter Topology IsLocalRing
universe u
variable {G I₀ : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Finite I₀] {s : I₀ → G}
variable {S V ι : Type u} [CommRing S] [CommRing V] [Algebra S V]
    [Fintype ι] [DecidableEq ι]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)]
    {I : ℕ → Ideal S} {T : System V ι I}
    {n : ℕ} {t : G → V}

set_option maxHeartbeats 1950000

/-- One strictly increasing sequence, independent of the precision,
the word and the choice of old diagonal character. -/
theorem Traces.two_limits {T' : System V ι I} (h : T.Traces t n)
    (h' : T'.Traces t n) (Z : RestrictedBurnside.{u}) (hs : Generates s) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ k, ∀ᶠ j in atTop, Simultaneous T t k (a j) ∧ Simultaneous T' t k (a j)) ∧
      ∀ (g : G) (x : ℕ → G), Tendsto x atTop (𝓝 g) → ∀ k : ℕ,
        ∀ᶠ j in atTop, ∃ b : I (a j) ≤ maximalIdeal S ^ k,
          descend b (T.act (a j) (t (x j))) = proj (maximalIdeal S ^ k) (T.op (t g)) ∧
          descend b (T'.act (a j) (t (x j))) = proj (maximalIdeal S ^ k) (T'.op (t g)) := by
  obtain ⟨a,ha,hk⟩ := diagonal_subsequence
    (fun k j ↦ Simultaneous T t k j ∧ Simultaneous T' t k j)
    (fun k ↦ (h.one_precision Z hs k).and (h'.one_precision Z hs k))
  refine ⟨a,ha,hk,fun g x hx k ↦ ?_⟩
  have h₁ := h.moving_subsequence Z hs (a := a) (fun l ↦ (hk l).mono fun _ h ↦ h.1) hx k
  have h₂ := h'.moving_subsequence Z hs (a := a) (fun l ↦ (hk l).mono fun _ h ↦ h.2) hx k
  filter_upwards [h₁,h₂] with j hj hj'
  obtain ⟨b,hb⟩ := hj
  obtain ⟨_,hb'⟩ := hj'
  exact ⟨b,hb,hb'⟩

end BUFM.Patch.System

end
end


-- Positive.NormalDescentAtTheContractionOfAPrime
section




/-! # Normality descends at a contraction along a flat map -/

noncomputable section
namespace BUFM.Geometry
open IsLocalRing IsFractionRing
universe u v
variable {R S : Type u} [CommRing R] [CommRing S]
/-- Descent of a normal local domain, with explicit contraction of
the principal ideal generated by a denominator. -/
theorem NormalLocal.descend [Algebra R S] [Module.FaithfullyFlat R S] [IsLocalRing R]
    (h : NormalLocal S) : NormalLocal R := by
  obtain ⟨_,hS,hc⟩ := h
  have hi : Function.Injective (algebraMap R S) := by
    intro a b he
    apply sub_eq_zero.mp
    change a - b ∈ (⊥ : Ideal R)
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) ⊥,Ideal.map_bot,
      Ideal.mem_comap,map_sub,he,sub_self]
    exact zero_mem _
  haveI : IsDomain R := Function.Injective.isDomain _ hi
  refine ⟨inferInstance,inferInstance,(isIntegrallyClosed_iff (FractionRing R)).2 ?_⟩
  intro x hx
  let q := (algebraMap S (FractionRing S)).comp (algebraMap R S)
  have hq : Function.Injective q := (IsFractionRing.injective S (FractionRing S)).comp hi
  let j : FractionRing R →+* FractionRing S := IsFractionRing.lift hq
  have hj (a : R) : j (algebraMap R (FractionRing R) a) = q a :=
    IsFractionRing.lift_algebraMap hq a
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.map_of_comp_eq (algebraMap R S) j
      (RingHom.ext fun a ↦ (hj a).symm) hx)
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (A := R) x
  have hb' := (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
    (nonZeroDivisors.ne_zero hb)
  have hp : algebraMap R S a = algebraMap R S b * y := by
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul,hy]
    change q a = q b * j x
    rw [← hj,← hj,← map_mul,(div_eq_iff hb').mp e,mul_comm]
  have hdiv : b ∣ a := by
    rw [← Ideal.mem_span_singleton,← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S)
      (Ideal.span {b}),Ideal.mem_comap,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
    exact ⟨y,hp⟩
  obtain ⟨z,hz⟩ := hdiv
  refine ⟨z,?_⟩
  rw [← e,eq_div_iff hb',hz,map_mul,mul_comm]

end BUFM.Geometry

end


noncomputable section
namespace BUFM.Geometry
open IsLocalRing IsFractionRing
universe u v
variable {R S : Type u} [CommRing R] [CommRing S]

theorem NormalLocal.at_contraction (f : R →+* S) (hf : Flat f)
    (Q : Ideal S) [Q.IsPrime] (h : NormalLocal (Localization.AtPrime Q)) :
    NormalLocal (Localization.AtPrime (Q.comap f)) := by
  letI := f.toAlgebra
  haveI : Module.Flat R S := hf
  haveI : IsLocalHom (algebraMap (Localization.AtPrime (Q.under R))
      (Localization.AtPrime Q)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom (Q.under R) Q (algebraMap R S) Ideal.LiesOver.over
  haveI : Module.FaithfullyFlat (Localization.AtPrime (Q.under R)) (Localization.AtPrime Q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact NormalLocal.descend (R := Localization.AtPrime (Q.under R)) h

end BUFM.Geometry

end
end


-- Positive.NormalityOfTheSpanningLocusInTheIncidenceScheme
section




/-! # Normal local rings in the actual affine opens of the incidence space -/

noncomputable section
namespace BUFM.Incidence
open Topology Set PrimeSpectrum
universe u v
variable {R : Type u} [CommRing R]
    {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {x y z : X} {P Q : Ideal R} {d : ℕ}
variable {S T : Type u} [CommRing S] [CommRing T] {I J : Ideal T}
open IsLocalRing

variable {A : Projection R X} {x : X}
variable {V : X → Prop} {U : Ideal R → Prop}


open Geometry
set_option maxHeartbeats 2000000
/-- Normality in the actual affine open at each spanning
generization of the closed flag. -/
theorem CompletedChart.normal_generization (L : CompletedChart A x V U d)
    (H : LocalDimensions.{u}) (hx : IsClosed ({x} : Set X))
    (hy : y ⤳ x) (hv : V y) :
    ∃ p : PrimeSpectrum L.D.S, L.D.incl p = y ∧
      NormalLocal (Localization.AtPrime p.asIdeal) := by
  let N := L.D.localMap H hx
  obtain ⟨a,_,rfl⟩ := N.lift hy
  have h := L.normal _ (Formal.contains a) (L.pulls a hv)
  obtain ⟨e⟩ := FlatCut.at_inverse_image L.I a.asIdeal
  refine ⟨PrimeSpectrum.comap L.D.c a,rfl,?_⟩
  exact NormalLocal.at_contraction L.D.c (H.flat (L.D.maximal hx) L.D.completes)
    a.asIdeal (h.transfer e)

end BUFM.Incidence

end


noncomputable section
namespace BUFM.Incidence
open Topology Set PrimeSpectrum
universe u v
variable {R : Type u} [CommRing R]
    {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {x y z : X} {P Q : Ideal R} {d : ℕ}
variable {S T : Type u} [CommRing S] [CommRing T] {I J : Ideal T}
open IsLocalRing

variable {A : Projection R X} {x : X}
variable {V : X → Prop} {U : Ideal R → Prop}


open Geometry
set_option maxHeartbeats 2000000

open TopologicalSpace

/-- Once completed charts are supplied at all closed flags, every
point of the spanning locus has a normal local ring in an affine
open containing it. -/
theorem normal_on_spanning [NoetherianSpace X] [T0Space X]
    (H : LocalDimensions.{u})
    (charts : ∀ z, IsClosed ({z} : Set X) → Nonempty (CompletedChart A z V U d))
    (hv : V y) :
    ∃ z, IsClosed ({z} : Set X) ∧ y ⤳ z ∧
      ∃ (L : CompletedChart A z V U d) (p : PrimeSpectrum L.D.S),
        L.D.incl p = y ∧ NormalLocal (Localization.AtPrime p.asIdeal) := by
  obtain ⟨z,hz,hc⟩ := closed_specialization y
  obtain ⟨L⟩ := charts z hc
  exact ⟨z,hc,hz,L,L.normal_generization H hc hz hv⟩

end BUFM.Incidence

end
end


-- Positive.ActionOnOneFixedBlockOfAWeightedTrace
section


/-! # The effect of conjugation on a fixed block of a central form -/
noncomputable section
namespace BUFM.Dual
open Matrix Pattern Characters
variable {ι K R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {P : ι → ι → Prop} {U : (Mat ι R)ˣ} {π : Equiv.Perm ι}
    {o : ι} {l : ι → K}
set_option maxHeartbeats 1900000

theorem fixed_line_action {w : Form ι R} (hl : Labels P l) (hw : Central P w)
    (hc : InCoset P π U.val) (ho : l (π o) = l o) :
    w (U.val * E R o o * U.inv) = weights w o := by
  obtain ⟨V,hv,hv',he⟩ := hc
  have h1 : (perm π : Mat ι R) * U.inv = V.inv := by
    have hz := congrArg (fun Y ↦ V.inv * Y) U.val_inv
    simp only [he,← Matrix.mul_assoc,V.inv_val,one_mul,mul_one] at hz
    exact hz
  have h2 : U.inv = perm π.symm * V.inv := by
    rw [← h1,← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp (perm_reverse (R := R) π),one_mul]
  have h3 : perm π * E R o o * perm π.symm = E R (π o) (π o) := by
    ext i j
    obtain ⟨i,rfl⟩ := π.surjective i
    obtain ⟨j,rfl⟩ := π.surjective j
    rw [perm_entry]
    simp [E,Matrix.stdBasisMatrix]
  have h4 : U.val * E R o o * U.inv = V.val * E R (π o) (π o) * V.inv := by
    rw [he,h2,← h3]
    simp only [Matrix.mul_assoc]
  rw [h4,hw.conj hl.order hv hv' (onE (hl.order.refl _))]
  obtain ⟨ha,hb⟩ := (hl.iff _ _).mp ho
  exact weight_eq hw _ _ ha hb

end BUFM.Dual

end
end


-- Positive.InflationOfTheRealFixedBlockFromTheCyclotomicFactor
section



/-! # Descent of the fixed block at two as a locally constant cocycle -/
noncomputable section
namespace BUFM.Dual
open Matrix Pattern Characters
universe u v
variable {ι K : Type*} {R : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    {P : ι → ι → Prop} {U : (Mat ι R)ˣ} {π : Equiv.Perm ι}
    {o : ι} {l : ι → K}
set_option maxHeartbeats 1900000


open CompactSupport
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {C : Type v} [Group C]
    [TopologicalSpace C] 
theorem descends_from_product (e : Γ →* R) (f : Γ × C → R)
    (hc : IsLocallyConstant f)
    (hz : ∀ g h : Γ × C, f (g*h) = f g + e g.1 * f h)
    (c : C) (hC : ∀ z : C, z = 1 ∨ z = c) (hr : f (1,c) = 0) :
    ∃ z : Γ → R, Z₁ (scale R e) z ∧ ∀ g : Γ × C, f g = z g.1 := by
  let z : Γ → R := fun x ↦ f (x,1)
  refine ⟨z,⟨hc.comp_continuous (f := fun x : Γ ↦ (x,(1:C))) (by fun_prop),?_⟩,?_⟩
  · intro x y
    change f (x,1) + e x * f (y,1) - f (x*y,1) = 0
    have h := hz (x,1) (y,1)
    simp only [Prod.mk_mul_mk,one_mul] at h
    exact sub_eq_zero.mpr h.symm
  · rintro ⟨x,y⟩
    rcases hC y with rfl|h
    · rfl
    · subst y
      simpa only [Prod.mk_mul_mk,mul_one,one_mul,hr,mul_zero,add_zero] using hz (x,1) (1,c)

end BUFM.Dual

end

noncomputable section
namespace BUFM.Dual
open Matrix Pattern Characters
universe u v
variable {ι K : Type*} {R : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    {P : ι → ι → Prop} {U : (Mat ι R)ˣ} {π : Equiv.Perm ι}
    {o : ι} {l : ι → K}
set_option maxHeartbeats 1900000


open CompactSupport
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {C : Type v} [Group C]
    [TopologicalSpace C] 
/-- The actual cocycle of a fixed block is inflated from the
cyclotomic factor. No division by two is involved. The adjoint sign
and the Tate sign cancel at the real place. -/
theorem real_fixed_inflation [IsLocalRing R] [DecidableEq C]
    (e : Γ →* R) (c : C) (hC : ∀ z : C, z = 1 ∨ z = c)
    (hl : Labels P l) (s : Γ × C → Equiv.Perm ι)
    (V : Γ × C → (Mat ι R)ˣ) (hv : ∀ g, InCoset P (s g) (V g).val)
    (hf : ∀ g, l (s g o) = l o)
    (ho : s (1,c) o = o) (hs : (V (1,c)).valᵀ = (V (1,c)).val)
    (hb : (IsLocalRing.residue R).mapMatrix (V (1,c)).val = perm (s (1,c)))
    (z : Γ × C → Form ι R) (hz : ∀ g, Central P (z g)) (hc : IsLocallyConstant z)
    (hd : ∀ g h : Γ × C, ∀ X, On P X →
      z (g*h) X = z g X + e g.1 *
        z h ((V g).val * (if g.2 = 1 then X else Xᵀ) * (V g).inv))
    (m : Form ι R)
    (hr : ∀ X, On P X → z (1,c) X = m ((V (1,c)).val * Xᵀ * (V (1,c)).inv) - m X) :
    ∃ b : Γ → R, Z₁ (scale R e) b ∧ ∀ g : Γ × C, weights (z g) o = b g.1 := by
  apply descends_from_product e (fun g ↦ weights (z g) o)
    (hc.comp (fun w ↦ weights w o)) _ c hC
  · exact real_component hl.order (hv _) ho hs (V (1,c)).val_inv hb (hz _) hr
  intro g h
  have he : (E R o o)ᵀ = E R o o := by
    ext i j
    simp [E,Matrix.stdBasisMatrix,and_comm]
  have ha := hd g h (E R o o) (onE (hl.order.refl _))
  rw [he,ite_self,fixed_line_action hl (hz h) (hv g) (hf g)] at ha
  exact ha

end BUFM.Dual

end
end


-- Positive.ExactOrdersWithOrdinaryInvariantsAtEveryRealPlace
section


/-! # Exact order of the framed tangent module for any stable subalgebra -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (old aux infinity Markers Variables)
variable {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]

/-- The contribution of each real place is its ordinary zeroth
cohomology divided by the order of its degree-one cohomology.
The equality is written without division. -/
theorem product_at_all_real_places (u : (T ⊕ J ⊕ W) → ℕ) {m b n : ℕ} (d e : W → ℕ)
    (ht : ∀ a, u (old a) = m) (hj : ∀ j, u (aux j) = m * b ^ n)
    (hw : ∀ i, u (infinity i) * d i = e i * m) :
    (∏ v, u v) * (∏ i, d i) =
      m ^ Fintype.card (T ⊕ J ⊕ W) * b ^ (n * Fintype.card J) * (∏ i, e i) := by
  have h : (∏ i, u (infinity i)) * (∏ i, d i) = (∏ i, e i) * m ^ Fintype.card W := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [hw]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  have he :
      (∏ v, u v) = (∏ a, u (old a)) * ((∏ j, u (aux j)) * ∏ i, u (infinity i)) := by
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  rw [he,mul_assoc,mul_assoc,h]
  rw [Fintype.card_sum,Fintype.card_sum,pow_add,pow_add,pow_mul]
  simp_rw [ht,hj,Finset.prod_const,Finset.card_univ,mul_pow]
  simp only [mul_assoc,mul_comm,mul_left_comm]

end BUFM.SubDual

end

noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (old aux infinity Markers Variables)
variable {ι G T J W B : Type u} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
    [CommRing B] {C : Subalgebra B (Mat ι B)} {Ω : Places G (T ⊕ J ⊕ W)} {A : Action G ↥C}

variable [Fintype T] [Fintype J] [Fintype W] {Z : Type u} [AddCommGroup Z] {D : Action G Z}
    {tr : Trace (W := Z) Ω} [Finite B] {r : LocalMatrices Ω ι B}

/-- The exact framed formula for any stable subalgebra. In particular
the H⁰ factor at a real place is the whole invariant group. -/
theorem tangent_exact (gw : GreenbergWiles A D Ω tr)
    (hc : IsLocallyConstant A)
    (ha : ∀ j, AdjointThrough (A.comp (Ω.i (aux j))) (MonoidHom.id _) (r.ρ j))
    (hp : ∀ j, r.ρ j (r.s.τ j) = 1 + aeval (r.ρ j (r.s.φ j)) (r.f j))
    (hj : ∀ j, Nat.card (markParams A r j) =
      Nat.card ↥C * Nat.card B ^ Fintype.card ι)
    (a : T) :
    Nat.card (Tangent A r a) * Nat.card (invariants (dual A D)) *
      (∏ i : W, Nat.card (invariants (A.comp (Ω.i (infinity i))))) =
    Nat.card (dualClasses A D Ω tr (localChoices A r)) *
      Nat.card B ^ (Fintype.card ι * Fintype.card J) *
        (∏ i : W, Nat.card (classes (A.comp (Ω.i (infinity i)))
          (cocycles (A.comp (Ω.i (infinity i)))))) := by
  let t := Fintype.card (T ⊕ J ⊕ W)
  let M := Nat.card ↥C
  let Y := Nat.card (dualClasses A D Ω tr (localChoices A r))
  let b := Nat.card B
  let e := Fintype.card ι * Fintype.card J
  let u := fun v ↦ Nat.card (atSlot A r v).E
  have h := gw.framed hc (allowed A r) (parameters hc ha hp) (first_frame A r a)
  let d := fun i : W ↦ Nat.card (invariants (A.comp (Ω.i (infinity i))))
  let c := fun i : W ↦ Nat.card (classes (A.comp (Ω.i (infinity i)))
    (cocycles (A.comp (Ω.i (infinity i)))))
  have hw (i : W) : u (infinity i) * d i = c i * M := by
    apply count_invariants (A := A.comp (Ω.i (infinity i)))
      (C := cocycles (A.comp (Ω.i (infinity i))))
    rintro _ ⟨x,rfl⟩
    exact coboundary (A := A.comp (Ω.i (infinity i))) (hc.comp_continuous (Ω.cont _)) x
  have he := product_at_all_real_places u (m := M) (b := b) (n := Fintype.card ι)
    d c (fun _ ↦ rfl) hj hw
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.card_pos (α := ↥C)) t)
  have h₁ : Nat.card (Tangent A r a) * Nat.card (invariants (dual A D)) *
      Nat.card ↥C ^ t = Y * ∏ v, u v := h
  rw [mul_right_comm, h₁,mul_assoc,he]
  change Y * (M ^ t * b ^ e * (∏ i, c i)) = Y * b ^ e * (∏ i, c i) * M ^ t
  simp only [mul_assoc,mul_comm,mul_left_comm]

end BUFM.SubDual

end
end


-- Positive.TheGeneralTangentIdentityAppliedToTheChosenArithmeticPoint
section



/-! # The real cohomology factors for the actual chosen subalgebra -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

variable [Finite Z] [Finite B] (w : Stable r U) (P : Projector ι B) [lnk : Linked P U]
    (hU : ∀ x, representation r E.q E.tags x ∈ U)

include hU P lnk in
/-- The formula applied to the actual local matrices. The algebra may
change with the coefficient point. -/
theorem site_exact (gw : Polar.DualityData ε tr) (a : T) :
    Nat.card (Tangent w.action (locals H) a) *
      Nat.card (invariants (dual w.action (cyclo (Additive Cˣ) ε b))) *
      (∏ i : W, Nat.card (invariants (w.action.comp (Ω.i (infinity i))))) =
    Nat.card (dualClasses w.action (cyclo (Additive Cˣ) ε b) Ω tr
      (localChoices w.action (locals H))) *
      Nat.card B ^ (Fintype.card ι * Fintype.card J) *
      (∏ i : W, Nat.card (classes (w.action.comp (Ω.i (infinity i)))
        (cocycles (w.action.comp (Ω.i (infinity i)))))) := by
  have hc := w.continuous H.continuous
  have he (x : U) : p^b • x = 0 := by
    apply Subtype.ext
    ext i j
    exact H.precision.bound _
  have hg := (gw.duality _ _ hc he).2.1
  have h (j : J) := local_spec H E w P hU j
  have ha (j : J) : AdjointThrough (w.action.comp (Ω.i (aux j))) (MonoidHom.id _)
      ((locals H).ρ j) :=
    fun g X ↦ (h j).action_eq H.precision.nontrivial (fun _ ↦ rfl) g X
  have hj (j : J) : Nat.card (markParams w.action (locals H) j) =
      Nat.card ↥U * Nat.card B ^ Fintype.card ι :=
    (h j).order H.precision (linked_order P U) (fun _ ↦ rfl)
  exact tangent_exact (r := locals H) hg hc ha (fun j ↦ (h j).polynomial) hj a

end BUFM.SubDual

end
end


-- Positive.TheResidualInvolutionOfAStableImageAlgebra
section


/-! # From stability for the adjoint action to the residual involution -/

noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar SectionNine GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι T k E F : Type u} [Fintype ι] [DecidableEq ι]
    [Field k] [Field E] [Field F] {σ : Equiv.Perm ι} {P : ι → ι → Prop}
    {G : T → BUFM.Flags.Chart ι k} {d : T → ℕ} {deg main gap : ℕ}

variable {S : Type u} [CommRing S] [IsLocalRing S] (f : ResidueField S →+* E)
    (V : Subalgebra E (Mat E ι))


variable {U Z : Type u} [Group U] [Group Z] [IsNoetherianRing S]
    {D : Symmetry P Z} {ν : Z →* Sˣ}
theorem residual_involution (r : U →* Point D ν) (e : U)
    (hs : Function.Involutive σ)
    (hx : (residue S).mapMatrix (r e).mat.val = Pattern.perm σ)
    (hd : D.δ (r e).tag = -1)
    (hw : SubDual.Stable ((specialize D (f.comp (residue S)) ν).comp r) V) :
    ∀ X ∈ V, Pattern.perm σ * Xᵀ * Pattern.perm σ ∈ V := by
  let x := (r e).mat
  have hy : (residue S).mapMatrix x.inv = Pattern.perm σ := by
    have he : σ.symm = σ := Equiv.ext fun i ↦ (σ.symm_apply_eq.mpr (hs i).symm)
    have hp := Pattern.perm_reverse (R := ResidueField S) σ
    rw [he] at hp
    rw [← one_mul ((residue S).mapMatrix x.inv),← hp,Matrix.mul_assoc,← hx,← map_mul,
      x.val_inv,map_one,mul_one]
  have h₁ : (f.comp (residue S)).mapMatrix x.val = Pattern.perm σ :=
    (congrArg f.mapMatrix hx).trans (perm_map f _)
  have h₂ : (f.comp (residue S)).mapMatrix x.inv = Pattern.perm σ :=
    (congrArg f.mapMatrix hy).trans (perm_map f _)
  intro X hX
  let a := specialize D (f.comp (residue S)) ν (r e)
  have h := hw e X hX
  change a.mat.val * a.parity X * a.mat.inv ∈ V at h
  rw [Point.parity_neg (show D.δ a.tag = -1 from hd)] at h
  change (f.comp (residue S)).mapMatrix x.val * (-Xᵀ) *
    (f.comp (residue S)).mapMatrix x.inv ∈ V at h
  rw [h₁,h₂,Matrix.mul_neg,Matrix.neg_mul] at h
  simpa only [neg_neg] using V.neg_mem h

end BUFM.SectionTen

end
end
