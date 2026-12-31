import FrameIdeal
import BUFM.MovingTraces
import BUFM.PieceLaws
import CoreBatch00524
import CoreBatch00635
import CoreBatch00485
import BUFM.Component
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import BUFM.PieceDimension
import BUFM.GramBasis
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import BUFM.UniformTraces
import CoreBatch00571
import BUFM.FinitePatch
import CoreBatch00660
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CoreBatch00621
import CoreBatch00300
import CoreBatch00154


-- FrameOperators
section



/-! # Restricting the finite levels and their common limit to the positive words -/

noncomputable section
namespace BUFM.Patch.System
open MvPolynomial IsLocalRing FirstFrame Filter
universe u
variable {G J S κ : Type u} [CommRing S] [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    (T : System (MvPolynomial (G ⊕ J) S) κ I)

/-- The cofinal ideals, matrix bases and finite quotients are unchanged. -/
def tracesOnly : System (MvPolynomial G S) κ I where
  cofinal := T.cofinal
  act i := (T.act i).comp (words S G J)
  scalar i s := by
    change T.act i (words S G J (C s)) = _
    rw [words_C]
    exact T.scalar i s

theorem op_tracesOnly : T.tracesOnly.op = T.op.comp (words S G J) := by
  apply RingHom.ext
  intro x
  apply matrix_eq_of_precisions (maximalIdeal S)
  intro k
  obtain ⟨i,⟨a,ha⟩,⟨b,hb⟩⟩ :=
    ((T.tracesOnly.matches_op x k).and (T.matches_op (words S G J x) k)).exists
  exact ha.symm.trans hb

variable [Group G] [TopologicalSpace G] {n : ℕ}

omit [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)] in

theorem words_traces (h : T.Traces (fun g ↦ X (.inl g)) n) :
    T.tracesOnly.Traces X n := by
  have ei (i : ℕ) : (T.tracesOnly.act i) ∘ X = (T.act i) ∘ (fun g ↦ X (.inl g)) := by
    funext g
    change T.act i (words S G J (X g)) = _
    rw [words_X]; rfl
  constructor
  · intro i; rw [ei]; exact h.recurrence i
  intro i; rw [ei]; exact h.lc i
end BUFM.Patch.System
end

end


-- FrameLaws
section




/-! # Signed identities descend along the zero first frame -/
noncomputable section
namespace BUFM.Patch.FirstFrame
open MvPolynomial Polar
universe u
variable {S J κ : Type u} [CommRing S] [Fintype κ] [DecidableEq κ]
    {U Z ι : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z} {c : U} {ω : Z →* Sˣ}

theorem laws {a : MvPolynomial ((d.δ.comp τ).ker ⊕ J) S →+* Matrix κ κ S}
    (h : OpLaws a d τ c ω (fun g ↦ X (.inl g))) (hf : ∀ i, a (X (.inr i)) = 0) :
    OpLaws (a.comp (words S (d.δ.comp τ).ker J)) d τ c ω X := by
  let G := ↥(d.δ.comp τ).ker
  let b := a.comp (words S G J)
  let q := Ideal.Quotient.mk (RingHom.ker b)
  let r := q.comp (forget S G J)
  have kill (x) (hx : x ∈ RingHom.ker a) : r x = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [RingHom.mem_ker,← RingHom.comp_apply]
    change ((a.comp (words S G J)).comp (forget S G J)) x = 0
    rw [erase hf]
    exact hx
  let f := Ideal.Quotient.lift (RingHom.ker a) r kill
  have hs : f.comp (algebraMap S (Operators a)) = algebraMap S (Operators b) := by
    apply RingHom.ext; intro s
    change q (forget S G J (C s)) = q (C s)
    rw [forget_C]
  have hz : f ∘ (Ideal.Quotient.mk (RingHom.ker a) ∘ (fun g : G ↦ X (.inl g))) =
      q ∘ X := by
    funext g
    change q (forget S G J (X (.inl g))) = q (X g)
    rw [forget_word]
  have hh := h.change f
  rw [hs,hz] at hh
  exact hh

theorem reading {R G : Type u} [CommRing R] [Algebra S R]
    {j : MvPolynomial (G ⊕ J) S →+* R} {r : G → R}
    (hj : ∀ s, j (algebraMap S _ s) = algebraMap S R s)
    (hz : ∀ g, j (X (.inl g)) = r g) :
    j.comp (words S G J) = readPositive r := by
  apply MvPolynomial.ringHom_ext
  · intro s
    rw [RingHom.comp_apply,words_C,readPositive,eval₂Hom_C]; exact hj s
  intro g
  rw [RingHom.comp_apply,words_X,readPositive,eval₂Hom_X']; exact hz g

end BUFM.Patch.FirstFrame
end

end


-- FrameDimension
section




/-! # Recovering the dimension of a framed support from pure positive words -/
noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing MvPolynomial FirstFrame
open Polar (Symmetry Point)
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
    {U Z ι ξ : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z}
    {ω : Z →* Sˣ} {u : ξ → U}

variable [Algebra S R] {κ : Type u} [Fintype κ] [DecidableEq κ]
    {ν : Z →* Rˣ}

open Geometry
variable [IsNoetherianRing R] {σ : U →* Point d ν}
    [IsLocalRing R] [Nonempty ι] [Fintype ξ]

variable [IsAdicComplete (maximalIdeal R) R] [IsDomain R]
    [IsNoetherianRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [Module.Flat S R] [IsDomain S]
    {I : ℕ → Ideal S} [Finite (ResidueField R)]
    {Ω : Ideal R → Prop} {n b : ℕ}

variable [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U]
    [IsLocalHom (algebraMap S R)] {h₀ : ξ}

variable {T : System (MvPolynomial ((d.δ.comp τ).ker ⊕ ι × ι) S) κ I}
    {j₀ : MvPolynomial ((d.δ.comp τ).ker ⊕ ι × ι) S →+* R}

/-- Work over the full ambient ring. The pure trace calculation has one
more free frame. Intersecting with its entries costs at most that frame. -/
theorem System.dimension_from_positive (CA : Heights.{u}) (CF : CompleteFinite.{u})
    (RB : RestrictedBurnside.{u}) (h : OpLaws T.op d τ (u h₀) ω (fun g ↦ X (.inl g)))
    (hν : ∀ l, algebraMap S R (ω l).val = (ν l).val)
    (he : ∀ x, (σ x).tag = τ x) (hc : Polar.AdicPoints σ) (hu : Marked.Generates u)
    (hj : ∀ s, j₀ (algebraMap S _ s) = algebraMap S R s)
    (hf : ∀ i, T.op (X (.inr i)) = 0)
    (hw : T.Traces (fun g ↦ X (.inl g)) (Fintype.card ι))
    (hz : ∀ g, j₀ (X (.inl g)) = (evenMat σ he g).trace)
    (hs : ∀ P, P.IsPrime → Ω P → SpansAt (evenMat σ he) P)
    (hd : ringKrullDim R = ((n+b + Fintype.card ξ * Fintype.card ι ^ 2 : ℕ) :
      WithBot ℕ∞))
    {Z' : Ideal R}
    (up : ∀ ⦃P Q : Ideal R⦄, P.IsPrime → P ≤ Q → Ω Q → Ω P)
    (pure : PureOn Z' Ω (n+b)) (hn : ringKrullDim S = n)
    (inc : ∀ P : Ideal R, P.IsPrime → Ω P → T.support j₀ ≤ P → Z' ≤ P) :
    T.RelativeDimension j₀ Ω b := by
  apply dimension_by_lower up pure hn inc
  intro P hp hΩ
  have heval : j₀.comp (words S (d.δ.comp τ).ker (ι × ι)) =
      readPositive (fun g ↦ (evenMat σ he g).trace) := FirstFrame.reading hj hz
  rw [System.support,FirstFrame.kernel hf,heval,← T.op_tracesOnly] at hp
  apply FirstFrame.cut CA _ hp
  intro Y hY hYP
  have hl : OpLaws T.tracesOnly.op d τ (u h₀) ω X := by
    rw [T.op_tracesOnly]
    exact FirstFrame.laws h hf
  have heq : ringKrullDim R =
      ((n + b + (Fintype.card ξ + 1 - 1) * Fintype.card ι ^ 2 : ℕ) : WithBot ℕ∞) := by
    simpa only [Nat.add_sub_cancel] using hd
  have hbound := dimension_of_the_trace_support (u := u) (h₀ := h₀)
    (n := n + b) (s := 1) CA CF RB T.tracesOnly hl hν he hc hu (T.words_traces hw)
    hY (hs Y hY.1.1 (up hY.1.1 hYP hΩ)) heq
  simpa only [Fintype.card_prod,one_mul,sq] using hbound

end BUFM.Patch
end

end


-- PureLayer
section



/-! # Layer dimension using only the trace subalgebra and the first frame cut -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
open Filter Polynomial
variable {S₂ κ : Type u} [CommRing S₂]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S₂] [IsNoetherianRing S₂] [IsAdicComplete (maximalIdeal S₂) S₂]
    [Finite (ResidueField S₂)] {I₂ : ℕ → Ideal S₂} {T₂ : Patch.System (Patch.RawRing S₂ D.Even (ι × ι)) κ I₂}
    {B₂ E₂ : ℕ → Type u} [∀ n, CommRing (B₂ n)] {K₂ : Type u} [Field K₂]
    {a₂ : (Patch.RawRing S₂ D.Even (ι × ι)) →+* Space N X}
    {l₂ : O →+* (Patch.RawRing S₂ D.Even (ι × ι))} {w₂ : X.WeightIndex → (Patch.RawRing S₂ D.Even (ι × ι))}
    {b₂ : N.J → Fin (Fintype.card ι) → (Patch.RawRing S₂ D.Even (ι × ι))}

variable {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]
    {H₂ : T₂.Family Patch.RawRing.symbol ι B₂ E₂ K₂}
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [IsDomain S₂] [Algebra S₂ (Space N X)] [Module.Flat S₂ (Space N X)]
    [IsAlgClosed K₂] {ω₂ : Z →* S₂ˣ}

set_option maxHeartbeats 2800000 in
theorem layer_trace_dimension (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π) (hc : Coefficient p (Space N X))
    (C₂ : Coordinates W a₂ l₂ Patch.RawRing.frame Patch.RawRing.symbol w₂ b₂)
    (Z₀ : FiniteLevels S₀ c d₂ H₂ l₂ Patch.RawRing.frame w₂ b₂)
    (laws : Patch.System.Family.Signs e (Point.tags.comp D.M.raw.t) N.words.real ω₂ H₂)
    (hν : ∀ z, algebraMap S₂ (Space N X) (ω₂ z).val = W.base (χ z).val)
    (hj : ∀ s, a₂ (algebraMap S₂ (Patch.RawRing S₂ D.Even (ι × ι)) s) = algebraMap S₂ (Space N X) s)
    (hn : ringKrullDim S₂ = ↑(N.weightDim X))
    {I' : Ideal (Space N X)} (pure : PureOn I' W.omega (N.weightDim X + N.frameDim))
    (inc : ∀ P₀, Ideal.IsPrime P₀ → W.omega P₀ → T₂.support a₂ ≤ P₀ → I' ≤ P₀) :
    T₂.RelativeDimension a₂ W.omega N.frameDim := by
  haveI : IsDomain (Space N X) := NoZeroDivisors.to_isDomain _
  haveI := hc.noetherian
  haveI := hc.complete
  haveI := hc.residue
  haveI := toward_finite (algebraMap S₂ (Space N X))
  haveI := toward_finite W.incl
  letI : Fintype N.letters := Fintype.ofFinite _
  let σ := Patch.pushWord W.incl D.M.raw.t
  have ha : AdicPoints σ := D.M.raw.adic.push W.incl (fun _ ↦ rfl)
  have he (x) : (σ x).tag = (Point.tags.comp D.M.raw.t) x := rfl
  have hlo := Patch.System.Family.laws (T := T₂) (d := e) (τ := Point.tags.comp D.M.raw.t)
    (c := N.words.real) (ω := ω₂) (z := Patch.RawRing.symbol) H₂ laws
  have htr := H₂.traces Z₀.lc
  exact Patch.System.dimension_from_positive (u := N.words.B.w) (h₀ := Letters.real)
    (R := Space N X) (S := S₂) (d := e) (τ := Point.tags.comp D.M.raw.t) (σ := σ)
    (ω := ω₂) (n := N.weightDim X) (b := N.frameDim) (T := T₂) (j₀ := a₂) (Ω := W.omega)
    CA.heights CF RB hlo hν he ha D.M.dense hj Z₀.anchor
    htr C₂.trace (fun _ _ ho ↦ spans laws.full ho.1.1)
    (space_dim CA hp) (fun _ _ _ h ho ↦ omega_up ho h) pure hn inc

end Projection

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]


variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π) (hc : Coefficient p (Space N X))
    (M : WeightMap W)

include CA CF RB hp hc

set_option maxHeartbeats 3500000 in
theorem Layers.dimension_by_traces (H : Layers S₀ c d₂ T₂)
    {I' : Ideal (Space N X)} (pure : PureOn I' W.omega (N.weightDim X + N.frameDim))
    (inc : ∀ P₀, Ideal.IsPrime P₀ → W.omega P₀ → T₂.support (read M) ≤ P₀ → I' ≤ P₀) :
    T₂.RelativeDimension (read M) W.omega N.frameDim := by
  letI := M.hom.toAlgebra
  haveI : Module.Flat (N.WeightAlgebra X) (Space N X) := M.flat
  haveI : IsDomain (N.WeightAlgebra X) := NoZeroDivisors.to_isDomain _
  exact layer_trace_dimension CA CF RB hp hc (read_coords M) H.levels H.signs
    (fun z ↦ DFunLike.congr_fun M.coeff (χ z).val) (read_base M)
    (base_dim CA hp) pure inc

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- FrameSection
section




/-! # Passing to the ring in which the first frame is fixed

The operator system has one matrix of extra variables. After imposing its
entries on the ambient ring, the support ideal is exactly the one given
by the positive words. The statement concerns ideals before radicals.
-/

noncomputable section
namespace BUFM.Patch.FirstFrame
open IsLocalRing MvPolynomial
universe u
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 580000

variable {G J S κ R : Type u} [CommRing R] [CommRing S]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {T : System (MvPolynomial (G ⊕ J) S) κ I}
    {j : MvPolynomial (G ⊕ J) S →+* R}

/-- The entries to set equal to zero (matrix minus the identity). -/
def entries (j : MvPolynomial (G ⊕ J) S →+* R) : Ideal R :=
  Ideal.span (Set.range (fun i : J ↦ j (X (.inr i))))

abbrev cutRing (j : MvPolynomial (G ⊕ J) S →+* R) := R ⧸ entries j

abbrev cutMap (j : MvPolynomial (G ⊕ J) S →+* R) : R →+* cutRing j :=
  Ideal.Quotient.mk (entries j)

/-- Evaluation in the ring with the first frame fixed. Its source
is the polynomial algebra on the positive words alone. -/
def positiveMap (j : MvPolynomial (G ⊕ J) S →+* R) :
    MvPolynomial G S →+* cutRing j :=
  (cutMap j).comp (j.comp (words S G J))

omit [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] in
theorem positive_X (g : G) :
    positiveMap j (X g) = cutMap j (j (X (.inl g))) := by
  rw [positiveMap,RingHom.comp_apply,RingHom.comp_apply,words_X]

omit [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] in
theorem positive_C (x : S) :
    positiveMap j (C x) = cutMap j (j (C x)) := by
  rw [positiveMap,RingHom.comp_apply,RingHom.comp_apply,words_C]

theorem comap_support (hf : ∀ i, T.op (X (.inr i)) = 0) :
    Ideal.comap (cutMap j) (T.tracesOnly.support (positiveMap j)) = T.support j := by
  rw [System.support,positiveMap,← Ideal.map_map,Ideal.comap_map_of_surjective'
    (cutMap j) Ideal.Quotient.mk_surjective,T.op_tracesOnly,System.support,kernel hf]
  rw [show RingHom.ker (cutMap j) = entries j from Ideal.mk_ker]
  rfl

theorem map_support (hf : ∀ i, T.op (X (.inr i)) = 0) :
    Ideal.map (cutMap j) (T.support j) = T.tracesOnly.support (positiveMap j) := by
  rw [← comap_support hf,Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem contains_support (hf : ∀ i, T.op (X (.inr i)) = 0) {P : Ideal (cutRing j)} :
    T.tracesOnly.support (positiveMap j) ≤ P ↔ T.support j ≤ P.comap (cutMap j) := by
  rw [← map_support hf,Ideal.map_le_iff_le_comap]

theorem minimal_up (hf : ∀ i, T.op (X (.inr i)) = 0) {P : Ideal (cutRing j)}
    (hp : P ∈ (T.tracesOnly.support (positiveMap j)).minimalPrimes) :
    P.comap (cutMap j) ∈ (T.support j).minimalPrimes := by
  rw [← comap_support hf]
  exact Ideal.minimal_primes_comap_of_surjective Ideal.Quotient.mk_surjective hp

theorem minimal_down {A : Type u} [CommRing A] {q : R →+* A}
    (hq : Function.Surjective q) {Z : Ideal R} {P : Ideal A} (hp : P.IsPrime)
    (hm : P.comap q ∈ Z.minimalPrimes) : P ∈ (Z.map q).minimalPrimes := by
  refine ⟨⟨hp,Ideal.map_le_iff_le_comap.mpr hm.1.2⟩,?_⟩
  rintro Q ⟨hQ,hi⟩ hle
  exact (Ideal.comap_le_comap_iff_of_surjective q hq P Q).mp <|
    hm.2 ⟨hQ.comap q,Ideal.map_le_iff_le_comap.mp hi⟩ (Ideal.comap_mono hle)

theorem component_dimension {A : Type u} [CommRing A] {q : R →+* A}
    (hq : Function.Surjective q) (P : Ideal A) :
    ringKrullDim (R ⧸ P.comap q) = ringKrullDim (A ⧸ P) := by
  let a := (Ideal.Quotient.mk P).comp q
  have ha : Function.Surjective a := Ideal.Quotient.mk_surjective.comp hq
  have hk : RingHom.ker a = P.comap q := by
    ext x
    exact RingHom.mem_ker.trans Ideal.Quotient.eq_zero_iff_mem
  rw [← hk]
  exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective ha)


/-- The support statement in the normalized ring. The open locus is
read on primes by inverse image along the quotient. -/
structure ComparisonOnCut (T : System (MvPolynomial (G ⊕ J) S) κ I)
    (j : MvPolynomial (G ⊕ J) S →+* R) (Z : Ideal R)
    (Ω : Ideal R → Prop) (d : ℕ) : Prop where
  contains : ∀ P : Ideal (cutRing j), P.IsPrime → Ω (P.comap (cutMap j)) →
    T.tracesOnly.support (positiveMap j) ≤ P → Z.map (cutMap j) ≤ P
  component : ∀ P ∈ (T.tracesOnly.support (positiveMap j)).minimalPrimes,
    Ω (P.comap (cutMap j)) →
    P ∈ (Z.map (cutMap j)).minimalPrimes ∧ ringKrullDim (cutRing j ⧸ P) = d

/-- Only a lower bound on the positive-word support is needed.
Purity is required solely on the geometric image. -/
theorem compare_on_cut (hf : ∀ i, T.op (X (.inr i)) = 0)
    {Z : Ideal R} {Ω : Ideal R → Prop} {d : ℕ}
    (up : ∀ ⦃P Q : Ideal R⦄, P.IsPrime → P ≤ Q → Ω Q → Ω P)
    (pure : PureOn Z Ω d)
    (inc : ∀ P : Ideal R, P.IsPrime → Ω P → T.support j ≤ P → Z ≤ P)
    (lower : ∀ P ∈ (T.tracesOnly.support (positiveMap j)).minimalPrimes,
      Ω (P.comap (cutMap j)) → (d : WithBot ℕ∞) ≤ ringKrullDim (cutRing j ⧸ P)) :
    ComparisonOnCut T j Z Ω d := by
  constructor
  · intro P hp ho hs
    apply Ideal.map_le_iff_le_comap.mpr
    exact inc _ (hp.comap _) ho ((contains_support hf).mp hs)
  intro P hp ho
  let q := cutMap j
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hh := minimal_up hf hp
  haveI : (P.comap q).IsPrime := hh.1.1
  obtain ⟨Q,hQ,hle⟩ := Ideal.exists_minimalPrimes_le (show Z ≤ P.comap q from
    inc _ hh.1.1 ho hh.1.2)
  have eqQ := pure Q hQ (up hQ.1.1 hle ho)
  have low := lower P hp ho
  rw [← component_dimension hq P] at low
  have upper := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)
  have eqP := le_antisymm (upper.trans_eq eqQ) low
  have he := eq_prime_of_equal_dim hQ.1.1 hle eqQ eqP
  exact ⟨minimal_down hq hp.1.1 (he ▸ hQ),(component_dimension hq P).symm.trans eqP⟩

end BUFM.Patch.FirstFrame
end

end


-- FrameSpanning
section




/-! # Full matrix span under generization and normalization -/
noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing
universe u
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 580000

variable {G ι R A : Type u} [Monoid G] [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing A] {P Q : Ideal R} {r : G →* Matrix ι ι R}

def matrixColumns (r : G →* Matrix ι ι R) (b : ι × ι → G) :
    Matrix (ι × ι) (ι × ι) R :=
  Matrix.of fun i j ↦ (r (b j)) i.1 i.2

theorem SpansAt.minor (hp : P.IsPrime) (h : SpansAt r P) :
    ∃ b : ι × ι → G, (matrixColumns r b).det ∉ P := by
  let K := ResidueField (Localization.AtPrime P)
  let f : R →+* K := (residue (Localization.AtPrime P)).comp (Geometry.localMap P)
  have hk : RingHom.ker f = P := local_residue_kernel P
  let a : Matrix ι ι K →ₗ[K] (ι × ι → K) :=
    ⟨⟨rows,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  let s := (f.mapMatrix.toMonoidHom.comp r)
  have hs : Submodule.span K (Set.range s) = ⊤ := h f hk
  obtain ⟨b,hb⟩ := basis_columns (read_entry_span hs a fun w ↦
    ⟨Matrix.of fun i j ↦ w (i,j),rfl⟩)
  have ht : IsUnit (f.mapMatrix (matrixColumns r b)) := hb
  refine ⟨b,?_⟩
  rw [← hk,RingHom.mem_ker,RingHom.map_det]
  exact (isUnit_iff_isUnit_det _ |>.mp ht).ne_zero

theorem SpansAt.of_minor {b : ι × ι → G} (hb : (matrixColumns r b).det ∉ P) :
    SpansAt r P := by
  intro K _ f hk
  rw [← hk,RingHom.mem_ker,RingHom.map_det] at hb
  have ht : IsUnit (f.mapMatrix (matrixColumns r b)) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hb)
  apply top_unique
  intro Y _
  obtain ⟨v,hv⟩ := mulVec_surjective_iff_isUnit.mpr ht (fun t ↦ Y t.1 t.2)
  have he : Y = ∑ i, v i • f.mapMatrix (r (b i)) := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    have hw := congrFun hv (i,j)
    rw [Matrix.mulVec,dotProduct] at hw
    exact hw.symm.trans (Finset.sum_congr rfl (fun x _ ↦ mul_comm _ _))
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨b i,rfl⟩)

theorem SpansAt.generizes (hp : P.IsPrime) (h : SpansAt r P) (hle : Q ≤ P) :
    SpansAt r Q := by
  obtain ⟨b,hb⟩ := h.minor hp
  exact SpansAt.of_minor (b := b) fun e ↦ hb (hle e)


/-- The determinant test also identifies the spanning locus before
and after any change of rings, at the same geometric point. -/
theorem SpansAt.change (q : R →+* A) {L : Ideal A} (hL : L.IsPrime) :
    SpansAt (q.mapMatrix.toMonoidHom.comp r) L ↔ SpansAt r (L.comap q) := by
  have he (b : ι × ι → G) :
      (matrixColumns (q.mapMatrix.toMonoidHom.comp r) b).det = q (matrixColumns r b).det :=
    (RingHom.map_det q (matrixColumns r b)).symm
  constructor
  · intro h
    obtain ⟨b,hb⟩ := h.minor hL
    rw [he] at hb
    exact SpansAt.of_minor (b := b) hb
  intro h
  obtain ⟨b,hb⟩ := h.minor (hL.comap q)
  apply SpansAt.of_minor (b := b)
  rw [he]
  exact hb

end BUFM.Patch
end

end


-- FrameSectionBound
section



/-! # The trace lower bound in the ring with one frame fixed

This version starts at a spanning point of the positive-word support.
It uses no discriminant, ordinary separation or comparison with a
geometric image. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 590000

noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing MvPolynomial FirstFrame
open Polar (Symmetry Point)
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
    {U Z ι ξ : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z}
    {ω : Z →* Sˣ} {u : ξ → U}

variable [Algebra S R] {κ : Type u} [Fintype κ] [DecidableEq κ]
    {ν : Z →* Rˣ}

open Geometry
variable [IsNoetherianRing R] {σ : U →* Point d ν}
    [IsLocalRing R] [Nonempty ι] [Fintype ξ]

variable [IsAdicComplete (maximalIdeal R) R] [IsDomain R]
    [IsNoetherianRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [Module.Flat S R]
    {I : ℕ → Ideal S} [Finite (ResidueField R)]
    {n b : ℕ}

variable [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U]
    [IsLocalHom (algebraMap S R)] {h₀ : ξ}

variable {T : System (MvPolynomial ((d.δ.comp τ).ker ⊕ ι × ι) S) κ I}
    {j₀ : MvPolynomial ((d.δ.comp τ).ker ⊕ ι × ι) S →+* R}


/-- The lower bound in Section 15 for the actual restriction of the
finite-level actions to the variables indexed by positive elements. -/
theorem System.lower_on_cut (CA : Heights.{u}) (CF : CompleteFinite.{u})
    (RB : RestrictedBurnside.{u}) (h : OpLaws T.op d τ (u h₀) ω (fun g ↦ X (.inl g)))
    (hν : ∀ l, algebraMap S R (ω l).val = (ν l).val)
    (he : ∀ x, (σ x).tag = τ x) (hc : Polar.AdicPoints σ) (hu : Marked.Generates u)
    (hj : ∀ s, j₀ (algebraMap S _ s) = algebraMap S R s)
    (hf : ∀ i, T.op (X (.inr i)) = 0)
    (hw : T.Traces (fun g ↦ X (.inl g)) (Fintype.card ι))
    (hz : ∀ g, j₀ (X (.inl g)) = (evenMat σ he g).trace)
    (hd : ringKrullDim R = ((n+b + Fintype.card ξ * Fintype.card ι ^ 2 : ℕ) :
      WithBot ℕ∞))
    {P : Ideal (cutRing j₀)}
    (hp : P ∈ (T.tracesOnly.support (positiveMap j₀)).minimalPrimes)
    (hs : SpansAt ((cutMap j₀).mapMatrix.toMonoidHom.comp (evenMat σ he)) P) :
    ((n+b : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (cutRing j₀ ⧸ P) := by
  have hx := minimal_up hf hp
  have ho : SpansAt (evenMat σ he) (P.comap (cutMap j₀)) := (SpansAt.change (r := evenMat σ he) (cutMap j₀) hp.1.1).mp @hs
  rw [← component_dimension (q := cutMap j₀) Ideal.Quotient.mk_surjective P]
  have heval : j₀.comp (words S (d.δ.comp τ).ker (ι × ι)) =
      readPositive (fun g ↦ (evenMat σ he g).trace) := FirstFrame.reading hj hz
  rw [System.support,FirstFrame.kernel hf,heval,← T.op_tracesOnly] at hx
  apply FirstFrame.cut CA _ hx
  intro Y hY hYP
  have hl : OpLaws T.tracesOnly.op d τ (u h₀) ω X := by
    rw [T.op_tracesOnly]
    exact FirstFrame.laws h hf
  have heq : ringKrullDim R =
      ((n + b + (Fintype.card ξ + 1 - 1) * Fintype.card ι ^ 2 : ℕ) : WithBot ℕ∞) := by
    simpa only [Nat.add_sub_cancel] using hd
  have hbound := dimension_of_the_trace_support (u := u) (h₀ := h₀)
    (n := n + b) (s := 1) CA CF RB T.tracesOnly hl hν he hc hu (T.words_traces hw)
    hY (ho.generizes hx.1.1 hYP) heq
  simpa only [Fintype.card_prod,one_mul,sq] using hbound

end BUFM.Patch
end



end


-- PolynomialLimits
section






/-! # A common subsequence on the entire positive trace polynomial ring

At a given precision both actions agree with their limiting actions as
ring maps. The index bound also works for polynomials that depend on
the level. For moving group elements the limiting argument is fixed.
-/

noncomputable section
namespace BUFM.Patch.System
open Marked Filter Topology IsLocalRing MvPolynomial
universe u
set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option synthInstance.maxHeartbeats 510000

variable {G I₀ : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Finite I₀] {s : I₀ → G}
variable {S κ : Type u} [CommRing S] [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {T T' : System (MvPolynomial G S) κ I} {n : ℕ}

/-- Equality in the matrix ring over the quotient, as maps on all of
the positive polynomial algebra, including its coefficient ring. -/
def agrees (T : System (MvPolynomial G S) κ I) {k l : ℕ}
    (b : I l ≤ maximalIdeal S ^ k) : Prop :=
  (descend b).comp (T.act l) = (proj (maximalIdeal S ^ k)).comp T.op

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
theorem Simultaneous.on_algebra {k l : ℕ} (h : Simultaneous T X k l)
    (b : I l ≤ maximalIdeal S ^ k) : agrees T b := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change descend b (T.act l (algebraMap S (MvPolynomial G S) c)) =
      proj _ (T.op (algebraMap S (MvPolynomial G S) c))
    rw [T.scalar,T.over_base,descend_proj]
  intro g
  exact (h g).choose_spec

/-- A fixed, strictly increasing sequence for both types. Neither the
precision nor the words enter the choice of the sequence. -/
structure JointLimit (T T' : System (MvPolynomial G S) κ I) (a : ℕ → ℕ) : Prop where
  grows : StrictMono a
  uniform : ∀ k : ℕ, ∀ᶠ j in atTop, ∃ b : I (a j) ≤ maximalIdeal S ^ k,
    agrees T b ∧ agrees T' b
  moving : ∀ (g : G) (x : ℕ → G), Tendsto x atTop (𝓝 g) → ∀ k : ℕ,
    ∀ᶠ j in atTop, ∃ b : I (a j) ≤ maximalIdeal S ^ k,
      descend b (T.act (a j) (X (x j))) = proj (maximalIdeal S ^ k) (T.op (X g)) ∧
      descend b (T'.act (a j) (X (x j))) = proj (maximalIdeal S ^ k) (T'.op (X g))

theorem Traces.polynomials (Z : RestrictedBurnside.{u}) (hs : Generates s)
    (h : T.Traces X n) (h' : T'.Traces X n) :
    ∃ a, JointLimit T T' a := by
  obtain ⟨a,ha,hk,hg⟩ := h.two_limits h' Z hs
  refine ⟨a,ha,fun k ↦ ?_,hg⟩
  filter_upwards [hk k] with j hj
  have b := (hj.1 1).choose
  exact ⟨b,hj.1.on_algebra b,hj.2.on_algebra b⟩

/-- The topology on matrices is the product topology on their entries,
with the maximal-ideal topology on coefficients. -/
def ContinuousTraces (T : System (MvPolynomial G S) κ I) : Prop :=
  letI := (maximalIdeal S).adicTopology
  Continuous (fun g : G ↦ T.op (X g))

theorem Traces.adic (Z : RestrictedBurnside.{u}) (hs : Generates s)
    (h : T.Traces X n) : ContinuousTraces T := by
  letI := (maximalIdeal S).adicTopology
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply ((maximalIdeal S).hasBasis_nhds_adic _).tendsto_right_iff.mpr
  intro k _
  filter_upwards [(h.locally_constant Z hs k).eventually_eq g] with x hx
  have he : T.op (X x) i j - T.op (X g) i j ∈ maximalIdeal S ^ k :=
    Ideal.Quotient.eq.mp (congrArg (fun A ↦ A i j) hx)
  exact ⟨_,he,add_sub_cancel _ _⟩

end BUFM.Patch.System
end

#print axioms BUFM.Patch.System.Traces.polynomials
#print axioms BUFM.Patch.System.Traces.adic


end


-- PositivePropagation
section



/-! # Propagation on the support defined by the positive operators

Even the congruence used here is only a congruence on the polynomial
algebra indexed by positive elements. The first frame is fixed by taking
the quotient of the ambient ring. -/

noncomputable section
namespace BUFM.Patch.FirstFrame
open IsLocalRing MvPolynomial
universe u
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 540000

variable {G J S κ R : Type u} [CommRing R] [CommRing S]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {T T' : System (MvPolynomial (G ⊕ J) S) κ I}
    {j : MvPolynomial (G ⊕ J) S →+* R}


variable {Ω : Ideal R → Prop} {Z : Ideal R} {d : ℕ}

/-- Inverse image in the ambient spectrum of the normalized support. -/
def pulled (T : System (MvPolynomial (G ⊕ J) S) κ I)
    (j : MvPolynomial (G ⊕ J) S →+* R) : Ideal R :=
  Ideal.comap (cutMap j) (T.tracesOnly.support (positiveMap j))

theorem pulled_eq : pulled T j =
    T.tracesOnly.support (j.comp (words S G J)) ⊔ entries j := by
  rw [pulled,System.support,positiveMap,← Ideal.map_map,Ideal.comap_map_of_surjective'
    (cutMap j) Ideal.Quotient.mk_surjective]
  rw [show RingHom.ker (cutMap j) = entries j from Ideal.mk_ker]
  rfl

theorem ComparisonOnCut.pure (h : ComparisonOnCut T j Z Ω d) :
    PureOn (pulled T j) Ω d := by
  intro P hP ho
  obtain ⟨Q,hQ,rfl⟩ := Ideal.exists_minimalPrimes_comap_eq (cutMap j) P hP
  exact (component_dimension Ideal.Quotient.mk_surjective Q).trans (h.component _ hQ ho).2

theorem ComparisonOnCut.inc (h : ComparisonOnCut T j Z Ω d)
    (P : Ideal R) (hp : P.IsPrime) (ho : Ω P) (hs : pulled T j ≤ P) :
    Z ≤ P := by
  let q := cutMap j
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q ≤ P := by
    rw [show RingHom.ker q = entries j from Ideal.mk_ker]
    rw [pulled_eq] at hs
    exact le_sup_right.trans hs
  have he : (P.map q).comap q = P := by
    rw [Ideal.comap_map_of_surjective' q hq,sup_eq_left.mpr hk]
  have hP : (P.map q).IsPrime := Ideal.map_isPrime_of_surjective hq hk
  have hΩ : Ω ((P.map q).comap q) := he.symm ▸ ho
  have hh := h.contains _ hP hΩ ((Ideal.comap_le_comap_iff_of_surjective q hq _ _).mp
    (show pulled T j ≤ (P.map q).comap q from hs.trans_eq he.symm))
  exact (Ideal.map_le_iff_le_comap.mp hh).trans_eq he

/-- Equality of the two reduced special supports is already forced
by congruence on the positive-word algebra. -/
theorem same_pulled (π : S)
    (h : Congruent (Ideal.span {π}) T.tracesOnly.act T'.tracesOnly.act)
    (P : Ideal R) (hp : P.IsPrime) (hq : j (C π) ∈ P) :
    pulled T j ≤ P ↔ pulled T' j ≤ P := by
  have hπ : j (words S G J (C π)) ∈ P := by rw [words_C]; exact hq
  rw [pulled_eq,pulled_eq,sup_le_iff,sup_le_iff]
  exact and_congr_left' (T.tracesOnly.same_special_support T'.tracesOnly π h
    (j.comp (words S G J)) P hp hπ)

/-- Both visits to the special fibre use this equality. There is
no open-locus condition on the final point. -/
theorem propagate {L : Type u} {i₀ : L} {Z₁ Zχ W₀ W₁ : Ideal R}
    {C₁ C₀ : L → Ideal R} {Cχ : Ideal R} (π : S)
    (hπ : Congruent (Ideal.span {π}) T.tracesOnly.act T'.tracesOnly.act)
    (geom : Comparison i₀ Z₁ Zχ W₀ W₁ C₁ C₀ Cχ (j (C π)) Ω d)
    (ht : ComparisonOnCut T j Z₁ Ω d) (hz : ComparisonOnCut T' j Zχ Ω d)
    (initial : W₀.IsPrime) (aut : pulled T j ≤ W₀) :
    T.tracesOnly.support (j.comp (words S G J)) ≤ W₁ := by
  have h : pulled T j ≤ W₁ := by
    apply transfer_support i₀ C₀ geom.up ht.pure hz.pure geom.z₁ geom.zχ ht.inc hz.inc
      (same_pulled π hπ) geom.special initial geom.initial aut _ _ geom.path₁
    · intro P hp hw
      obtain ⟨i,rfl⟩ := geom.path₀ P hp hw
      exact ⟨i,geom.contained₁ i⟩
    · intro i P hp hc
      rw [geom.uniqueχ i P hp hc]
      exact geom.containedχ
  rw [pulled_eq] at h
  exact le_sup_left.trans h

end BUFM.Patch.FirstFrame
end

end


-- NormalizedLayers
section



/-! # Positive words in the layer construction with its first frame fixed -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 1650000

open Patch.RawRing
namespace Projection
section
variable (M : WeightMap W)
open Patch.FirstFrame

/-- The ideal of the actual first frame minus the identity. -/
theorem frame_entries :
    Patch.FirstFrame.entries (read M) = Ideal.span (Set.range W.frameValue) := by
  unfold Patch.FirstFrame.entries
  rw [show (fun x : ι × ι ↦ read M (MvPolynomial.X (.inr x))) = W.frameValue from
    funext (read_coords M).frame]

/-- The variables in the support after fixing the frame read precisely
the traces of the positive words in the normalized ring. -/
theorem word_evaluation (x : D.Even) :
    positiveMap (read M) (MvPolynomial.X x) =
      ((cutMap (read M)).mapMatrix (W.rep x)).trace := by
  rw [positive_X]
  exact (congrArg (cutMap (read M)) ((read_coords M).trace x)).trans
    (AddMonoidHom.map_trace (cutMap (read M)) (W.rep x))

theorem coefficient_evaluation (s : N.WeightAlgebra X) :
    positiveMap (read M) (MvPolynomial.C s) = cutMap (read M) (M.hom s) := by
  rw [positive_C]
  exact congrArg _ (read_base M s)

end

open Patch.FirstFrame
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π) (hc : Coefficient p (Space N X))
    (M : WeightMap W)

include CA CF RB hp hc

omit [Fintype (Polar.Cells Q)] in
/-- Proposition 15.3 in the first-frame quotient. The point need only
have full positive span. No condition on the discriminant or weights
and no purity hypothesis enters the assertion. -/
theorem Layers.positive_dimension {c : Choice} (H : Layers S₀ c d₂ T₂)
    {P : Ideal (cutRing (read M))}
    (hP : P ∈ (T₂.tracesOnly.support (positiveMap (read M))).minimalPrimes)
    (hs : Patch.SpansAt ((cutMap (read M)).mapMatrix.toMonoidHom.comp W.rep) P) :
    ((N.weightDim X + N.frameDim : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (cutRing (read M) ⧸ P) := by
  letI := M.hom.toAlgebra
  haveI : Module.Flat (N.WeightAlgebra X) (Space N X) := M.flat
  haveI : IsDomain (Space N X) := NoZeroDivisors.to_isDomain _
  haveI := hc.noetherian
  haveI := hc.complete
  haveI := hc.residue
  haveI := toward_finite (algebraMap (N.WeightAlgebra X) (Space N X))
  haveI := toward_finite W.incl
  letI : Fintype N.letters := Fintype.ofFinite _
  let σ := Patch.pushWord W.incl D.M.raw.t
  have ha : AdicPoints σ := D.M.raw.adic.push W.incl (fun _ ↦ rfl)
  have he (x) : (σ x).tag = (Point.tags.comp D.M.raw.t) x := rfl
  have hlo := Patch.System.Family.laws (T := T₂) (d := e) (τ := Point.tags.comp D.M.raw.t)
    (c := N.words.real) (ω := Polar.induced (weightC N X) χ) (z := Patch.RawRing.symbol) H.H H.signs
  exact Patch.System.lower_on_cut (u := N.words.B.w) (h₀ := Letters.real)
    (R := Space N X) (S := N.WeightAlgebra X) (d := e) (τ := Point.tags.comp D.M.raw.t) (σ := σ)
    (ω := Polar.induced (weightC N X) χ) (n := N.weightDim X) (b := N.frameDim)
    (T := T₂) (j₀ := read M) CA.heights CF RB hlo
    (fun z ↦ DFunLike.congr_fun M.coeff (χ z).val) he ha D.M.dense (read_base M)
    H.levels.anchor (H.H.traces H.levels.lc) (read_coords M).trace (space_dim CA hp) hP hs

theorem Layers.positive_comparison {c : Choice} (H : Layers S₀ c d₂ T₂)
    {Z' : Ideal (Space N X)} (pure : PureOn Z' W.omega (N.weightDim X + N.frameDim))
    (inc : ∀ P, Ideal.IsPrime P → W.omega P → T₂.support (read M) ≤ P → Z' ≤ P) :
    ComparisonOnCut T₂ (read M) Z' W.omega (N.weightDim X + N.frameDim) := by
  apply compare_on_cut H.levels.anchor (fun _ _ _ h ho ↦ omega_up ho h) pure inc
  intro P hP ho
  apply Layers.positive_dimension CA CF RB hp hc M H hP
  exact (Patch.SpansAt.change (r := W.rep) (cutMap (read M)) hP.1.1).mpr
    (spans H.signs.full ho.1.1)

variable [Finite Z] (Δ₀ : FlagFamily.System p (W.family S₀) W.old)

/-- Both inclusions and both assertions on irreducible components in
Proposition 16.1, in the same normalized ring. -/
theorem normalized_supports
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (pt : PureOn (Δ₀.image V.left) W.omega (N.weightDim X + N.frameDim))
    (pz : PureOn (Δ₀.single V.right) W.omega (N.weightDim X + N.frameDim)) :
    ComparisonOnCut T₂ (read M) (Δ₀.image V.left) W.omega (N.weightDim X + N.frameDim) ∧
    ComparisonOnCut T₃ (read M) (Δ₀.single V.right) W.omega (N.weightDim X + N.frameDim) := by
  exact ⟨Layers.positive_comparison CA CF RB hp hc M ht pt
      (trivial_support RB hc ht.signs.full hd (read_coords M) Δ₀ ht.levels),
    Layers.positive_comparison CA CF RB hp hc M hz pz
      (distinct_support RB hc hz.signs.full hd (read_coords M) Δ₀ hz.levels)⟩

end Projection
end Ambient
end Marking
end BUFM.Primes
end


end


-- NormalizedTerminal
section



/-! # The terminal argument in the positive-word convention -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch.FirstFrame
open IsLocalRing MvPolynomial
universe u
set_option maxHeartbeats 3000000

variable {G J S κ R : Type u} [CommRing R] [CommRing S]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    {T : System (MvPolynomial (G ⊕ J) S) κ I}
    {j : MvPolynomial (G ⊕ J) S →+* R}
    {F ι B : Type u} [Field F] [Group G] [Fintype ι] [DecidableEq ι]

theorem finite_from_positive (e : R →+* F) (b : S →+* R) (hb : ∀ x : S, j (C x) = b x)
    (hbase : maximalIdeal S ≤ RingHom.ker (e.comp b))
    (ys : T.tracesOnly.support (j.comp (words S G J)) ≤ RingHom.ker e)
    (r : G →* Matrix ι ι F) (ht : ∀ g : G, e (j (X (.inl g))) = (r g).trace)
    (s : ι → B) (hblock : ∀ i j, s i = s j → Matrix.stdBasisMatrix i j 1 ∈ matrixSpan r)
    (hcol : ∀ g i j k, r g i j ≠ 0 → r g k j ≠ 0 → s k = s i) :
    (Set.range r).Finite := by
  let ev := j.comp (words S G J)
  let l : ResidueField S →+* F := Ideal.Quotient.lift (maximalIdeal S) (e.comp b)
    (fun _ hx ↦ RingHom.mem_ker.mp (hbase hx))
  haveI := T.tracesOnly.finite_op
  refine finite_matrix_on_support r (algebraMap S (MvPolynomial G S))
    (Ideal.Quotient.mk (RingHom.ker T.tracesOnly.op)) (e.comp ev)
    Ideal.Quotient.mk_surjective (fun _ ↦ rfl) ?_ ?_ ?_ (block_tests s hblock hcol)
  · apply (Set.finite_range l).subset
    rintro _ ⟨x,rfl⟩
    refine ⟨residue S x,Eq.symm ?_⟩
    change e (j (words S G J (C x))) = e (b x)
    rw [words_C,hb]
  · rw [Ideal.mk_ker,← RingHom.comap_ker]
    exact Ideal.map_le_iff_le_comap.mp ys
  · intro g
    refine ⟨X g,?_⟩
    change e (j (words S G J (X g))) = _
    rw [words_X]
    exact ht g

end BUFM.Patch.FirstFrame

namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 1550000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π) (hc : Coefficient p (Space N X))
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    {C₀ C₁ : V.Label → Ideal (Space N X)} {Cχ : Ideal (Space N X)}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)


open Patch.FirstFrame

include CA CF RB hp hc

/-- In the terminal argument the congruence needs to hold only on the
positive-word polynomial ring. The last point need not belong to the
open locus used to identify components. -/
theorem finite_using_positive
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.Congruent (Ideal.span {weightC N X π}) T₂.tracesOnly.act T₃.tracesOnly.act)
    (first : FirstVector M T₂ u') (s : ι → Ξ) (last : LastBlock M u₁ s)
    (geom : Comparison V.first (Δ₀.image V.left) (Δ₀.single V.right)
      (RingHom.ker u') (RingHom.ker u₁) C₀ C₁ Cχ (W.base π) W.omega
      (N.weightDim X + N.frameDim)) :
    (Set.range (W.evalRep u₁)).Finite := by
  haveI : IsDomain (N.WeightAlgebra X) := NoZeroDivisors.to_isDomain _
  haveI := Coefficient.residue hc
  haveI := toward_finite W.base
  haveI : Finite (ResidueField O) := Finite.of_injective _
    (ResidueField.map W.base).injective
  haveI := toward_finite (u'.comp M.hom)
  have hσ : maximalIdeal _ ≤ Ideal.comap (u'.comp M.hom) (maximalIdeal O) :=
    Ideal.map_le_iff_le_comap.mp (Curves.map_local _)
  obtain ⟨left,right⟩ := normalized_supports CA CF RB hp hc M Δ₀ hd ht hz geom.z₁ geom.zχ
  have aut : pulled T₂ (read M) ≤ RingHom.ker u' := by
    unfold pulled
    rw [comap_support ht.levels.anchor]
    apply Ideal.map_le_iff_le_comap.mpr
    rw [RingHom.comap_ker]
    exact Patch.initial_point hσ T₂.matches_op first.special (u'.comp (read M))
      first.v first.ne first.eigen
  have he : read M (MvPolynomial.C (weightC N X π)) = W.base π :=
    DFunLike.congr_fun (read_coords M).coeff π
  rw [← he] at geom
  have ys := propagate (weightC N X π) cong geom left right (RingHom.ker_isPrime u') aut
  refine finite_from_positive (j := read M) (T := T₂) u₁ M.hom (read_base M)
    last.base ys (W.evalRep u₁) ?_ s last.block last.col
  intro g
  exact (congrArg u₁ ((read_coords M).trace g)).trans (AddMonoidHom.map_trace u₁ (W.rep g))

/-- Same type as the existing layer comparison. Restrict the
finite-level equality to the positive polynomial subalgebra. -/
theorem layer_comparison_on_cut
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.Congruent (Ideal.span {weightC N X π}) T₂.act T₃.act)
    (first : FirstVector M T₂ u') (s : ι → Ξ) (last : LastBlock M u₁ s)
    (geom : Comparison V.first (Δ₀.image V.left) (Δ₀.single V.right)
      (RingHom.ker u') (RingHom.ker u₁) C₀ C₁ Cχ (W.base π) W.omega
      (N.weightDim X + N.frameDim)) :
    (Set.range (W.evalRep u₁)).Finite := by
  exact finite_using_positive CA CF RB hp hc M Δ₀ hd ht hz
    (fun x ↦ cong (Patch.FirstFrame.words _ _ _ x)) first s last geom

end Projection
end Ambient
end Marking
end BUFM.Primes
end





end


-- SimplexSqueeze
section




/-! # An explicit deformation onto coordinate faces near the boundary -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
open Pair
namespace Slice
variable {r : ℝ}

def blend (t : unitInterval) (x y : Simplex n) : Simplex n :=
  ⟨fun i ↦ (1-t.val)*x.val i + t.val*y.val i,fun i ↦ add_nonneg
    (mul_nonneg (sub_nonneg.mpr t.prop.2) (x.prop.1 i))
    (mul_nonneg t.prop.1 (y.prop.1 i)),by
      rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,x.prop.2,y.prop.2,mul_one,
        mul_one,sub_add_cancel]⟩

theorem blend_zero (x y : Simplex n) : blend 0 x y = x := by
  apply Subtype.ext
  funext i
  simp [blend]

theorem blend_one (x y : Simplex n) : blend 1 x y = y := by
  apply Subtype.ext
  funext i
  simp [blend]

def straight (f : C(Simplex n,Simplex n)) : (ContinuousMap.id _).Homotopy f where
  toFun p := blend p.1 p.2 (f p.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul ((continuous_apply i).comp
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd))))
  map_zero_left x := blend_zero _ _
  map_one_left x := blend_one _ _

def valid (n : ℕ) (r : ℝ) := 0 < r ∧ ((n:ℝ)+1)*r < 1

theorem smaller (h : valid (n+1) r) : valid n r := by
  refine ⟨h.1,?_⟩
  have g := h.2
  rw [Nat.cast_add,Nat.cast_one] at g
  linarith [h.1]

theorem threshold (n : ℕ) : ∃ r, valid n r := by
  refine ⟨((n:ℝ)+2)⁻¹,by positivity,?_⟩
  rw [← div_eq_mul_inv,div_lt_one (by positivity)]
  linarith

def slice (r : ℝ) (x : Simplex n) (i : Fin (n+1)) : ℝ := max (x.val i - r) 0
def total (r : ℝ) (x : Simplex n) : ℝ := ∑ i, slice r x i

theorem total_pos (h : valid n r) (x : Simplex n) : 0 < total r x := by
  have e : 0 < ∑ i, (x.val i - r) := by
    rw [sum_sub_distrib,x.prop.2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    exact sub_pos.mpr h.2
  exact e.trans_le (sum_le_sum fun i _ ↦ le_max_left _ _)

theorem slice_cont (r : ℝ) (i : Fin (n+1)) : Continuous (fun x : Simplex n ↦ slice r x i) :=
  (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).max continuous_const

def clip (h : valid n r) : C(Simplex n,Simplex n) where
  toFun x := ⟨fun i ↦ slice r x i / total r x,
    fun _ ↦ div_nonneg (le_max_right _ _) (total_pos h x).le,by
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      exact mul_inv_cancel₀ (total_pos h x).ne'⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (slice_cont r i).div (continuous_finset_sum _ fun j _ ↦ slice_cont r j)
      fun x ↦ (total_pos h x).ne'

theorem clip_small (h : valid n r) (x : Simplex n) (i : Fin (n+1)) (hi : x.val i ≤ r) :
    (clip h x).val i = 0 := by
  change max (x.val i - r) 0 / _ = 0
  rw [max_eq_right (sub_nonpos.mpr hi),zero_div]

theorem fixed_zero (h : valid n r) (t : unitInterval) (x : Simplex n) (i : Fin (n+1))
    (e : x.val i = 0) : ((straight (clip h)) (t,x)).val i = 0 := by
  change (1-t.val)*x.val i+t.val*(clip h x).val i = 0
  rw [clip_small h _ _ (e.trans_le h.1.le),e,mul_zero,mul_zero,add_zero]

end Slice

end Cell
end BUFM.Singular

end
end


-- PointCycles
section



/-! # Constant simplices and chains relative to a point -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair

def elevate (n : ℕ) (y : X) : Chain X n →+ Chain X (n+1) :=
  FreeAbelianGroup.lift fun _ ↦ of (ContinuousMap.const _ y)

theorem elevated (y : X) (s : C(Simplex n,X)) :
    elevate n y (of s) = of (ContinuousMap.const _ y) := FreeAbelianGroup.lift.of _ _

theorem constant_homotopy (y : X) (c : Chain X (n+1)) :
    boundary (n+1) (elevate (n+1) y c) + elevate n y (boundary n c) =
      chains (n+1) (ContinuousMap.const X y) c := by
  have h : (boundary (n+1)).comp (elevate (n+1) y) + (elevate n y).comp (boundary n) =
      chains (n+1) (ContinuousMap.const X y) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,elevated,
      boundary_simplex,boundary_simplex,Fin.sum_univ_succ,chains_simplex,map_sum]
    simp only [Fin.val_zero,show sign 0 = 1 from pow_zero _,one_smul,Fin.val_succ,
      sign_succ,neg_smul,map_zsmul,elevated,ContinuousMap.const_comp,sum_neg_distrib,
      neg_add_cancel_right,add_neg_cancel_right,add_assoc,neg_add_cancel,add_zero]
  exact DFunLike.congr_fun h c

theorem at_point (y : X) (c : Chain X (n+1)) (hc : boundary n c = 0)
    (g : c ∈ nulls {y} (n+1)) : ∃ b : Chain X (n+2), boundary (n+1) b = c := by
  obtain ⟨_,⟨w,rfl⟩,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp g
  rw [map_add,square,zero_add] at hc
  have fixed : Fixed ({y} : Set X) (ContinuousMap.const X y) :=
    fun _ h ↦ (Set.mem_singleton_iff.mp h).symm
  have e := constant_homotopy y v
  rw [hc,map_zero,add_zero,fixed.on_supported hv] at e
  exact ⟨w + elevate _ y v,by rw [map_add,e]⟩

theorem point_zero (y : X) (z : cycles X n) :
    z.val ∈ nulls {y} (n+1) ↔ cl n z = 0 := by
  have eq : cl n z = 0 ↔ z ∈ boundaries X n := QuotientAddGroup.eq_zero_iff z
  rw [eq]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := at_point y z.val z.prop h
    exact ⟨w,Subtype.ext hw⟩
  rintro ⟨w,rfl⟩
  exact trivial_bdy _ w

end Cell
end BUFM.Singular

end
end


-- RelativeIsomorphism
section



/-! # Comparison on relative homology and on disk classes -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}
variable {f : C(X,Y)}

namespace Compares
variable (e : Compares A D f n)

def onZ : Pair.Z A n →+ Pair.Z D n :=
  ((chains (n+1) f).comp (Pair.Z A n).subtype).codRestrict _
    fun z ↦ valid_maps e.respects z.prop

def induced : Relative A n →+ Relative D n :=
  QuotientAddGroup.map _ _ e.onZ fun _ h ↦ nulls_maps e.respects h

theorem induced_mk (z : Pair.Z A n) :
    e.induced (proj A n z) = proj D n (e.onZ z) := rfl

theorem proj_zero (z : Pair.Z A n) : proj A n z = 0 ↔ z.val ∈ nulls A (n+1) :=
  QuotientAddGroup.eq_zero_iff z

theorem induced_bijective : Function.Bijective e.induced := by
  constructor
  · intro x y h
    rw [← sub_eq_zero,← map_sub] at h
    rw [← sub_eq_zero]
    obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective (Pair.B A n) (x-y)
    change proj A n z = _ at hz
    rw [← hz,induced_mk,proj_zero] at h
    rw [← hz,proj_zero]
    exact e.cancels _ z.prop h
  intro y
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (Pair.B D n) y
  obtain ⟨c,hc,g⟩ := e.onto z.val z.prop
  refine ⟨proj A n ⟨c,hc⟩,?_⟩
  change proj D n (e.onZ ⟨c,hc⟩) = proj D n z
  rw [← sub_eq_zero,← map_sub,proj_zero]
  exact g

def carry : Relative A n ≃+ Relative D n :=
  AddEquiv.ofBijective e.induced e.induced_bijective

theorem carry_disk {s : C(Simplex (n+1),X)} (a : HasBoundaryIn A s)
    (b : HasBoundaryIn D (f.comp s)) :
    e.carry (diskClass s a) = diskClass (f.comp s) b := by
  change proj D n (e.onZ ⟨of s,_⟩) = _
  exact congrArg (proj D n) (Subtype.ext (chains_simplex f s))

theorem carry_id_disk (p : Compares A B (ContinuousMap.id X) n)
    {s : C(Simplex (n+1),X)} (a : HasBoundaryIn A s) (b : HasBoundaryIn B s) :
    p.carry (diskClass s a) = diskClass s b := by
  change proj B n (p.onZ ⟨of s,_⟩) = _
  exact congrArg (proj B n) (Subtype.ext (chains_id (X:=X) (n:=n+1) (of s)))

theorem carry_id_restrict (p : Compares A B (ContinuousMap.id X) n) (z : H X n) :
    p.carry (Pair.restrict A n z) = Pair.restrict B n z := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) z
  change proj B n (p.onZ (incl A n x)) = proj B n (incl B n x)
  exact congrArg (proj B n) (Subtype.ext (chains_id _))

end Compares

end Cell
end BUFM.Singular

end
end


-- SphereEvaluation
section


/-! # The integral dual of the top homology group of a sphere -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}

variable {G : Type u} [AddCommGroup G]

def evalOne (ω : ℤ ≃+ G) : (G →+ ℤ) ≃+ ℤ where
  toFun f := f (ω 1)
  invFun a := a • ω.symm.toAddMonoidHom
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    change f (ω 1) • ω.symm x = f x
    rw [smul_eq_mul,mul_comm,← smul_eq_mul,← map_zsmul,← map_zsmul,smul_eq_mul,
      mul_one,ω.apply_symm_apply]
  right_inv a := by
    change a • ω.symm (ω 1) = a
    rw [ω.symm_apply_apply,smul_eq_mul,mul_one]
  map_add' _ _ := rfl

end Cell
end BUFM.Singular

end
end


-- OneGeometricFrobenius
section



/-! # One geometric Frobenius at an unramified prime -/
noncomputable section
namespace BUFM.Primes
universe u v
variable {K : Type u} [Field K] {v : Place K} {w : RootIdeal K}
set_option maxHeartbeats 1800000

theorem IsFrobenius.difference {a b : GK K} (ha : IsFrobenius w v a)
    (hb : IsFrobenius w v b) : InertiaAt w (a * b⁻¹) := by
  apply inert_sub.mpr
  intro x
  obtain ⟨y,hy,ey⟩ := ha.2 (applyInt b⁻¹ x)
  obtain ⟨z,hz,ez⟩ := hb.2 (applyInt b⁻¹ x)
  have h : y - z = applyInt (a * b⁻¹) x - x := by
    rw [apply_mul]
    have hx : applyInt b (applyInt b⁻¹ x) = x := by rw [← apply_mul,mul_inv_cancel,apply_one]
    ext
    change y.val - z.val = (applyInt a (applyInt b⁻¹ x)).val - x.val
    rw [ey,ez,sub_sub_sub_cancel_right]
    exact congrArg (fun r : AInt K ↦ (applyInt a (applyInt b⁻¹ x)).val - r.val) hx
  exact h ▸ w.sub_mem hy hz

theorem Frobenius.align [NumberField K] {z t : Frobenius K} (h : z.v = t.v) :
    ∃ s : GK K, InertiaAt t.w ((z.moved s).φ * t.φ⁻¹) := by
  obtain ⟨g,hg⟩ := IntegralLevels.transitive t.v t.w z.w t.frob.1
    (h ▸ z.frob.1)
  have e : (z.moved g⁻¹).w = t.w := by
    change z.w.comap (ringAt (g⁻¹)⁻¹) = t.w
    rw [inv_inv]
    exact Ideal.ext hg
  refine ⟨g⁻¹,IsFrobenius.difference ?_ t.frob⟩
  have hx := (z.moved g⁻¹).frob
  rw [e,show (z.moved g⁻¹).v = t.v from h] at hx
  exact hx

theorem Unramified.conjugatingFrob [NumberField K] {D : Type u} [Group D]
    {s : GK K →* D} {z t : Frobenius K} (hs : Unramified s t.v) (h : z.v = t.v) :
    ∃ g : GK K, s g * s z.φ⁻¹ * (s g)⁻¹ = s t.φ⁻¹ := by
  obtain ⟨g,hg⟩ := Frobenius.align h
  have e := hs t.w t.frob.1 _ hg
  rw [map_mul,map_inv,mul_inv_eq_one] at e
  have e' : s (z.moved g).φ⁻¹ = s t.φ⁻¹ := by rw [map_inv,map_inv,e]
  rw [Frobenius.moved_geo,map_mul,map_mul,map_inv s g] at e'
  exact ⟨g,e'⟩

end BUFM.Primes
end

end
