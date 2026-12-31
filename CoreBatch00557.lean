import BUFM.SplitImage
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Module.Projective
import Positive.CoarseJoint
import BUFM.ImageLemma
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import BUFM.BuildSite
import BUFM.JetLinks
import BUFM.TruncatedBasis
import BUFM.GroupAlgebraCut
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.Pointwise
import CoreBatch00236
import CoreBatch00113
import CoreBatch00244


-- Positive.FreeDirectSummandsAndPreimagesOfTheirBasisColumns
section




/-! # A basis and a retraction of the actual image -/

noncomputable section
namespace BUFM
open Matrix
variable {A B T ι κ : Type*} [CommRing A] [CommRing B] [CommRing T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {D : Matrix ι ι B} {q : B →+* A}
/-- Coordinates on a free summand give a splitting with actual
preimages, even when the quadratic scalar is a zero divisor. -/
theorem SplitImage.of_complement
    (e : (κ → B) ≃ₗ[B] LinearMap.range D.mulVecLin)
    {W : Submodule B (ι → B)} (he : IsCompl (LinearMap.range D.mulVecLin) W) :
    Nonempty (SplitImage D κ) := by
  let M := LinearMap.range D.mulVecLin
  let P : (κ → B) →ₗ[B] (ι → B) := M.subtype.comp e.toLinearMap
  let L := e.symm.toLinearMap.comp (M.linearProjOfIsCompl W he)
  have honto : Function.Surjective D.mulVecLin.rangeRestrict := by
    rintro ⟨z,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨Y,hY⟩ := Module.projective_lifting_property D.mulVecLin.rangeRestrict e.toLinearMap honto
  have HP (x : κ → B) : L (P x) = x := by
    change e.symm (M.linearProjOfIsCompl W he (e x)) = _
    rw [Submodule.linearProjOfIsCompl_apply_left,e.symm_apply_apply]
  have HL (x : M) : P (L x) = x := by
    change (e (e.symm (M.linearProjOfIsCompl W he x))).val = _
    rw [Submodule.linearProjOfIsCompl_apply_left,e.apply_symm_apply]
  refine ⟨⟨LinearMap.toMatrix' Y,LinearMap.toMatrix' P,LinearMap.toMatrix' L,?_,?_,?_⟩⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    exact LinearMap.ext (fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hY x))
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    exact LinearMap.ext HP
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun x ↦ HL (D.mulVecLin.rangeRestrict x)

end BUFM

end


noncomputable section
namespace BUFM
open Matrix
variable {A B T ι κ : Type*} [CommRing A] [CommRing B] [CommRing T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {D : Matrix ι ι B} {q : B →+* A}
omit [DecidableEq ι] in
theorem SplitImage.complement (s : SplitImage D κ) :
    IsCompl (LinearMap.range D.mulVecLin) (LinearMap.ker s.L.mulVecLin) := by
  rw [← s.image_eq]
  have he : IsCompl (LinearMap.range s.P.mulVecLin)
      (LinearMap.ker (s.P.mulVecLin.rangeRestrict.comp s.L.mulVecLin)) := by
    apply LinearMap.isCompl_of_proj
    rintro ⟨x,y,rfl⟩
    apply Subtype.ext
    exact congrArg s.P.mulVec (s.left y)
  convert he using 1
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,Subtype.ext_iff]
  change s.L.mulVecLin x = 0 ↔ s.P.mulVecLin (s.L.mulVecLin x) = 0
  exact (map_eq_zero_iff _ (show Function.Injective s.P.mulVecLin from s.left.injective)).symm

end BUFM

end
end


-- Positive.TheDualClassOrderAtAnArbitraryMatchingPoint
section


/-! # Counting the dual classes at any matching residual point -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars₇" => Position ξ ι T J
local notation "SeriesRing₇" => MvPowerSeries Vars₇ Λ
local notation "baseMap₇" => MvPowerSeries.C Vars₇ Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open Characters CompactSupport
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

    {ys : Cells P → U} {k h c n : ℕ}
    (V : Site A.raw (K (σ n)) m A.old ys C p k h c loss)
local notation "κ₇" => ResidueField SeriesRing₇
local notation "t₇" => residue SeriesRing₇
local notation "resChar₇" => induced t₇ (induced baseMap₇ ν)
local notation "TW₇" => CompactSupport.cyclo (Additive Cˣ) V.ε k
local notation "Wᵣ₇" => A.raw.repr t₇ (μ := resChar₇) (fun _ ↦ rfl)
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000
variable [Finite (ResidueField (MvPowerSeries (Position ξ ι T J) Λ))]
    [CharP (ResidueField (MvPowerSeries (Position ξ ι T J) Λ)) p]
    [CharP (ResidueField (ResidueField (MvPowerSeries (Position ξ ι T J) Λ))) p]
    {rel : Finset A.ideal} (D : Conormal.Joint rel (residue (MvPowerSeries (Position ξ ι T J) Λ)))

theorem class_order_at_site (hd : Diagonal K σ) (hs : D.Sizes d (induced baseMap₇ ν) n)
    (bound : Bound p (5*k) ι D.R) (hp : Precision p k (0 : κ₇))
    (hi : A.ideal ≤ RingHom.ker t₇) (hf : Full rel)
    (r : V.G →* Point d resChar₇) (h : Match V.p₀ V.q₁ Wᵣ₇ r) :
    Nat.card (LinearMap.ker (jacobian t₇ rel).mulVecLin) *
      Nat.card (invariants (dual ((restricted d resChar₇).comp r) TW₇)) * Nat.card κ₇ ^ loss =
    Nat.card (dualClasses ((restricted d resChar₇).comp r) TW₇ V.Ω V.tr
      (localChoices V.s r (A.raw.marks t₇))) *
        Nat.card κ₇ ^ (Fintype.card ι * Fintype.card J) := by
  obtain ⟨ρ,hm,H,hloss,hscore⟩ := V.common D A.dense A.relative
    (Raw.series_substitution A.c) hd hs A.tags bound hp hi
  have hc := stabilized hd H.precision V.links hs.2.1 V.kernel V.killed
    (V.residual_tag t₇ (fun _ ↦ rfl) hm) (V.residual_matrix t₇ (fun _ ↦ rfl) hm)
    V.residualCyclo (V.at_old t₇ (μ := resChar₇) (fun _ ↦ rfl)) hm
  have he := jacobianEquiv hi hf hc
  have hr : r = ρ := by
    apply MonoidHom.ext
    intro g
    obtain ⟨w,hw⟩ := V.links.words.surjective (V.q₁ g)
    exact (h w g hw).symm.trans (hm w g hw)
  subst r
  have ht := H.pt a
  rw [hloss] at ht
  rw [Nat.card_congr he]
  exact ht

end Presentation
end BUFM.Polar

end
end


-- Positive.TheImageLemmaForAnyNonzeroSignedInteger
section


/-! # A signed integer in the finite precision image bound -/

noncomputable section
namespace BUFM
open Matrix
variable {A B T ι κ : Type*} [CommRing A] [CommRing B] [CommRing T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {D : Matrix ι ι B} {q : B →+* A}
def SplitImage.oppositeSign (s : SplitImage D κ) : SplitImage (-D) κ where
  P := s.P
  Y := -s.Y
  L := s.L
  applied := by rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,s.applied]
  retract := s.retract
  cover := by rw [Matrix.mul_neg,s.cover]

/-- The image bound for an arbitrary nonzero signed integer. The
nilpotence index need not equal the output precision. -/
theorem Precision.integral_image (hq : Function.Surjective q)
    (s : SplitImage (q.mapMatrix D) κ) {p s₀ l n : ℕ} {c : ℤ}
    [Fact p.Prime] [Module (ZMod (p^s₀)) B] [Module.Free (ZMod (p^s₀)) B]
    (hc : c ≠ 0) (hd : D * D = (c:B) • D)
    (hl : RingHom.ker q ^ (l+1) = ⊥) (hs : n + l * padicValNat p c.natAbs ≤ s₀)
    (g : B →+* T) (hg : (p:T)^n = 0) :
    Nonempty (SplitImage (g.mapMatrix D) κ) := by
  have h0 : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
  by_cases h : 0 ≤ c
  · have hc' : (c.natAbs : B) = (c : B) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
    exact finite_precision_image hq s h0 (by rw [hc']; exact hd) hl hs g hg
  · have hc' : (c.natAbs : B) = -(c : B) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h),Int.cast_neg]
    have hx : (-D)*(-D) = (c.natAbs : B) • (-D) := by
      rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,hd,hc',neg_smul,smul_neg,neg_neg]
    have hy : SplitImage (q.mapMatrix (-D)) κ := by rw [map_neg]; exact s.oppositeSign
    obtain ⟨z⟩ := finite_precision_image hq hy h0 hx hl hs g hg
    have hz := z.oppositeSign
    rw [map_neg,neg_neg] at hz
    exact ⟨hz⟩

end BUFM

end
end


-- Positive.OneBasisForAllBaseChangesAtTheOutputPrecision
section





/-! # The same columns over every further coefficient algebra -/

noncomputable section
namespace BUFM
open Matrix
variable {A B T ι κ : Type*} [CommRing A] [CommRing B] [CommRing T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {D : Matrix ι ι B} {q : B →+* A}
universe z

/-- A free direct summand after augmentation gives, at the asserted
output precision, one basis whose columns remain a basis of the
image over every further coefficient algebra. -/
theorem Precision.image_and_base_change [Nontrivial A] (hq : Function.Surjective q)
    {p s₀ l n : ℕ} {c : ℤ} [Fact p.Prime]
    [Module (ZMod (p^s₀)) B] [Module.Free (ZMod (p^s₀)) B]
    (hc : c ≠ 0) (hd : D * D = (c:B) • D)
    (hl : RingHom.ker q ^ l = ⊥) (hl' : 0 < l)
    (hs : n + (l-1) * padicValNat p c.natAbs ≤ s₀)
    [Module.Free A (LinearMap.range (q.mapMatrix D).mulVecLin)]
    {W : Submodule A (ι → A)} (hw : IsCompl (LinearMap.range (q.mapMatrix D).mulVecLin) W)
    (g : B →+* T) (hg : (p:T)^n = 0) :
    let k := Module.finrank A (LinearMap.range (q.mapMatrix D).mulVecLin)
    ∃ s : SplitImage (g.mapMatrix D) (Fin k),
      IsCompl (LinearMap.range (g.mapMatrix D).mulVecLin) (LinearMap.ker s.L.mulVecLin) ∧
      ∀ (R : Type z) [CommRing R] (φ : T →+* R),
        ∃ e : (Fin k → R) ≃ₗ[R] LinearMap.range (φ.mapMatrix (g.mapMatrix D)).mulVecLin,
          (∀ x, (e x).val = (s.P.map φ).mulVec x) ∧
          IsCompl (LinearMap.range (φ.mapMatrix (g.mapMatrix D)).mulVecLin)
            (LinearMap.ker (s.L.map φ).mulVecLin) := by
  let e := (Module.finBasis A (LinearMap.range (q.mapMatrix D).mulVecLin)).equivFun.symm
  obtain ⟨s⟩ := SplitImage.of_complement e hw
  have hx : RingHom.ker q ^ (l-1+1) = ⊥ := by rw [Nat.sub_add_cancel hl',hl]
  obtain ⟨s'⟩ := integral_image hq s hc hd hx hs g hg
  refine ⟨s',s'.complement,fun R _ φ ↦ ?_⟩
  exact ⟨(s'.baseChange φ).imageBasis,fun _ ↦ rfl,(s'.baseChange φ).complement⟩

end BUFM

end
end


-- Positive.TheSameDualInvariantsOverTheUnmarkedQuotient
section



/-! # The fixed image in the Tate dual before and after introducing the markings -/
noncomputable section
namespace BUFM.CompactSupport
universe u
variable {G S M N : Type u} [Group G] [Group S] [AddCommGroup M] [AddCommGroup N]
theorem dual_invariants_pullback (A : Action S M) (D : Action S N)
    (j : G →* S) (hj : Function.Surjective j) :
    invariants (dual (A.comp j) (D.comp j)) = invariants (dual A D) := by
  have h (g : G) (x : M →+ N) :
      dual (A.comp j) (D.comp j) g x = dual A D (j g) x := by
    ext1 y
    rw [dual_apply,dual_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,map_inv]
  ext x
  rw [mem_invariants,mem_invariants]
  exact ⟨fun a y ↦ by obtain ⟨g,rfl⟩ := hj y; rw [← h]; exact a g,
    fun a g ↦ (h g x).trans (a _)⟩

end BUFM.CompactSupport

end

noncomputable section
namespace BUFM.Polar
open CompactSupport Matrix Pattern Dual Marked Characters Induction FiniteTest Filter Topology
universe u
variable {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z}
    {p : ℕ} [Fact p.Prime]
variable {F : FixedBase d p} {J J' T U : Type u} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] {L : T → Type u} {m : Words U L J}
    {K : ℕ → Subgroup U} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
variable [Fintype ι] [DecidableEq ι] {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {ν : Z →* Rˣ} {X : LocalValues L d ν} {H₀ : Subgroup F.Γ}
    {N : Subgroup U} {r : U →* F.Γ} {e : U} {n loss : ℕ}
variable {ξ : Type u} {w : ξ → U} {z : Position ξ ι T J → R} {A : Raw w d ν z}

variable {Y : Origin A F v H₀} {ys : Cells P → U} {k h c : ℕ}

variable [Fintype T] [Fintype J] {C : Type u} [Field C]
namespace MarkedLevel
variable (M : MarkedLevel F H₀ m X e N r n loss)
    (hr : Ready Y m N r ys n k h c)
    {tr : Trace (W := Tors p k (Additive Cˣ)) M.Ω}
    (td : DualityData M.ε tr)

open IsLocalRing Jet
local notation "μ₆" => induced (residue R) ν
local notation "ω₆" => A.repr (residue R) (μ := μ₆) (fun _ ↦ rfl)
set_option maxHeartbeats 2100000
omit [Fintype T] [Fintype J] in
/-- At a ready level the residual representation is the pullback of
the one chosen over the fixed quotient, also on the real components. -/
theorem residual_at_fixed_quotient
    (hr : Ready Y m N r ys n k h c) (ρ : M.G →* Point d μ₆)
    (hm : Match M.p₀ M.q₁ ω₆ ρ) : ρ = Y.bar.comp M.β := by
  apply MonoidHom.ext
  intro g
  obtain ⟨i,hi⟩ := M.links.words.surjective (M.q₁ g)
  rw [MonoidHom.comp_apply,← M.over _ _ hi,← hr.tags i]
  exact (hm i g hi).symm

omit [Fintype T] [Fintype J] in
theorem fixed_dual_invariants
    (hr : Ready Y m N r ys n k h c) (ρ : M.G →* Point d μ₆)
    (hm : Match M.p₀ M.q₁ ω₆ ρ) :
    invariants (dual ((restricted d μ₆).comp ρ) (cyclo (Additive Cˣ) M.ε k)) =
    invariants (dual ((restricted d μ₆).comp Y.bar)
      (cyclo (Additive Cˣ) (F.ε.comp F.q) k)) := by
  rw [M.residual_at_fixed_quotient hr ρ hm]
  exact dual_invariants_pullback ((restricted d μ₆).comp Y.bar)
    (cyclo (Additive Cˣ) (F.ε.comp F.q) k) M.β (M.covers_fixed hr.onto)

end MarkedLevel
end BUFM.Polar

end
end


-- Positive.FreenessAtTruncatedPrimePrecision
section



/-! # Freeness over a prime power with ramified coefficient fields -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Coefficients IsLocalRing
universe u v z
set_option maxHeartbeats 1600000
variable {O A σ : Type u} [CommRing O] [IsDomain O] [CharZero O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] [CommRing A] [Finite σ]
    {p s : ℕ} [Fact p.Prime] [Algebra (Cut O (p^s)) A] [Module.Free (Cut O (p^s)) A]
include O in
/-- Freeness over the truncated discrete valuation ring suffices for
the precision calculation, even when the prime ramifies. -/
theorem Truncated.free_at_prime (σ : Type u) [Finite σ] (l : ℕ) :
    ∃ _ : Module (ZMod (p^s)) (Truncated.Ring σ A l),
      Module.Free (ZMod (p^s)) (Truncated.Ring σ A l) := by
  letI := alg O (p^s)
  letI := free_cut O p s
  letI := Algebra.compHom A (algebraMap (ZMod (p^s)) (Cut O (p^s)))
  haveI : IsScalarTower (ZMod (p^s)) (Cut O (p^s)) A :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : Module.Free (ZMod (p^s)) A := Module.Free.trans (S := Cut O (p^s))
  haveI := Truncated.free σ A l
  exact ⟨inferInstance,Module.Free.trans (S := A)⟩
end BUFM.Patch

end
end


-- Extended755.E215
section




/-! # Exhausting double cosets by closed subsets. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

/-- A finite double coset calculation with the right group exhausted by
compact subgroups. The representatives need not be known to be distinct. -/
structure Cells (G I : Type u) [Group G] [TopologicalSpace G] where
  B : Subgroup G
  N : Subgroup G
  w : I → G
  U : ℕ → Subgroup G
  closed : IsClosed (B : Set G)
  compact : ∀ k, IsCompact (U k : Set G)
  mono : Monotone U
  inside : ∀ k, U k ≤ N
  exhaust : ∀ x ∈ N, ∃ k, x ∈ U k
  cover : ∀ x, ∃ i, ∃ b ∈ B, ∃ n ∈ N, x = b * w i * n

namespace Cells
variable (C : Cells G I)

def orbit (i : I) : Set G := {x | ∃ b ∈ C.B, ∃ n ∈ C.N, x = b * C.w i * n}

def piece (i : I) (k : ℕ) : Set G :=
  {x | ∃ b ∈ C.B, ∃ n ∈ C.U k, x = b * C.w i * n}

def stable (R : Set G) : Prop :=
  ∀ b ∈ C.B, ∀ n ∈ C.N, ∀ x ∈ R, b*x*n ∈ R

def boundedAt (R : Set G) (i : I) : Prop :=
  ∀ x ∈ C.orbit i, ∃ k, x ∈ interior (Rᶜ ∪ C.piece i k)

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem grows (i : I) (h : k ≤ l) : C.piece i k ⊆ C.piece i l := by
  rintro _ ⟨b,hb,n,hn,rfl⟩
  exact ⟨b,hb,n,C.mono h hn,rfl⟩

theorem part (i : I) (k : ℕ) : C.piece i k ⊆ C.orbit i := by
  rintro _ ⟨b,hb,n,hn,rfl⟩
  exact ⟨b,hb,n,C.inside k hn,rfl⟩

theorem appears (h : x ∈ C.orbit i) : ∃ k, x ∈ C.piece i k := by
  obtain ⟨b,hb,n,hn,rfl⟩ := h
  obtain ⟨k,hk⟩ := C.exhaust n hn
  exact ⟨k,b,hb,n,hk,rfl⟩

theorem stays {b n : G} (hb : b ∈ C.B) (hn : n ∈ C.U k) (hx : x ∈ C.piece i k) :
    b*x*n ∈ C.piece i k := by
  obtain ⟨b',hb',n',hn',rfl⟩ := hx
  refine ⟨b*b',C.B.mul_mem hb hb',n'*n,(C.U k).mul_mem hn' hn,?_⟩
  simp only [mul_assoc]

theorem orbit_stable (i : I) : C.stable (C.orbit i) := by
  rintro b hb n hn _ ⟨b',hb',n',hn',rfl⟩
  refine ⟨b*b',C.B.mul_mem hb hb',n'*n,C.N.mul_mem hn' hn,?_⟩
  simp only [mul_assoc]

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem transport (h : C.stable R) {b n : G} (hb : b ∈ C.B) (hn : n ∈ C.N) :
    b*x*n ∈ R ↔ x ∈ R := by
  refine ⟨fun e ↦ ?_,h b hb n hn x⟩
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using
    h _ (C.B.inv_mem hb) _ (C.N.inv_mem hn) _ e

theorem remove (h : C.stable R) (i : I) : C.stable (R \ C.orbit i) := by
  intro b hb n hn x hx
  exact ⟨h b hb n hn x hx.1, fun he ↦ hx.2 ((C.transport (C.orbit_stable i) hb hn).mp he)⟩

theorem transitive {y : G} (hx : x ∈ C.orbit i) (hy : y ∈ C.orbit i) :
    ∃ b ∈ C.B, ∃ n ∈ C.N, y = b*x*n := by
  obtain ⟨b,hb,n,hn,rfl⟩ := hx
  obtain ⟨b',hb',n',hn',rfl⟩ := hy
  refine ⟨b'*b⁻¹,C.B.mul_mem hb' (C.B.inv_mem hb),n⁻¹*n',C.N.mul_mem (C.N.inv_mem hn) hn',?_⟩
  simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

theorem closed_piece [IsTopologicalGroup G] (i : I) (k : ℕ) :
    IsClosed (C.piece i k) := by
  have he : C.piece i k = (C.B : Set G) * {C.w i} * (C.U k : Set G) := by
    ext y
    constructor
    · rintro ⟨b,hb,n,hn,rfl⟩
      exact ⟨_,⟨b,hb,C.w i,rfl,rfl⟩,n,hn,rfl⟩
    rintro ⟨_,⟨b,hb,z,hz,rfl⟩,n,hn,rfl⟩
    rw [Set.mem_singleton_iff] at hz
    exact ⟨b,hb,n,hn,by rw [hz]⟩
  rw [he]
  exact (C.closed.mul_right_of_isCompact isCompact_singleton).mul_right_of_isCompact (C.compact k)

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E216
section


/-! # The Baire theorem and the existence of a relatively open orbit. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

def captured (R : Set G) (s : Finset I) : Prop := ∀ x ∈ R, ∃ i ∈ s, x ∈ C.orbit i

omit [Group G] in
theorem relative_interior {A : Set G} {x : R}
    (hx : x ∈ interior ((Subtype.val : R → G) ⁻¹' A)) :
    x.val ∈ interior (Rᶜ ∪ A) := by
  obtain ⟨U,hU,e⟩ := isOpen_induced_iff.mp (isOpen_interior
    (s:=(Subtype.val : R → G) ⁻¹' A))
  refine mem_interior.mpr ⟨U,?_,hU,?_⟩
  · intro y hy
    by_cases h : y ∈ R
    · have h' : (⟨y,h⟩ : R) ∈ (Subtype.val : R → G) ⁻¹' U := hy
      rw [e] at h'
      have h'' := interior_subset h'
      exact Or.inr h''
    exact Or.inl h
  rw [← e] at hx
  exact hx

theorem find_piece [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hr : IsClosed R) (hne : R.Nonempty)
    {s : Finset I} (h : C.captured R s) :
    ∃ i ∈ s, ∃ k, ∃ x ∈ R, x ∈ interior (Rᶜ ∪ C.piece i k) := by
  letI := hr.locallyCompactSpace
  letI : Nonempty R := hne.to_subtype
  let f (j : (↥s) × ℕ) := (Subtype.val : R → G) ⁻¹' C.piece j.1.val j.2
  have he : (⋃ j, f j) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi,hx⟩ := h x x.property
    obtain ⟨k,hk⟩ := C.appears hx
    exact mem_iUnion.mpr ⟨(⟨i,hi⟩,k),hk⟩
  have hc : ∀ j, IsClosed (f j) :=
    fun j ↦ (C.closed_piece _ _).preimage continuous_subtype_val
  obtain ⟨⟨i,k⟩,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc he
  exact ⟨i.val,i.property,k,x,x.property,relative_interior hx⟩

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem across_orbit [IsTopologicalGroup G] (hr : C.stable R) (hx : x ∈ R)
    (hp : x ∈ interior (Rᶜ ∪ C.piece i k)) : C.boundedAt R i := by
  have ht : x ∈ C.orbit i := C.part _ _ ((interior_subset hp).resolve_left (not_not.mpr hx))
  intro y hy
  obtain ⟨b,hb,n,hn,rfl⟩ := C.transitive ht hy
  obtain ⟨l,hl⟩ := C.exhaust n hn
  let U := interior (Rᶜ ∪ C.piece i k)
  let f (z : G) := b⁻¹ * z * n⁻¹
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have he (z : G) : b * f z * n = z := by
    simp [f,← mul_assoc]
  refine ⟨max k l,mem_interior.mpr ⟨f ⁻¹' U,?_,isOpen_interior.preimage hf,?_⟩⟩
  · intro z hz
    by_cases h : z ∈ R
    · have hz' : f z ∈ R := hr _ (C.B.inv_mem hb) _ (C.N.inv_mem hn) z h
      have ho : f z ∈ C.piece i k := (interior_subset (show f z ∈ U from hz)).resolve_left
        (not_not.mpr hz')
      have hh := C.stays hb (C.mono (le_max_right k l) hl) (C.grows i (le_max_left k l) ho)
      rw [he] at hh
      exact Or.inr hh
    exact Or.inl h
  change b⁻¹ * (b * x * n) * n⁻¹ ∈ U
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using hp

theorem closed_complement (h : IsClosed R) (hi : C.boundedAt R i) :
    IsClosed (R \ C.orbit i) := by
  rw [← isOpen_compl_iff,Set.diff_eq,Set.compl_inter,compl_compl]
  rw [isOpen_iff_mem_nhds]
  rintro y (hy|hy)
  · exact mem_of_superset (h.isOpen_compl.mem_nhds hy) subset_union_left
  obtain ⟨l,hl⟩ := hi y hy
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hl) (union_subset_union (Subset.refl _) (C.part i l))

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E217
section


/-! # A uniform bound for compact support and induction on the remaining orbits. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem compact_part {A : Set G} (hn : C.boundedAt R i)
    (ha : IsCompact A) (h : A ⊆ R) (hi : A ⊆ C.orbit i) :
    ∃ k, A ⊆ C.piece i k := by
  let V := fun k ↦ interior (Rᶜ ∪ C.piece i k)
  have hV : Monotone V := fun _ _ hk ↦
    interior_mono (union_subset_union (Subset.refl _) (C.grows i hk))
  obtain ⟨k,hk⟩ := ha.elim_directed_cover V (fun _ ↦ isOpen_interior)
    (fun x hx ↦ mem_iUnion.mpr (hn x (hi hx))) hV.directed_le
  refine ⟨k,fun x hx ↦ ?_⟩
  exact (interior_subset (hk hx)).resolve_left (not_not.mpr (h hx))

theorem compact_representatives (hn : C.boundedAt R i) (hr : IsClosed R)
    (hs : C.stable R) {K : Set G} (hK : IsCompact K)
    (hI : ∀ x : G, ∃ b ∈ C.B, ∃ y ∈ K, x = b*y)
    {T : Set G} (ht : IsClosed T)
    (hT : ∀ b ∈ C.B, ∀ y, b*y ∈ T → y ∈ T)
    (ht' : R ∩ T ⊆ C.orbit i) : ∃ k, R ∩ T ⊆ C.piece i k := by
  obtain ⟨k,hk⟩ := C.compact_part hn (hK.inter_right (hr.inter ht))
    (fun _ h ↦ h.2.1) (fun _ h ↦ ht' h.2)
  refine ⟨k,?_⟩
  rintro x ⟨hx,hx'⟩
  obtain ⟨b,hb,y,hy,rfl⟩ := hI x
  have e : y ∈ R := (C.transport hs hb C.N.one_mem).mp (by rw [mul_one]; exact hx)
  have he := C.stays hb (C.U k).one_mem (hk ⟨hy,e,hT b hb y hx'⟩)
  rwa [mul_one] at he

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem reduce_by_orbits [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [Fintype I] (P : Set G → Finset I → Prop)
    (last : ∀ s, P ∅ s)
    (step : ∀ R s i, i ∈ s → IsClosed R → C.stable R → C.boundedAt R i →
      P (R \ C.orbit i) (s.erase i) → P R s) : P univ Finset.univ := by
  have p (s : Finset I) : ∀ R, IsClosed R → C.stable R → C.captured R s → P R s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro R hR hS hC
      rcases Set.eq_empty_or_nonempty R with rfl|hn
      · exact last s
      obtain ⟨i,hi,k,x,hx,hp⟩ := C.find_piece hR hn hC
      have h := C.across_orbit hS hx hp
      apply step R s i hi hR hS h
      refine ih _ (Finset.erase_ssubset hi) _ (C.closed_complement hR h) (C.remove hS i) ?_
      rintro y ⟨hy,hy'⟩
      obtain ⟨j,hj,hj'⟩ := hC y hy
      exact ⟨j,Finset.mem_erase.mpr ⟨fun he ↦ hy' (he ▸ hj'),hj⟩,hj'⟩
  apply p _ _ isClosed_univ (fun _ _ _ _ _ _ ↦ mem_univ _)
  intro y _
  obtain ⟨i,hi⟩ := C.cover y
  exact ⟨i,Finset.mem_univ _,hi⟩

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E218
section





/-! # Subspaces of the Jacquet quotient defined by a closed invariant set. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

def vanish (R : Set G) : Submodule F (induced η) where
  carrier := {f | ∀ x ∈ R, f.val x = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro f g hf hg x hx
    change f.val x + g.val x = _
    rw [hf x hx,hg x hx,add_zero]
  smul_mem' := by
    intro a f hf x hx
    change a * f.val x = _
    rw [hf x hx,mul_zero]

abbrev Jac := induced η ⧸ coinvKer (action η) C.N

abbrev project : induced η →ₗ[F] C.Jac η := Torus.image (action η) C.N

def layer (R : Set G) : Submodule F (C.Jac η) :=
  (C.vanish η R).map (C.project η)

theorem layer_start : C.layer η univ = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨f,hf,rfl⟩
  have he : f = 0 := Subtype.ext (funext fun x ↦ hf x (mem_univ _))
  rw [he,map_zero]
  exact Submodule.zero_mem _

theorem layer_end : C.layer η ∅ = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨f,rfl⟩ := (coinvKer (action η) C.N).mkQ_surjective x
  exact ⟨f,fun _ h ↦ False.elim h,rfl⟩

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

theorem support_closed (f : induced η) : IsClosed {x | f.val x ≠ 0} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have h : Tendsto (fun y ↦ x⁻¹*y) (𝓝 x) (𝓝 1) := by
    simpa using (continuous_const (y:=x⁻¹) |>.mul continuous_id).tendsto x
  filter_upwards [h.eventually f.prop.2] with y hy
  have he := hy x
  rw [mul_inv_cancel_left] at he
  change ¬f.val y ≠ 0
  rw [he]
  exact hx

theorem support_bound (hr : IsClosed R) (hs : C.stable R) (hp : C.boundedAt R i)
    {K : Set G} (hK : IsCompact K) (hI : ∀ x : G, ∃ b ∈ C.B, ∃ y ∈ K, x = b*y)
    {f : induced η} (hf : f ∈ C.vanish η (R \ C.orbit i)) :
    ∃ l, ∀ x ∈ R, f.val x ≠ 0 → x ∈ C.piece i l := by
  obtain ⟨l,hl⟩ := C.compact_representatives hp hr hs hK hI (C.support_closed η f)
    (fun b hb y h e ↦ h ((f.prop.1 ⟨b,hb⟩ y).trans (by rw [e,mul_zero])))
    (fun x h ↦ Classical.byContradiction fun hx ↦ h.2 (hf x ⟨h.1,hx⟩))
  exact ⟨l,fun x hx h ↦ hl ⟨hx,h⟩⟩

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E219
section


/-! # Averaging by a finite orbit while retaining support. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

theorem shifted_sum {Z : Type u} [Fintype Z] (r : Z → G) (hr : ∀ z, r z ∈ C.N)
    (f : induced η) :
    C.project η (∑ z, action η (r z) f) = (Fintype.card Z:F) • C.project η f := by
  rw [map_sum]
  calc
    _ = ∑ _ : Z, C.project η f :=
      Finset.sum_congr rfl (fun z _ ↦ Torus.fixed _ (hr z) f)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

theorem sum_at {Z : Type u} [Fintype Z] (r : Z → G) (f : induced η) (x : G) :
    (∑ z, action η (r z) f).val x = ∑ z, f.val (x*r z) := by
  rw [Submodule.coe_sum,Finset.sum_apply]
  rfl

def onPiece (R : Set G) (i : I) (f : induced η) : Prop :=
  ∀ x ∈ R, f.val x ≠ 0 → x ∈ C.piece i 0

theorem onPiece_sum (hs : C.stable R) {f : induced η} (hf : C.onPiece η R i f)
    {Z : Type u} [Fintype Z] {r : Z → G} (hr : ∀ z, r z ∈ C.U 0) :
    C.onPiece η R i (∑ z, action η (r z) f) := by
  intro x hx hn
  rw [C.sum_at] at hn
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hy : x*r z ∈ R := by
    simpa using hs 1 C.B.one_mem _ (C.inside 0 (hr z)) _ hx
  have hh := C.stays C.B.one_mem ((C.U 0).inv_mem (hr z)) (hf _ hy hz)
  simpa using hh

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

def averaged (f : induced η) : Prop := ∀ y, ∀ u ∈ C.U 0, f.val (y*u) = f.val y

theorem average [CharZero F] (hs : C.stable R) {f : induced η} (hf : C.onPiece η R i f) :
    ∃ g : induced η, C.onPiece η R i g ∧ C.averaged η g ∧ C.project η g = C.project η f := by
  let r := (action η).comp (C.U 0).subtype
  obtain ⟨H,hH,he⟩ := compact_smooth η (C.compact 0) f
  let N := H.normalCore
  letI := Fintype.ofFinite (C.U 0 ⧸ N)
  let a := (Fintype.card (C.U 0 ⧸ N):F)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let s := fun z : C.U 0 ⧸ N ↦ z.out.val
  have hh : ∀ z, s z ∈ C.U 0 := fun z ↦ z.out.prop
  have ht : total r N f = ∑ z, action η (s z) f := by
    rw [total,LinearMap.sum_apply]
    rfl
  let g := a⁻¹ • total r N f
  have hg : g ∈ FixSpace r := (FixSpace r).smul_mem _
    (average_fixed N (fun t h ↦ he t (H.normalCore_le h)))
  refine ⟨g,?_,?_,?_⟩
  · intro x hx hn
    apply C.onPiece_sum η hs hf hh x hx
    intro e
    apply hn
    change a⁻¹ * (total r N f).val x = _
    rw [ht,e,mul_zero]
  · intro y u hu
    exact congrArg (fun t : induced η ↦ t.val y) (hg ⟨u,hu⟩)
  · unfold g
    rw [ht,map_smul,C.shifted_sum η s (fun z ↦ C.inside _ (hh z))]
    exact inv_smul_smul₀ ha _

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E220
section


/-! # A diagonal translation followed by a compact unipotent average. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

structure Directions (T : Type u) [CommGroup T] where
  diag : T →* G
  normalizes : ∀ t, diag t ∈ C.N.normalizer
  permutes : ∀ i t, C.w i * diag t * (C.w i)⁻¹ ∈ C.B
  contracts : ∀ k, ∃ t, ∀ n ∈ C.U k, diag t * n * (diag t)⁻¹ ∈ C.U 0

variable (D : C.Directions T)

def shift (i : I) (t : T) : C.B := ⟨_,D.permutes i t⟩

theorem expansion (b n : G) (i : I) (t : T) :
    b * C.w i * n * D.diag t =
      b * (C.shift D i t).val * C.w i * ((D.diag t)⁻¹ * n * D.diag t) := by
  unfold shift
  dsimp
  simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]

theorem preserves (hs : C.stable R) (t : T) (hx : x ∈ R) : x * D.diag t ∈ R := by
  obtain ⟨j,b,hb,n,hn,rfl⟩ := C.cover x
  have h : (D.diag t)⁻¹ * n * D.diag t ∈ C.N := by
    have h' := (Subgroup.mem_normalizer_iff.mp (C.N.normalizer.inv_mem
      (D.normalizes t)) n).mp hn
    rwa [inv_inv] at h'
  rw [C.expansion D]
  exact hs _ (C.B.mul_mem hb (D.permutes j t)) _ h _ ((C.transport hs hb hn).mp hx)

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

omit [IsTopologicalGroup G] in
theorem contract_back {t : T} (h : ∀ n ∈ C.U k, D.diag t * n * (D.diag t)⁻¹ ∈ C.U 0)
    (he : x * D.diag t ∈ C.piece i k) : x ∈ C.piece i 0 := by
  obtain ⟨b,hb,n,hn,hx⟩ := he
  have e : x = b * C.w i * n * D.diag t⁻¹ := by
    rw [map_inv,← hx,mul_inv_cancel_right]
  rw [e,C.expansion D]
  refine ⟨_,C.B.mul_mem hb (C.shift D i t⁻¹).prop,_,?_,rfl⟩
  rw [map_inv,inv_inv]
  exact h n hn

theorem translated_bound (hs : C.stable R) (t : T)
    (h : ∀ n ∈ C.U k, D.diag t * n * (D.diag t)⁻¹ ∈ C.U 0)
    {f : induced η} (hf : ∀ x ∈ R, f.val x ≠ 0 → x ∈ C.piece i k) :
    C.onPiece η R i (action η (D.diag t) f) := fun _ hx hn ↦
  C.contract_back D h (hf _ (C.preserves D hs t hx) hn)

include D in
theorem supported_representative [CharZero F] (hr : IsClosed R) (hs : C.stable R)
    (hp : C.boundedAt R i) {K : Set G} (hK : IsCompact K)
    (hI : ∀ x : G, ∃ b ∈ C.B, ∃ y ∈ K, x = b*y)
    {f : induced η} (hf : f ∈ C.vanish η (R \ C.orbit i)) :
    ∃ (t : T) (g : induced η), C.onPiece η R i g ∧ C.averaged η g ∧
      C.project η g = C.project η (action η (D.diag t) f) := by
  obtain ⟨l,hl⟩ := C.support_bound η hr hs hp hK hI hf
  obtain ⟨t,ht⟩ := D.contracts l
  exact ⟨t,C.average η hs (C.translated_bound η D hs t ht hl)⟩

end Cells

end BUFM.PositiveBG.CellCalculation

end
end
