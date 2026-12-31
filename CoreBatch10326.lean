import CoreBatch10272
import CoreBatch10255
import CoreBatch10250
import CoreBatch00190
import CoreBatch10305
import CoreBatch10292
import CoreBatch10319
import CoreBatch00128


-- Positive.CompatibleTate
section



/-! # Extension of the centring character to the final totally real field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Isobaric
namespace AtCoefficient
variable {p n : ℕ} [Fact p.Prime] {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {D : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D.D} {x : GK K}
namespace Tate

open SinglePlace
variable {M : Subgroup (GK K)} {δ : M → D.Dˣ} {χ : GK K →* D.Dˣ}
    {σ : GK L →* GK L} {δ' ξ : GK L →* D.Dˣ}

omit [NumberField K] [NumberField L] in
theorem transfer (h : Centering κ σ n δ' ξ) (j : M → GK L)
    (he : ∀ x, epsilon L p (j x) = epsilon K p x.val) (hd : ∀ x, δ' (j x) = δ x)
    (ho : p ≠ 2 → ∀ x : M, δ x = finitePart K κ n x.val)
    (ht : p = 2 → ∀ x : M, δ x = 1) :
    ∃ χ : GK K →* D.Dˣ, Formula κ n χ M δ ∧ ∀ x : M, χ x.val = ξ (j x) := by
  have hv (x : M) (m : ℤ) : cyclicPower L κ m (j x) = cyclicPower K κ m x.val := by
    rw [value,value,cyc,cyc,MonoidHom.comp_apply,MonoidHom.comp_apply,he]
  by_cases hp : p = 2
  · obtain ⟨m,hm,hξ⟩ := h.dyadic hp
    refine ⟨_,.dyadic hp m hm rfl (ht hp),?_⟩
    intro x
    rw [hξ,hv]
  obtain ⟨s⟩ := odd_choice K κ n hp
  refine ⟨s.r,.odd hp s rfl (ho hp),?_⟩
  intro x
  refine square_eq (odd_residue_two _ hp) (s.red _) (h.odd hp _) ?_
  rw [s.square,h.square,hd,ho hp,hv]
  rfl

end Tate
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.StandardMultiplier
section




/-! # The two multipliers on the paired initial representation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}

/-- An odd residual power or the trivial dyadic factor. -/
def Standard (_Y : D.LaunchAny P J c η O) : Prop :=
  (p ≠ 2 → η = oddChar p (Fintype.card (Rows (D.JAny × Fin n) O)) U.D.D D.j) ∧
    (p = 2 → η = 1)

theorem odd_standard (hp : p ≠ 2)
    (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
      (oddFactorAny V) PEmpty.{u+1}) : Y.Standard :=
  ⟨fun _ ↦ rfl,fun ht ↦ (hp ht).elim⟩

omit [NumberField M] in
theorem two_standard (hp : p = 2) (Y : D.LaunchAny P J c 1 O) :
    Y.Standard :=
  ⟨fun ht ↦ (ht hp).elim,fun _ ↦ rfl⟩

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FunctorialAbelianQuotient
section


/-! # The induced map on Hausdorff abelianizations of topological groups -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

universe a b
variable {M : Type a} {N : Type b} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [Group N] [TopologicalSpace N] [IsTopologicalGroup N] (f : M →* N) (hc : Continuous f)

def mapAb (hc : Continuous f) : TopologicalAbelianization M →* TopologicalAbelianization N :=
  letI : T2Space (TopologicalAbelianization N) := by
    haveI := Subgroup.isClosed_topologicalClosure (commutator N)
    exact inferInstanceAs (T2Space (N ⧸ (commutator N).topologicalClosure))
  let g := (NormSymbol.projection N).comp f
  have hg : Continuous g :=
    (show Continuous (NormSymbol.projection N) from QuotientGroup.continuous_mk).comp hc
  QuotientGroup.lift (commutator M).topologicalClosure g
    (Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker g)
      (isClosed_eq hg continuous_const))

theorem apply_ab (x : M) :
    mapAb f hc (NormSymbol.projection _ x) = NormSymbol.projection _ (f x) := rfl

theorem ab_injective [CompactSpace M] [T2Space N] (h : Function.Bijective f) :
    Function.Injective (mapAb f hc) := by
  let e := MulEquiv.ofBijective f h
  have he : Continuous e.toEquiv := hc
  have hi : Continuous e.symm.toMonoidHom :=
    he.homeoOfEquivCompactToT2.symm.continuous
  have hl : Function.LeftInverse (mapAb _ hi) (mapAb f hc) := by
    intro x
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (commutator M).topologicalClosure x
    rw [← hy]
    exact congrArg (NormSymbol.projection M) (e.symm_apply_apply y)
  exact hl.injective

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.RestrictedHodgeDegrees
section


/-! # A labelled Hodge basis on the character lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Fermat Coefficient OrderedFlag Integral
open scoped Classical
variable {e : ι ≃ Index D.r}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000

namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)

open Bundle Hodge Ordinary
variable {ζ : K} (J : Path δ pr Q')
    (C : CompletionData (T.scalars.comp T.κ))
    (τ : AlgebraicClosure K →+* Closure T.V.D)

omit [NumberField H] [NumberField L] [Algebra L H] in
theorem restricted_degrees (hz : IsPrimitiveRoot ζ D.m)
    {u₀ : (ZMod D.m)ˣ} (he : T.placeEmbedding τ ζ = T.root.val ^ u₀.val.val)
    (X : T.FullHT J ζ C τ) :
    ∃ j : ι → X.variation.I, (∀ t, X.variation.w (j t) = katzWeight u₀ (labels D e) t) ∧
      ∃ R : GL ι C.C, (T.basisOn h).U.map (C.i.comp T.scalars) * R.val = X.Y.U.submatrix id j := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [rank_eq e];have := D.n_pos;omega)
  have hf : Function.Injective T.scalars :=
    (base T.V).injective.comp (IsFractionRing.injective _ _)
  have hr : IsPrimitiveRoot T.root.val D.m :=
    (IsPrimitiveRoot.coe_units_iff.mpr T.primitive).map_of_injective hf
  obtain ⟨j,hj,hs,hw⟩ := X.variation.select_rows (admissible D e) hf T.primitive
    (T.order_unit h).val_inv_mul (hz.map_of_injective (T.placeEmbedding τ).injective) hr he
  exact ⟨j,hw,projected_basis (T.basisOn h) (T.order_unit h).val_inv_mul X.Y j hj hs⟩

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.RestrictedHodgeComparison
section


/-! # The labelled semilinear basis on the selected cohomology -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Fermat Coefficient OrderedFlag Integral
open scoped Classical
variable {e : ι ≃ Index D.r}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000

namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)

open Bundle Hodge Ordinary
variable {ζ : K} (J : Path δ pr Q')
    (C : CompletionData (T.scalars.comp T.κ))
    (τ : AlgebraicClosure K →+* Closure T.V.D)

omit [NumberField H] [NumberField L] [Algebra L H] in
theorem restricted_HT (hz : IsPrimitiveRoot ζ D.m)
    {u₀ : (ZMod D.m)ˣ} (he : T.placeEmbedding τ ζ = T.root.val ^ u₀.val.val)
    (X : T.FullHT J ζ C τ) :
    letI := matrixOrder ι
    C.BasisAt ((T.lattice h).extended J) τ (katzWeight u₀ (labels D e)) := by
  letI := matrixOrder ι
  obtain ⟨j,hw,R,hR⟩ := T.restricted_degrees h J C τ hz he X
  obtain ⟨S,hS⟩ := fixed_ring T.κ T.scalars C
  refine ⟨S,R,fun α hc hκ ha ↦ ?_⟩
  have hv := hS α hκ ha
  refine ⟨fun g i l ↦ hv (((T.lattice h).fibre J g).val i l),fun g hg ↦ ?_⟩
  let P := T.basisOn h
  let f := C.i.comp T.scalars
  let M : Matrix ι ι T.V.D := ((T.lattice h).fibre J g).val
  have hu : P.L.map f * P.U.map f = 1 := by rw [← Matrix.map_mul,P.lu];exact f.mapMatrix.map_one
  have ha' : (P.U.map f).map α.toRingHom = P.U.map f := by
    ext l i
    exact hv (P.U l i)
  have hM : T.s (J.inside g) * P.U = P.U * M :=
    (T.summands h).full_action_on_columns P _ (J.positive g)
  have hx : f.mapMatrix (T.s (J.inside g)) * P.U.map f = P.U.map f * M.map f := by
    change (T.s (J.inside g)).map f * P.U.map f = _
    rw [← Matrix.map_mul,hM,Matrix.map_mul]
  have ht := descend_action _ (P.L.map f) _ _ R hR hu _ _ hx _ ha' _
    (X.comparison α hc hv g hg)
  simp only [Function.comp_def,hw] at ht
  exact ht

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.KatzGradingFromComparison
section


/-! # Labelled weights from the unprojected Hodge comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Fermat Coefficient OrderedFlag Integral
open scoped Classical
variable {e : ι ≃ Index D.r}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000

namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)

open Bundle Hodge Ordinary
variable {ζ : K} (J : Path δ pr Q')
    (C : CompletionData (T.scalars.comp T.κ))
    (τ : AlgebraicClosure K →+* Closure T.V.D)

omit [NumberField H] [NumberField L] [Algebra L H] in
theorem labelled (hz : IsPrimitiveRoot ζ D.m) (B : T.HodgeComparison J ζ) :
    letI := matrixOrder ι
    KatzGrading (T.lattice h).iota ((T.lattice h).extended J) e ζ T.root.val := by
  letI := matrixOrder ι
  obtain ⟨C,hC⟩ := B
  intro w hw
  refine ⟨Function.bijective_id,C,fun τ ↦ ?_⟩
  obtain ⟨X⟩ := hC τ
  exact T.restricted_HT h J C τ hz (hw (T.placeEmbedding τ)) X

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DyadicMiddleSystems
section


/-! # Simultaneous geometric inputs on unprojected integral cohomology -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive MiddleActions (Λ : CoefficientTheory.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (T : PencilSystem Q d hz e P A 2 (unit_at_two D k))
    (R : PencilSystem Q d hz e P A ℓ (unit_at_auxiliary (k := k₁) hd))
    (points : GeometricPoints Λ hn P e ζ T.lattice R.lattice T.mon.characterRoot R.mon.characterRoot
      (punctures T.mon R.mon (unit_at_two D k) (unit_at_auxiliary hd)))

def MiddleFamilies (Λ : CoefficientTheory.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        MiddleActions Λ Q hn d hz e k ℓ hd k₁

theorem MiddleActions.projected (h : MiddleActions Λ Q hn d hz e k ℓ hd k₁) :
    ProjectedActions Λ Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A T R points =>
    exact .sheaves pr cont P classify T.lattice R.lattice A T.mon R.mon T.zero R.zero points

theorem MiddleFamilies.projected (h : MiddleFamilies Λ) : ProjectedFamilies Λ := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).projected⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.PencilTraceComparison
section



/-! # A common finite set for both coefficient primes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Fermat Coefficient OrderedFlag Integral
open scoped Classical
variable {e : ι ≃ Index D.r}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000

namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)

open GoodPencil
variable {ζ t : K} {v : Place K} (J : Path δ pr Q')
local instance commonResidue (w : Place K) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val


open RelativeFrobenius Ordinary
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime] (R : Middle δ pr e k₁ ℓ)
    (h₁ : (D.m : k₁) ≠ 0)

omit [NumberField H] [NumberField L] [Algebra L H] in
theorem shared (hz : IsPrimitiveRoot ζ D.m) (ht : t ^ D.m ≠ 1)
    (hT : T.moving J hz t) (hR : R.moving J hz t) :
    letI := matrixOrder ι
    FixedSingle D.m T.root R.root (base T.V) (base R.V) ((T.lattice h).fibre J)
      ((R.lattice h₁).fibre J) := by
  letI := matrixOrder ι
  obtain ⟨S,hS,hs⟩ := (AtGood.pair hT hR).pair (outside_finite t ht)
  refine ⟨S,hS,fun z hv ↦ ?_⟩
  obtain ⟨⟨⟨u₁,hf₁⟩,⟨u₂,hf₂⟩⟩,⟨r⟩⟩ := hs z hv
  refine ⟨T.restrict_unramified h J u₁,R.restrict_unramified h₁ J u₂,fun d hd ↦ ?_⟩
  haveI := res_max z.v
  exact .geometric (Diagonal.power (labels D e) (PositiveBG.Orientation.tag_primitive hz r.good))
    (GoodPencil.count r.geometric (Primes.norm z.v ^ d))
    (T.single h J hz r (hf₁ r d hd)) (R.single h₁ J hz r (hf₂ r d hd))

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.SeparateMovingPoints
section



/-! # Fibrewise comparison from separate integral cohomologies -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}



open Coefficient
variable {T : Middle (quadraticSign Q d) pr e k 2}
    {R : Middle (quadraticSign Q d) pr e k₁ ℓ}
    {h : (D.m : k) ≠ 0} {h₁ : (D.m : k₁) ≠ 0} {hz : IsPrimitiveRoot ζ D.m}
    {C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system}
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 620000

def MovingPoints (Λ : CoefficientTheory.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m)
    (T : Middle (quadraticSign Q d) pr e k 2) (R : Middle (quadraticSign Q d) pr e k₁ ℓ)
    (h : (D.m : k) ≠ 0) (h₁ : (D.m : k₁) ≠ 0)
    (C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1), (∀ v : Place H, Primes.below v = ℓ → Small v t 1) →
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      let A := R.lattice h₁
      T.moving J ht' (algebraMap H K t) ∧ R.moving J ht' (algebraMap H K t) ∧
        KatzGrading A.iota (A.extended J) e (algebraMap N K ζ) R.root.val ∧
        FermatReductions ℓ e (A.extended J) ∧ Λ.regularCrystal A.κ (base A.V) (A.fibre J) ∧
        Boundary C.E ℓ (algebraMap H K t) (A.extended J)

omit [NumberField N] in
theorem MovingPoints.geometric (a : MovingPoints Λ hn P e hz T R h h₁ C) :
    GeometricPoints Λ hn P e ζ (T.lattice h) (R.lattice h₁) T.root R.root C := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht hm
  obtain ⟨a₁,a₂,b,c⟩ := a w z Q' hr hd hs t ht hm
  have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
    rw [← map_pow]
    exact fun u ↦ ht ((algebraMap H K).injective (u.trans (map_one _).symm))
  exact ⟨b,T.shared h _ R h₁ (hz.map_of_injective (algebraMap N K).injective) ht' a₁ a₂,c⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.UnprojectedHodgePoints
section




/-! # All sections with the full equivariant Hodge comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}



open Coefficient
variable {T : Middle (quadraticSign Q d) pr e k 2}
    {R : Middle (quadraticSign Q d) pr e k₁ ℓ}
    {h : (D.m : k) ≠ 0} {h₁ : (D.m : k₁) ≠ 0} {hz : IsPrimitiveRoot ζ D.m}
    {C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system}
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 620000

def GradedPoints (Λ : CoefficientTheory.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m)
    (T : Middle (quadraticSign Q d) pr e k 2) (R : Middle (quadraticSign Q d) pr e k₁ ℓ)
    (h : (D.m : k) ≠ 0) (h₁ : (D.m : k₁) ≠ 0)
    (C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1), (∀ v : Place H, Primes.below v = ℓ → Small v t 1) →
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      let A := R.lattice h₁
      T.moving J ht' (algebraMap H K t) ∧ R.moving J ht' (algebraMap H K t) ∧
        R.HodgeComparison J (algebraMap N K ζ) ∧
        FermatReductions ℓ e (A.extended J) ∧ Λ.regularCrystal A.κ (base A.V) (A.fibre J) ∧
        Boundary C.E ℓ (algebraMap H K t) (A.extended J)

omit [NumberField N] in
theorem GradedPoints.moving (a : GradedPoints Λ hn P e hz T R h h₁ C) :
    MovingPoints Λ hn P e hz T R h h₁ C := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht hm
  obtain ⟨a₁,a₂,b,c⟩ := a w z Q' hr hd hs t ht hm
  exact ⟨a₁,a₂,R.labelled h₁ _ (hz.map_of_injective (algebraMap N K).injective) b,c⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DyadicGradedSystems
section


/-! # Trace and Hodge comparison on all arithmetic sections -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive GradedActions (Λ : CoefficientTheory.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (T : PencilSystem Q d hz e P A 2 (unit_at_two D k))
    (R : PencilSystem Q d hz e P A ℓ (unit_at_auxiliary (k := k₁) hd))
    (points : GradedPoints Λ hn P e hz T.middle R.middle (unit_at_two D k) (unit_at_auxiliary hd)
      (punctures T.mon R.mon (unit_at_two D k) (unit_at_auxiliary hd)))

def GradedFamilies (Λ : CoefficientTheory.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        GradedActions Λ Q hn d hz e k ℓ hd k₁

theorem GradedActions.middle (h : GradedActions Λ Q hn d hz e k ℓ hd k₁) :
    MiddleActions Λ Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A T R points =>
    exact .sheaves pr cont P classify A T R (MovingPoints.geometric (hz := hz) (GradedPoints.moving (hz := hz) points))

theorem GradedFamilies.middle (h : GradedFamilies Λ) : MiddleFamilies Λ := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).middle⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DyadicMovingSystems
section


/-! # Comparison on every arithmetic section -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive MovingActions (Λ : CoefficientTheory.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (T : PencilSystem Q d hz e P A 2 (unit_at_two D k))
    (R : PencilSystem Q d hz e P A ℓ (unit_at_auxiliary (k := k₁) hd))
    (points : MovingPoints Λ hn P e hz T.middle R.middle (unit_at_two D k) (unit_at_auxiliary hd)
      (punctures T.mon R.mon (unit_at_two D k) (unit_at_auxiliary hd)))

def MovingFamilies (Λ : CoefficientTheory.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        MovingActions Λ Q hn d hz e k ℓ hd k₁

theorem MovingActions.middle (h : MovingActions Λ Q hn d hz e k ℓ hd k₁) :
    MiddleActions Λ Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A T R points =>
    exact .sheaves pr cont P classify A T R points.geometric

theorem MovingFamilies.middle (h : MovingFamilies Λ) : MiddleFamilies Λ := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).middle⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheFieldFixedByRationalInertia
section


/-! # The closed inertia group and its fixed field -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

theorem closed (p : ℕ) [Fact p.Prime] : IsClosed (Inertial.subgroup p : Set (G p)) := by
  apply isClosed_of_closure_subset
  intro g hg x
  let E := IntermediateField.adjoin ℚ_[p] ({x.val} : Set (A p))
  letI : FiniteDimensional ℚ_[p] E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x.val)
  have ho := E.fixingSubgroup_isOpen.leftCoset g
  obtain ⟨s,⟨h,hh,rfl⟩,hs⟩ := mem_closure_iff.mp hg _ ho
    ⟨1,E.fixingSubgroup.one_mem,mul_one g⟩
  have he : (g*h) x.val = g x.val := congrArg g
    ((E.mem_fixingSubgroup_iff h).mp hh _ (IntermediateField.mem_adjoin_simple_self _ _))
  obtain ⟨y,hy,hy'⟩ := hs x
  exact ⟨y,hy,hy'.trans (congrArg (· - x.val) he)⟩

theorem fixing (p : ℕ) [Fact p.Prime] :
    (maximalUnramified p).fixingSubgroup = Inertial.subgroup p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_,closed p⟩

theorem inertia_iff (s : G p) :
    Inertia s ↔ ∀ z : maximalUnramified p, s z.val = z.val := by
  change s ∈ Inertial.subgroup p ↔ _
  rw [← fixing,IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h z ↦ h _ z.property, fun h z hz ↦ h ⟨z,hz⟩⟩

abbrev Layer (p : ℕ) [Fact p.Prime] := IntermediateField (maximalUnramified p) (A p)

theorem finiteLift (L : IntermediateField ℚ_[p] (A p)) [FiniteDimensional ℚ_[p] L] :
    ∃ M : Layer p, FiniteDimensional (maximalUnramified p) M ∧
      L ≤ M.restrictScalars ℚ_[p] := by
  let b := Module.finBasis ℚ_[p] L
  let S := Set.range fun i ↦ L.val (b i)
  letI := Algebra.IsAlgebraic.tower_top (A:=A p) (K:=ℚ_[p]) (maximalUnramified p)
  refine ⟨IntermediateField.adjoin (maximalUnramified p) S,
    finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x),?_⟩
  let D := (IntermediateField.adjoin (maximalUnramified p) S).restrictScalars ℚ_[p]
  intro a ha
  let z : L := ⟨a,ha⟩
  change L.val z ∈ D
  rw [← b.sum_repr z,map_sum]
  apply D.sum_mem
  intro i _
  rw [Algebra.smul_def,map_mul,L.val.commutes]
  exact D.mul_mem (D.algebraMap_mem _) (IntermediateField.subset_adjoin (maximalUnramified p) S ⟨i,rfl⟩)
end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.FiniteOrderInTheResidueFieldOfTheLocalClosure
section



/-! # Residues of integral elements have prime-to-p multiplicative order -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

abbrev residueClosure (p : ℕ) [Fact p.Prime] := ResidueField (Inertial.O p)

theorem finiteField_exponent {k : Type u} [Field k] [Finite k] {L : Type v} [Field L]
    [Algebra k L] {a : L} (ha : a ≠ 0) (hi : IsIntegral k a) :
    ∃ n : ℕ, 0 < n ∧ (n : L) ≠ 0 ∧ a^n = 1 := by
  let E := IntermediateField.adjoin k {a}
  letI : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional hi
  letI : Finite E := Module.finite_of_finite k
  letI : Fintype E := Fintype.ofFinite E
  let x : E := ⟨a,IntermediateField.mem_adjoin_simple_self k a⟩
  have hx : x ≠ 0 := fun h ↦ ha (congrArg E.val h)
  have h1 : 1 < Fintype.card E := Fintype.one_lt_card
  have hn : ((Fintype.card E - 1 : ℕ) : E) ≠ 0 := by
    rw [Nat.cast_sub h1.le,FiniteField.cast_card_eq_zero,Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  refine ⟨Fintype.card E - 1,by omega,?_,?_⟩
  · simpa only [map_natCast] using (map_ne_zero_of_mem_nonZeroDivisors E.val E.val.injective
      (mem_nonZeroDivisors_of_ne_zero hn))
  · exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one x hx)

theorem residue_exponent {a : residueClosure p} (ha : a ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (n : residueClosure p) ≠ 0 ∧ a^n = 1 := by
  let R := Inertial.O p
  let φ := algebraMap ℤ_[p] R
  have hf : φ.IsIntegral := fun x ↦ Algebra.IsIntegral.isIntegral x
  letI := FiniteDVR.is_local hf
  letI : Finite (ResidueField ℤ_[p]) :=
    Finite.of_injective (PadicInt.residueField (p:=p)) PadicInt.residueField.injective
  letI := (ResidueField.map φ).toAlgebra
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective (R := R) a
  apply finiteField_exponent (k:=ResidueField ℤ_[p]) ha
  exact IsIntegral.map_of_comp_eq (residue ℤ_[p]) (residue R)
    (ResidueField.map_comp_residue φ) (Algebra.IsIntegral.isIntegral x)
end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end
