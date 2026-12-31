import CoreBatch10385
import CoreBatch10395
import CoreBatch10303
import CoreBatch10362
import CoreBatch10394
import CoreBatch10382
import CoreBatch00202
import CoreBatch10348
import CoreBatch00198
import CoreBatch10389
import CoreBatch10383
import CoreBatch10399
import CoreBatch10293
import CoreBatch10326
import Mathlib.RingTheory.WittVector.Complete


-- Positive.GlobalAlgebraicHeckeAvatar
section




/-! # Descent of the corrected finite character by global reciprocity -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}

variable (B : LocalEmbeddings L P) (j : ℂ ≃+* C)
    (b : (L →ₐ[ℚ] ℂ) → ℤ) (χ : Ideles L →* ℂˣ)

def relation (X : GlobalSymbol L (GK L)) : Reciprocity L (GK L) where
  art t g := X.ρ t = NormSymbol.projection _ g
  onto _ := X.surj _
  mul _ _ _ _ h k := by rw [map_mul,map_mul,h,k]
  kernel t u _ h k := (X.kernel _).mp (by rw [map_div]; exact div_eq_one.mpr (h.trans k.symm))
  opened U h := by
    have hc : Continuous (NormSymbol.projection (GK L)) := QuotientGroup.continuous_mk
    exact (IdeleOrder.opened X _ h).preimage hc

variable [TopologicalSpace C] [IsTopologicalRing C] [IsAlgClosed C]
    [Algebra.IsAlgebraic ℤ_[p] C] (A : AdicField (algebraMap ℤ_[p] C))
    (hA : RayAvatar.SmallBalls A) (hB : Chosen P B)

include A hA hB in
theorem continuous_adjusted (hc : IsLocallyConstant χ) :
    Continuous (adjusted B j b χ) := by
  haveI := top_units C
  have hx : Continuous (cast j χ) := (hc.comp (Units.map j.toRingHom.toMonoidHom)).continuous
  have hy : Continuous (powers B j b) :=
    continuous_finset_prod _ fun τ _ ↦ (eval_continuous A hA hB (transfer j τ)).zpow (b τ)
  exact hx.div' hy

include A hA hB in
theorem descend [T2Space C] (X : GlobalSymbol L (GK L)) (hc : IsLocallyConstant χ)
    (h : ∀ x, χ (diagonal L x) = monomial b x) :
    ∃ ψ : GK L →* Cˣ, Continuous ψ ∧ ∀ t g,
      X.ρ t = NormSymbol.projection _ g → ψ g = adjusted B j b χ t :=
  (relation X).descend _ (continuous_adjusted B j b χ A hA hB hc)
    (trivial_on_principal B j b χ h)

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.HeckeAwayFromCoefficient
section


/-! # The algebraic correction vanishes off the coefficient places -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}

variable (B : LocalEmbeddings L P) (j : ℂ ≃+* C)
    (b : (L →ₐ[ℚ] ℂ) → ℤ) (χ : Ideles L →* ℂˣ)

theorem away (t : Ideles L)
    (ht : ∀ y : Place L, Primes.below y = p → t.val (spectrum y) = 1) :
    adjusted B j b χ t = Units.map j.toRingHom.toMonoidHom (χ t) := by
  have he : powers B j b t = 1 := by
    apply Finset.prod_eq_one
    intro τ _
    rw [B.supported (transfer j τ) t (ht _ (P.over_l _)),one_zpow]
  rw [adjusted,MonoidHom.div_apply,he,div_one]
  rfl

theorem unit_away (v : Place L) (hv : Primes.below v ≠ p)
    (a : (integers v)ˣ) (h : χ (single v a) = 1) :
    adjusted B j b χ (single v a) = 1 := by
  rw [away,h,map_one]
  intro w hw
  have ht : w ≠ v := by rintro rfl; exact hv hw
  exact congrArg Units.val (component_off ht a)

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.LocalizeHeckePowers
section


/-! # Localizing the product of algebraic powers at a single place -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}

variable (B : LocalEmbeddings L P) (j : ℂ ≃+* C)
    (b : (L →ₐ[ℚ] ℂ) → ℤ) (χ : Ideles L →* ℂˣ)

theorem loc_prod {M I Λ : Type u} [CommMonoid M] [Fintype I] [Fintype Λ]
    (φ : I → Prop) (e : Λ ≃ Subtype φ) (f : I → M) (hf : ∀ i, ¬ φ i → f i = 1) :
    ∏ i, f i = ∏ k, f (e k).val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype φ f,Equiv.prod_comp e (fun i ↦ f i.val)]
  rw [Finset.prod_eq_one (f:=fun i : {a // ¬ φ a} ↦ f i.val)
    (fun i _ ↦ hf _ i.prop),mul_one]

def at_place (P : AdicPlace p C) (j : ℂ ≃+* C) (v : Place L) (τ : L →ₐ[ℚ] ℂ) :=
  P.atField (transfer j τ).toRingHom = v

theorem localized {Λ : Type u} [Fintype Λ] (v : Place L) (t : Ideles L)
    (ht : ∀ y, y ≠ v → t.val (spectrum y) = 1)
    (e : Λ ≃ Subtype (at_place P j v))
    (a : Λ → (L →ₐ[ℚ] ℂ)) (ha : ∀ i, (e i).val = a i) :
    powers B j b t = ∏ i, B.eval (transfer j (a i)) t ^ b (a i) := by
  let f := fun τ ↦ (B.eval (transfer j τ) t) ^ b τ
  change ∏ τ, f τ = _
  have h (τ) (he : ¬ at_place P j v τ) : f τ = 1 := by
    unfold f
    rw [B.supported _ _ (ht _ he),one_zpow]
  rw [loc_prod _ e f h]
  apply Finset.prod_congr rfl
  intro i _
  rw [ha]

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.LocalLabelsFromEmbeddings
section



/-! # Identifying all the labels inducing a fixed local field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}


open ArtinCoordinates
variable {y : ↥(aboveEll L p)} {Λ : Type u} {j : ℂ ≃+* C} {σ : Λ → (L →ₐ[ℚ] ℂ)}

theorem transfer_injective (j : ℂ ≃+* C) :
    Function.Injective (transfer (L:=L) j) := by
  intro u v he
  exact AlgHom.ext fun x ↦ j.injective (DFunLike.congr_fun he x)

variable [IsAlgClosed C] [Algebra.IsAlgebraic ℤ_[p] C]

theorem all_labels (P : AdicPlace p C) (d : Λ ≃ LocalEmb (atPlace y) C)
    (h : ∀ i, transfer j (σ i) = restrictAll ⟨y,d i⟩) :
    ∃ e : Λ ≃ Subtype (at_place P j y.val), ∀ i, (e i).val = σ i := by
  have hp (i : Λ) : at_place P j y.val (σ i) := by
    rw [at_place,h]
    exact prime_restrict (atPlace y) P (d i)
  let f : Λ → Subtype (at_place P j y.val) := fun i ↦ ⟨_,hp i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i k hik
      have he : σ i = σ k := congrArg Subtype.val hik
      have ht : d i = d k := restrict_injective (atPlace y) P
        ((h i).symm.trans ((congrArg _ he).trans (h k)))
      exact d.injective ht
    rintro ⟨τ,hτ⟩
    obtain ⟨⟨u,s⟩,hu⟩ := (bijective_restriction (K:=L) P).surjective (transfer j τ)
    have he : u = y := by
      apply Subtype.ext
      refine (prime_restrict (atPlace u) P s).symm.trans ?_
      change P.atField (restrictAll (K:=L) (C:=C) (p:=p) ⟨u,s⟩).toRingHom = y.val
      rw [hu]
      exact hτ
    subst u
    obtain ⟨i,rfl⟩ := d.surjective s
    exact ⟨i,Subtype.ext ((transfer_injective j) ((h i).trans hu))⟩
  exact ⟨Equiv.ofBijective f hf,fun _ ↦ rfl⟩

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMIntegralRatio
section






/-! # CM conjugation on the closure of the principal finite ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


theorem integral_ratio (h : ActsAsConjugation J) {t : Ideles L}
    (hi : t ∈ (integralUnits L).range) (ht : t ∈ closure (Set.range (diagonal L))) :
    ∃ c : Lˣ, t / move J t = diagonal L c := by
  haveI := top_ideles L
  let f := fun a : ↥(NumberField.Units.torsion L) ↦ diagonal L (Dwork.Hecke.asUnit L a.val)
  have hc : IsClosed {s : Ideles L | s / move J s ∈ Set.range f} :=
    (Set.finite_range f).isClosed.preimage (continuous_id.div' (move_continuous J))
  have hs : Set.range (integralUnits L) ∩ Set.range (diagonal L) ⊆
      {s : Ideles L | s / move J s ∈ Set.range f} := by
    rintro _ ⟨hx,x,rfl⟩
    obtain ⟨a,rfl⟩ := integral_unit hx
    refine ⟨⟨_,fixed_torsion J h a⟩,?_⟩
    change diagonal L (Dwork.Hecke.asUnit L (a / conjUnit J a)) = _
    rw [map_div,map_div,ConjugateArtin.on_diagonal]
    rfl
  obtain ⟨u,hu⟩ := closure_minimal hs hc ((integralUnits_open L).isOpen_range.inter_closure
    (show t ∈ _ ∩ _ from ⟨hi,ht⟩))
  exact ⟨Dwork.Hecke.asUnit L u.val,hu.symm⟩

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMArtinKernel
section


/-! # The conjugation quotient on the kernel of the global Artin symbol -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


theorem principal_ratio (h : ActsAsConjugation J) (B : GlobalSymbol L (GK L))
    {t : Ideles L} (ht : B.ρ t = 1) : ∃ c, t / move J t = diagonal L c := by
  haveI := top_ideles L
  obtain ⟨_,hi,x,rfl⟩ := (mem_closure_iff.mp ((B.kernel t).mp ht)) _
    ((integralUnits_open L).isOpen_range.preimage (continuous_inv.mul (continuous_const (y:=t))))
    (show t⁻¹ * t ∈ Set.range (integralUnits L) by rw [inv_mul_cancel]; exact ⟨1,map_one _⟩)
  let y := (diagonal L x)⁻¹ * t
  have hy : B.ρ y = 1 := by
    have hp : B.ρ (diagonal L x) = 1 := (B.kernel _).mpr (subset_closure ⟨x,rfl⟩)
    unfold y
    rw [map_mul,map_inv,hp,ht,inv_one,one_mul]
  obtain ⟨a,ha⟩ := integral_ratio h hi ((B.kernel y).mp hy)
  have he : t = diagonal L x * y := (mul_inv_cancel_left _ _).symm
  refine ⟨x*a / Dwork.Hecke.conjugate J x,?_⟩
  rw [he,div_eq_iff_eq_mul,map_div,map_mul,map_mul,ConjugateArtin.on_diagonal,
    ← mul_assoc _ (diagonal L (Dwork.Hecke.conjugate J x)) (move J y),div_mul_cancel,
    mul_assoc (diagonal L x) (diagonal L a)]
  exact congrArg _ (div_eq_iff_eq_mul.mp ha)

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ArtinAtOneSplitPrime
section





/-! # A CM idele supported at one split prime is detected by global reciprocity -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


theorem ratio_one (h : RealPart F J) {t : Ideles L} (w : Place L)
    (ht : ∀ a, a ≠ w → (component a t).val = 1)
    {c : Lˣ} (he : t / move J t = diagonal L c) : c = 1 := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (Primes.below w + 1)
  haveI : Fact q.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := RationalSet.exists_place L q
  have hn : Primes.below a ≠ Primes.below w := ha.trans_ne (Ne.symm (Nat.ne_of_lt hq))
  have hs : source J a ≠ w := by
    intro e
    apply hn
    rw [← e,← RationalSet.same F a,← RationalSet.same F (source J a),
      same_place h (source_over J a)]
  have hm : (component a (move J t)).val = 1 := by
    rw [move_on_components (source_over J a),ht _ hs,map_one]
  apply Units.ext
  apply (intoField a).injective
  rw [← component_diagonal,← he,map_div,Units.val_div_eq_div_val,
    ht _ (fun e ↦ hn (congrArg Primes.below e)),hm,div_one,Units.val_one,map_one]

theorem split_kernel (E : Arithmetic.{u}) (h : RealPart F J) (B : GlobalSymbol L (GK L))
    {P : FieldView F L} (hs : SplitAt P (Reduction.below F w))
    {t : Ideles L} (ht : ∀ a, a ≠ w → (component a t).val = 1) (hk : B.ρ t = 1) :
    t = 1 := by
  obtain ⟨c,hc⟩ := principal_ratio h.conjugate B hk
  rw [ratio_one h w ht hc,map_one,div_eq_one] at hc
  have hn : source J w ≠ w := by
    intro e
    have hu := source_over J w
    rw [e] at hu
    exact nonsplit_at_fixed E h hu hs
  apply components
  intro a
  rw [map_one,Units.val_one]
  by_cases e : a = w
  · rw [e,hc,move_on_components (source_over J w),ht _ hn,map_one]
  exact ht a e

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.DescentForNarrowArtin
section


/-! # Descending a continuous finite idele character in the presence of real places -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

universe b
theorem Symbol.pull (A : Symbol W L) {T : Type b} [Group T] [TopologicalSpace T] [T2Space T]
    (f : Ideles L →* T) (hf : Continuous f) (h : ∀ t ∈ narrow L, f t = 1) :
    ∃ φ : GK L →* T, Continuous φ ∧ ∀ t g, A.ρ t = NormSymbol.projection _ g → φ g = f t := by
  have he : closure (narrow L) ⊆ {t | f t = 1} := closure_minimal
    (fun t ht ↦ h t ht) (isClosed_eq hf continuous_const)
  have hk : A.ρ.ker ≤ f.ker := fun t ht ↦ he ((A.kernel t).mp ht)
  let e := MonoidHom.liftOfSurjective (G₃:=T) A.ρ A.surj
  let F := e ⟨f,hk⟩
  have hF (t) : F (A.ρ t) = f t :=
    DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply ⟨f,hk⟩)) t
  have hc : Continuous F := by
    apply (A.opened.isQuotientMap A.continuous A.surj).continuous_iff.mpr
    rw [show F ∘ A.ρ = f from funext hF]
    exact hf
  refine ⟨F.comp (NormSymbol.projection _),hc.comp QuotientGroup.continuous_mk,?_⟩
  intro t g hg
  rw [MonoidHom.comp_apply,← hg,hF]
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.TheActualComparisonIsomorphismOnMatchedSubspaces
section



/-! # Restriction of the given period isomorphism to the two matched subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000

variable {k : Type v} {K R V W G : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    {C : Submodule K V} {U : Submodule k W}

open ComparisonMaps
variable (h : Matched e C U)

def restriction : (R ⊗[K] C) ≃ₗ[R] (R ⊗[k] U) :=
  (inclusionIso R C).trans ((e.ofSubmodules _ _ h).trans (inclusionIso R U).symm)

theorem square : natural e (restriction e h) C.subtype U.subtype := by
  intro x
  unfold value restriction
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,inclusionIso_back,
    LinearEquiv.ofSubmodules_apply,inclusionIso_value,LinearMap.baseChange_tmul]

include h in
theorem forward : realized e C :=
  ⟨U,inferInstance,inferInstance,restriction e h,U.subtype,square e h⟩

theorem backward {weak : Submodule K V → Prop} (hw : weak C) (h : Matched e C U) :
    strictImage e weak U :=
  ⟨C,inferInstance,inferInstance,restriction e h,C.subtype,by rwa [Submodule.range_subtype],square e h⟩

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.BothRationalInclusionsFromTheSubobjectCriterion
section



/-! # The two inclusions from the subobject criterion and integral descent -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Integral
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000


open BUFM.PositiveBG.Crystalline
variable {k : Type v} {K L G : Type u} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Group G]
    (Z : RationalPeriods k G) (ι₀ : K ≃ₐ[k] Z.F)

variable {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module k W]
    (B : embedding Z ι₀ L) (a : G → W →ₗ[k] W)

include B in
theorem lift_subspace (U : Submodule k W) (hU : ∀ g, ∀ x ∈ U, a g x ∈ U) :
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    ∀ e : (Z.R ⊗[K] V) ≃ₗ[Z.R] (Z.R ⊗[k] W),
      (∀ g x, operate (Z.σ g).toAlgHom (a g) (value e x) = value e x) →
      ∃ C : Submodule K V, Matched e C U := by
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  letI := domain Z ι₀ B
  intro e h
  change Envelope K L Z.R (overFixed Z ι₀) at B
  exact descend e (overFixed Z ι₀) (fun g ↦ (Z.σ g).toAlgHom) (fun _ _ ↦ rfl)
    B.quotients a h hU

include B in
theorem inclusions (weak : Submodule K V → Prop) :
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    ∀ e : (Z.R ⊗[K] V) ≃ₗ[Z.R] (Z.R ⊗[k] W),
      (∀ g x, operate (Z.σ g).toAlgHom (a g) (value e x) = value e x) →
      (∀ C, weak C ↔ ∃ U, Matched e C U) →
      (∀ C, weak C → ComparisonMaps.realized e C) ∧
      ∀ U : Submodule k W, (∀ g, ∀ x ∈ U, a g x ∈ U) → ComparisonMaps.strictImage e weak U := by
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  intro e h hw
  constructor
  · intro C hc
    obtain ⟨U,hu⟩ := (hw C).mp hc
    exact forward e hu
  · intro U hu
    obtain ⟨C,hc⟩ := lift_subspace Z ι₀ B a U hu e h
    exact backward e ((hw C).mpr ⟨U,hc⟩) hc

end BUFM.Periods.Weil.RationalDescent.Integral

end
end


-- Positive.TheFullSemistableComparisonBeforeAnyRationalSubobjects
section



/-! # The comparison with coefficient action and descent before any subspace test -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]

open ComparisonMaps


open Integral
structure Initial (k : Type v) [Field k] [Algebra k E]
    (R : Type u) [CommRing R] [Algebra K R] [Algebra k R]
    (f : E → V → V) (d : H → V → V)
    (r : G →* Matrix ι ι E) where
  π : G →* H
  onto : Function.Surjective π
  σ : G → R →ₐ[k] R
  e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))
  coefficients : ∀ a x, operate (AlgHom.id k R) (scalarOp k ι a) (value e x) = value e (f a x)
  descent : ∀ g x, operate (σ g) (matrixOp k r g) (value e x) = value e (d (π g) x)
  localAction : ↥π.ker → R ≃ₐ[K] R
  onKernel : ∀ g a, localAction g a = σ g.val a

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.DescentOverTheKernelOfTheSemistableDescentGroup
section


/-! # The rational inclusions by descent over the kernel of the finite quotient -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]

open ComparisonMaps


open Integral

namespace Initial
variable {f : E → V → V} {d : H → V → V} {r : G →* Matrix ι ι E}
    {L : Type u} [Field L] [Algebra K L]
    (A : Initial (K:=K) k R f d r) (P : Envelope K L R A.localAction)
    (hi : ∀ x, d 1 x = x) [FiniteDimensional K V]
    {weak : Submodule K V → Prop}
    (hw : ∀ C, weak C ↔ ∃ U, Matched A.e C U)
include P hi in
theorem descent_subspace (U : Submodule k (ι → E)) (h : overKernel A.π r U) :
    ∃ C, Matched A.e C U := by
  letI := P.inclusion.isDomain P.j.toRingHom
  refine descend A.e A.localAction (fun g ↦ A.σ g.val) A.onKernel P.quotients
    (fun g ↦ matrixOp k r g.val) ?_ (fun g ↦ h g.val g.property)
  intro g x
  rw [A.descent,show A.π g.val = 1 from g.property,hi]

def morphisms : Morphisms (K:=K) k R f d r weak where
  π := A.π
  onto := A.onto
  σ := A.σ
  e := A.e
  coefficients := A.coefficients
  descent := A.descent
  admissible C h := by
    obtain ⟨U,hU⟩ := (hw C).mp h
    exact forward A.e hU
  subrepresentation U h := by
    obtain ⟨C,hC⟩ := A.descent_subspace P hi U h
    exact backward A.e ((hw C).mpr ⟨U,hC⟩) hC

end Initial

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.MaximalIdealsUnderLocalExtensions
section


/-! # The prime of an integral local extension under change of discrete valuation field -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.Tower
open IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 980000

theorem contraction {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing A] [IsLocalRing B] [Algebra R A] [Algebra S B]
    [Algebra.IsIntegral R A] [Algebra.IsIntegral S B]
    (j : R →+* S) [IsLocalHom j] (f : A →+* B)
    (h : ∀ x, f (algebraMap R A x) = algebraMap S B (j x)) :
    (maximalIdeal B).comap f = maximalIdeal A := by
  apply eq_maximalIdeal
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R)
  have he : f.comp (algebraMap R A) = (algebraMap S B).comp j := RingHom.ext h
  have hu : (maximalIdeal B).comap (algebraMap S B) = maximalIdeal S :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  have hj : (maximalIdeal S).comap j = maximalIdeal R :=
    ((local_hom_TFAE j).out 0 4).mp (show IsLocalHom j from inferInstance)
  rw [Ideal.comap_comap,he,← Ideal.comap_comap,hu,hj]
  exact maximalIdeal.isMaximal R

theorem in_prime_iff {R S X Y : Type u} [CommRing R] [CommRing S] [Field X] [Field Y]
    [IsLocalRing R] [IsLocalRing S] [Algebra R X] [Algebra S Y]
    [IsLocalRing (integralClosure R X)] [IsLocalRing (integralClosure S Y)]
    (j : R →+* S) [IsLocalHom j] (a : X →+* Y)
    (h : (algebraMap S Y).comp j = a.comp (algebraMap R X))
    (x : integralClosure R X) (y : integralClosure S Y) (e : a x.val = y.val) :
    y ∈ maximalIdeal (integralClosure S Y) ↔ x ∈ maximalIdeal (integralClosure R X) := by
  let f := (a.comp (integralClosure R X).val.toRingHom).codRestrict (integralClosure S Y)
    (fun z ↦ IsIntegral.map_of_comp_eq j a h z.property)
  have hf : ∀ r, f (algebraMap R (integralClosure R X) r) =
      algebraMap S (integralClosure S Y) (j r) :=
    fun r ↦ Subtype.ext (DFunLike.congr_fun h.symm r)
  have he : f x = y := Subtype.ext e
  rw [← he,← contraction j f hf]
  rfl
end BUFM.PositiveBG.PlaceRing.DirectArtin.Tower

end
end


-- Positive.PrimeToPUnityRootsLiftAllNonzeroResidues
section


/-! # Prime-to-p roots of unity lift every nonzero residue -/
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

open Polynomial

theorem rootsInTheIntegers (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    ∃ z : Inertial.O p, IsPrimitiveRoot z n := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a,ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (A p) n
  let z : Inertial.O p := ⟨a,(ha.isIntegral hn).tower_top⟩
  exact ⟨z,IsPrimitiveRoot.of_map_of_injective (f:=(Inertial.O p).val)
    (ζ:=z) ha Subtype.val_injective⟩

theorem primitiveReduction {z : Inertial.O p} {n : ℕ} (hn : 0 < n)
    (hc : (n : residueClosure p) ≠ 0) (hz : IsPrimitiveRoot z n) :
    IsPrimitiveRoot (residue (Inertial.O p) z) n := by
  letI : NeZero (n : residueClosure p) := ⟨hc⟩
  have h := Polynomial.IsRoot.map (f:=residue (Inertial.O p)) (hz.isRoot_cyclotomic hn)
  rw [map_cyclotomic] at h
  exact isRoot_cyclotomic_iff.mp h

theorem uniqueRoot {a b : Inertial.O p} {n : ℕ} (hn : 0 < n)
    (hc : (n : residueClosure p) ≠ 0) (ha : a^n = 1) (hb : b^n = 1)
    (he : residue _ a = residue _ b) : a = b := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := rootsInTheIntegers p n hn
  obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one ha
  obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one hb
  rw [map_pow,map_pow] at he
  rw [(primitiveReduction hn hc hz).pow_inj hi hj he]

theorem fixesRoot {a : Inertial.O p} {n : ℕ} (hn : 0 < n)
    (hc : (n : residueClosure p) ≠ 0) (ha : a^n = 1) :
    a.val ∈ maximalUnramified p := by
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  obtain ⟨x,hx,e⟩ := hg a
  have hs : integralMap g a - a = x := Subtype.ext e.symm
  have he : residue _ (integralMap g a) = residue _ a := by
    rw [← sub_eq_zero,← map_sub,hs]
    exact (residue_eq_zero_iff x).mpr hx
  have hp : (integralMap g a)^n = 1 := by
    apply Subtype.ext
    change (g a.val)^n = 1
    rw [← map_pow,show a.val^n = 1 from congrArg Subtype.val ha,map_one]
  exact congrArg Subtype.val (uniqueRoot hn hc hp ha he)

theorem residue_lift (a : residueClosure p) :
    ∃ b : Inertial.O p, b.val ∈ maximalUnramified p ∧ residue _ b = a := by
  by_cases h : a = 0
  · exact ⟨0,(maximalUnramified p).zero_mem,(map_zero _).trans h.symm⟩
  obtain ⟨n,hn,hc,he⟩ := residue_exponent h
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := rootsInTheIntegers p n hn
  obtain ⟨i,_,hi⟩ := (primitiveReduction hn hc hz).eq_pow_of_pow_eq_one he
  exact ⟨z^i, (maximalUnramified p).toSubfield.pow_mem (fixesRoot hn hc hz.pow_eq_one) i,
    (map_pow _ _ _).trans hi⟩
end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.TheSameResidueFieldAndWittRingAtEveryInertialLayer
section



/-! # Unchanged residue fields and Witt vectors above rational inertia -/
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

variable (M : Layer p)

abbrev orders (M : Layer p) := integralClosure ℤ_[p] (M.restrictScalars ℚ_[p])

scoped instance localOrders (M : Layer p) : IsLocalRing (orders M) :=
  AlgebraicUnits.integral_local ℤ_[p] _

def inc : orders M →ₐ[ℤ_[p]] Inertial.O p :=
  ((M.restrictScalars ℚ_[p]).val.restrictScalars ℤ_[p]).mapIntegralClosure

scoped instance localInc (M : Layer p) : IsLocalHom (inc M).toRingHom := by
  apply FiniteDVR.is_local
  apply RingHom.IsIntegral.tower_top (algebraMap ℤ_[p] (orders M))
  have h : (inc M).toRingHom.comp (algebraMap ℤ_[p] (orders M)) =
      algebraMap ℤ_[p] (Inertial.O p) := RingHom.ext (inc M).commutes
  rw [h]
  exact fun x ↦ Algebra.IsIntegral.isIntegral x

def reduction : ResidueField (orders M) →+* residueClosure p :=
  ResidueField.map (inc M).toRingHom

theorem fullResidue : Function.Surjective (reduction M) := by
  intro a
  obtain ⟨x,hx,h⟩ := residue_lift a
  have hx' : x.val ∈ M.restrictScalars ℚ_[p] := M.algebraMap_mem (⟨x.val,hx⟩ : maximalUnramified p)
  let y : M.restrictScalars ℚ_[p] := ⟨x.val,hx'⟩
  let e := (M.restrictScalars ℚ_[p]).val.restrictScalars ℤ_[p]
  have hi : IsIntegral ℤ_[p] y := (isIntegral_algHom_iff e e.injective).mp x.property
  let z : orders M := ⟨y,hi⟩
  refine ⟨residue _ z,?_⟩
  exact (ResidueField.map_residue (inc M).toRingHom z).trans h

def residueEquiv : ResidueField (orders M) ≃+* residueClosure p :=
  RingEquiv.ofBijective (reduction M) ⟨(reduction M).injective,fullResidue M⟩

def wittEquiv : WittVector p (ResidueField (orders M)) ≃+* WittVector p (residueClosure p) :=
  RingEquiv.ofBijective (WittVector.map (reduction M))
    ⟨WittVector.map_injective _ (reduction M).injective,
      WittVector.map_surjective _ (fullResidue M)⟩
end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.FixedFieldsInTheRationalCrystallinePeriodRing
section


/-! # The fixed field formula over unramified constants -/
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

variable {B : Model p}

def invariant (B : Model p) (M : Layer p) (x : B.R) :=
  ∀ s : G p, s ∈ (M.restrictScalars ℚ_[p]).fixingSubgroup → B.σ s x = x

/-- The Witt coordinates of the fixed field, with denominators cleared.
The formula uses the natural reduction map, before identifying the residue fields. -/
def wittFormula (B : Model p) : Prop :=
  ∃ j : WittVector p (residueClosure p) →+* B.R, ∀ (M : Layer p),
    FiniteDimensional (maximalUnramified p) M → ∀ x : B.R, invariant B M x ↔
      ∃ (n : ℕ) (b : WittVector p (ResidueField (orders M))),
        (p : B.R)^n * x = j (WittVector.map (reduction M) b)

theorem fixed_iff (H : wittFormula B) (M N : Layer p)
    (hm : FiniteDimensional (maximalUnramified p) M)
    (hn : FiniteDimensional (maximalUnramified p) N) (x : B.R) :
    invariant B M x ↔ invariant B N x := by
  obtain ⟨j,h⟩ := H
  rw [h M hm,h N hn]
  constructor
  · rintro ⟨n,b,hb⟩
    obtain ⟨a,ha⟩ := (wittEquiv N).surjective (wittEquiv M b)
    exact ⟨n,a,hb.trans (congrArg j ha.symm)⟩
  · rintro ⟨n,b,hb⟩
    obtain ⟨a,ha⟩ := (wittEquiv M).surjective (wittEquiv N b)
    exact ⟨n,a,hb.trans (congrArg j ha.symm)⟩

theorem fixing_inertia (M : Layer p) {s : G p}
    (hs : s ∈ (M.restrictScalars ℚ_[p]).fixingSubgroup) : Inertia s := by
  apply (inertia_iff s).mpr
  intro z
  exact ((M.restrictScalars ℚ_[p]).mem_fixingSubgroup_iff s).mp hs z.val
    (M.algebraMap_mem z)

theorem inertia_fixing {s : G p} (hs : Inertia s) :
    s ∈ ((⊥ : Layer p).restrictScalars ℚ_[p]).fixingSubgroup := by
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro z hz
  obtain ⟨a,rfl⟩ := IntermediateField.mem_bot.mp
    ((IntermediateField.mem_restrictScalars ℚ_[p]).mp hz)
  exact (inertia_iff s).mp hs a

theorem descend (H : wittFormula B) (L : IntermediateField ℚ_[p] (A p))
    (hl : FiniteDimensional ℚ_[p] L) (x : B.R)
    (h : ∀ s : G p, (∀ a : L, s a.val = a.val) → Inertia s → B.σ s x = x) :
    ∀ s : G p, Inertia s → B.σ s x = x := by
  obtain ⟨M,hm,hle⟩ := finiteLift L
  have hx : invariant B M x := by
    intro s hs
    apply h s _ (fixing_inertia M hs)
    exact fun a ↦ (L.mem_fixingSubgroup_iff s).mp (fixingSubgroup_anti hle hs) a.val a.property
  have hb := (fixed_iff H M ⊥ hm inferInstance x).mp hx
  exact fun s hs ↦ hb s (inertia_fixing hs)
end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end
