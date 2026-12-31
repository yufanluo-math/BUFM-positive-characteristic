import BUFM.QuadraticTower
import BUFM.RealLift
import BUFM.RealOrigin
import BUFM.RealSubgroup
import BUFM.FinePoint
import BUFM.LocalPrimes
import CoreBatch00198
import CoreBatch00136
import BUFM.FiniteInertiaSupport
import BUFM.FiniteStabilizers
import BUFM.PrincipalDepth
import BUFM.ChosenView
import Mathlib.NumberTheory.NumberField.Units.Basic
import BUFM.RootsUnchanged


-- Positive.PlaceConjugation
section



/-! # Restriction of a chosen complex conjugation through a field view -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

omit [NumberField M] [NumberField N] in
theorem descends_real {g : GK N} {φ : N →+* ℂ} (h : RealLift φ g) :
    RealLift (φ.comp (algebraMap M N)) (Y.emb g) := by
  obtain ⟨ι,he,hg⟩ := h.lift
  refine ⟨ι.comp Y.e.toRingEquiv.toRingHom,?_,?_⟩
  · intro x
    change ι (Y.e (algebraMap M (AlgebraicClosure M) x)) = φ (algebraMap M N x)
    rw [AlgEquiv.commutes,IsScalarTower.algebraMap_apply M N (AlgebraicClosure N),he]
  intro x
  change ι (Y.e (actOn (Y.emb g) x)) = star (ι (Y.e x))
  rw [Y.compat]
  exact hg _

omit [NumberField M] [NumberField N] in
theorem arch_fixed {g : GK M} {φ : M →+* ℂ} (h : RealLift φ g)
    (ht : ∀ (ψ : N →+* ℂ) (x : N), star (ψ x) = ψ x) :
    ∃ x, Y.emb x = g := by
  obtain ⟨ι,_,hg⟩ := h.lift
  change g ∈ Y.emb.range
  rw [Y.mem_range]
  intro a
  apply ι.injective
  exact (hg _).trans (ht (ι.comp Y.subfield.toRingHom) a)

end BUFM.Reduction.FieldView

end
end


-- Positive.LiftedInfinity
section




/-! # Indexing all real places while respecting a given conjugation -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

omit [NumberField M] [NumberField N] in
theorem lifts_real {x : GK N} {φ : M →+* ℂ} (h : RealLift φ (Y.emb x)) :
    ∃ ψ : N →+* ℂ, RealLift ψ x := by
  obtain ⟨ι,_,hg⟩ := h.lift
  let a := ι.comp Y.e.symm.toRingEquiv.toRingHom
  refine ⟨a.comp (algebraMap N _),a,fun _ ↦ rfl,?_⟩
  intro v
  obtain ⟨y,rfl⟩ := Y.e.surjective v
  change ι (Y.e.symm (actOn x (Y.e y))) = star (ι (Y.e.symm (Y.e y)))
  rw [← Y.compat,Y.e.symm_apply_apply,Y.e.symm_apply_apply]
  exact hg _

omit [NumberField M] in
theorem arch_places {g : GK M} {φ : M →+* ℂ} (h : RealLift φ g)
    (ht : ∀ (ψ : N →+* ℂ) (x : N), star (ψ x) = ψ x) :
    ∃ w : Infinity N, Y.emb (w.c w.arch) = g := by
  classical
  obtain ⟨x,rfl⟩ := Y.arch_fixed h ht
  obtain ⟨ψ,hψ⟩ := Y.lifts_real h
  choose c hc using fun τ ↦ real_at (ht τ)
  let b := fun τ ↦ if τ = ψ then x else c τ
  have hb : ∀ τ, RealLift τ (b τ) := by
    intro τ
    dsimp [b]
    split
    · subst τ
      exact hψ
    exact hc _
  refine ⟨⟨N →+* ℂ,Equiv.refl _,b,hb,ψ⟩,?_⟩
  exact congrArg Y.emb (if_pos rfl)

end BUFM.Reduction.FieldView

end
end


-- Positive.PreferredPlaces
section




/-! # A catalogue with prescribed real conjugation -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

omit [NumberField M] in
theorem preferred {g : GK M} {φ : M →+* ℂ} (h : RealLift φ g)
    (ht : ∀ (ψ : N →+* ℂ) (x : N), star (ψ x) = ψ x)
    (S : Set (Place N)) : ∃ X : Catalogue S S, Y.emb (arch X) = g := by
  obtain ⟨w,hw⟩ := Y.arch_places h ht
  choose a ha using fun i : S ↦ prime_above i.val
  exact ⟨⟨Equiv.refl _,a,ha,w⟩,hw⟩

end BUFM.Reduction.FieldView

end
end


-- Positive.DecompositionSupport
section




/-! # Enlarging the support simultaneously over the three base fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace CutAt
variable {F L N A K : Type u} [Field F] [Field L] [Field N] [Field A] [Field K]
    [NumberField F] [NumberField L] [NumberField N] [NumberField A] [NumberField K]
    [Algebra F L] [Algebra L N] [Algebra L A] [Algebra A K] [Algebra N K]
    [Algebra F A] [IsScalarTower F L A]
    {O ι : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype ι] [LinearOrder ι]
    {Q : FieldView L N} {W₀ : FieldView F L} {R : FieldView L A}
    {V : FieldView A K} {Z : FieldView N K} {P : OpenNormalSubgroup (GK F)}
    {r : GK N →* GL ι O} {n : ℕ} {C : OpenNormalSubgroup (GK L)}

open RationalSet
variable {d : Set ℕ} {S : Set (Place F)}

structure Prepared (C : OpenNormalSubgroup (GK L)) (S : Set (Place F))
    (r : GK N →* GL ι O) (d : Set ℕ) : Prop where
  finite : d.Finite
  includes : S ⊆ atField F d
  clean : ∀ v ∉ atField L d, ∀ l, Above l v → ∀ g, InertiaAt l g → g ∈ C.toSubgroup
  good : ∀ v ∉ atField N d, Primes.Unramified r v

def FiniteRamification (r : GK N →* GL ι O) :=
  ∃ B : Set (Place N), B.Finite ∧ ∀ v ∉ B, Primes.Unramified r v

omit [IsDomain O] [IsDiscreteValuationRing O] [NumberField F] [NumberField N] [Algebra F L] [Algebra L N] in
theorem prepare (C : OpenNormalSubgroup (GK L)) (h : S.Finite) (a : FiniteRamification r) :
    ∃ d, Prepared C S r d := by
  obtain ⟨U,hu,ha⟩ := InertialSupport.support C
  obtain ⟨B,hB,hb⟩ := a
  refine ⟨Primes.below '' S ∪ Primes.below '' U ∪ Primes.below '' B,
    ((h.image _).union (hu.image _)).union (hB.image _),?_,?_,?_⟩
  · exact fun v hv ↦ Or.inl (Or.inl (Set.mem_image_of_mem _ hv))
  · exact fun v hv ↦ ha _ fun hx ↦ hv (Or.inl (Or.inr (Set.mem_image_of_mem _ hx)))
  exact fun v hv ↦ hb _ fun hx ↦ hv (Or.inr (Set.mem_image_of_mem _ hx))

def LocallySplit (R : FieldView L A) (C : OpenNormalSubgroup (GK L)) (d : Set ℕ) : Prop :=
  ∀ v ∈ atField A d, ∀ l, Above l v → ∀ g ∈ decomp l, R.emb g ∈ C.toSubgroup

end CutAt

end BUFM.PositiveBG

end
end


-- Positive.CongruenceSquare
section


/-! # Restriction of the auxiliary lattice to a split decomposition group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace CutAt
variable {F L N A K : Type u} [Field F] [Field L] [Field N] [Field A] [Field K]
    [NumberField F] [NumberField L] [NumberField N] [NumberField A] [NumberField K]
    [Algebra F L] [Algebra L N] [Algebra L A] [Algebra A K] [Algebra N K]
    [Algebra F A] [IsScalarTower F L A]
    {O ι : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype ι] [LinearOrder ι]
    {Q : FieldView L N} {W₀ : FieldView F L} {R : FieldView L A}
    {V : FieldView A K} {Z : FieldView N K} {P : OpenNormalSubgroup (GK F)}
    {r : GK N →* GL ι O} {n : ℕ} {C : OpenNormalSubgroup (GK L)}

open RationalSet
variable {d : Set ℕ} {S : Set (Place F)}

omit [NumberField F] [NumberField A] [NumberField L] [NumberField K] [NumberField N]
    [Algebra F A] [IsScalarTower F L A] in
theorem close (u : Controls W₀ Q P r n C)
    (t : ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g)) (g : GK K)
    (h : R.emb (V.emb g) ∈ C.toSubgroup) (j k : ι) :
    ((r (Z.emb g)).val - 1) j k ∈ maximalIdeal O ^ n := by
  obtain ⟨y,hy,he⟩ := (u _ h).2
  have hh := Q.injective (he.trans (t _).symm)
  subst y
  have eq : (Avoidance.truncate O n).mapMatrix (r (Z.emb g)).val =
      (Avoidance.truncate O n).mapMatrix (1 : Matrix ι ι O) := hy.trans (map_one _).symm
  rw [Matrix.sub_apply,← Ideal.Quotient.eq]
  exact congrArg (fun a ↦ a j k) eq

end CutAt

end BUFM.PositiveBG

end
end


-- Positive.GoodSquare
section


/-! # Unramifiedness outside the enlarged support after both restrictions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace CutAt
variable {F L N A K : Type u} [Field F] [Field L] [Field N] [Field A] [Field K]
    [NumberField F] [NumberField L] [NumberField N] [NumberField A] [NumberField K]
    [Algebra F L] [Algebra L N] [Algebra L A] [Algebra A K] [Algebra N K]
    [Algebra F A] [IsScalarTower F L A]
    {O ι : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype ι] [LinearOrder ι]
    {Q : FieldView L N} {W₀ : FieldView F L} {R : FieldView L A}
    {V : FieldView A K} {Z : FieldView N K} {P : OpenNormalSubgroup (GK F)}
    {r : GK N →* GL ι O} {n : ℕ} {C : OpenNormalSubgroup (GK L)}

open RationalSet
variable {d : Set ℕ} {S : Set (Place F)}

omit [NumberField F] [NumberField L] [Algebra F L] [Algebra L A] [Algebra L N]
    [Algebra F A] [IsScalarTower F L A] [IsDomain O] [IsDiscreteValuationRing O] in
theorem good (h : Prepared C S r d) (V : FieldView A K) (Z : FieldView N K)
    (v : Place A) (hv : v ∉ atField A d) (l : RootIdeal A) (hl : Above l v)
    (g : GK K) (hg : InertiaAt l (V.emb g)) : r (Z.emb g) = 1 := by
  obtain ⟨y,hy⟩ := V.transfer_above hl
  have hn : Reduction.below N y ∉ atField N d := by
    intro h'
    apply hv
    rw [← V.below_eq hl hy]
    exact (down A y).mpr ((down N y).mp h')
  exact h.good _ hn _ (Z.above_below hy) _ (Z.inert_down (V.inert.mp hg))

end CutAt

end BUFM.PositiveBG

end
end


-- Positive.CardAtTwo
section



/-! # Size of the quotient modulo p squared from an integral basis -/
noncomputable section
namespace BUFM.Control
open Matrix Module IsLocalRing PadicInt
universe u v w
set_option maxHeartbeats 1200000

variable {p d D : ℕ} [Fact p.Prime] {O ι : Type u} [CommRing O] [Algebra ℤ_[p] O]
    (f : (Fin d → ℤ_[p]) ≃ₗ[ℤ_[p]] O)

def sizeBound (p d n : ℕ) := (((p^2)^d)^n)^n

include f in
theorem residue_size :
    Nat.card (O ⧸ modulus p O ^ 2) ≤ (p^2)^d := by
  let π := Ideal.Quotient.mk (modulus p O ^ 2)
  let a : (Fin d → ZMod (p^2)) → O ⧸ modulus p O ^ 2 :=
    fun x ↦ π (f (fun i ↦ ((x i).val : ℤ_[p])))
  have ha : Function.Surjective a := by
    intro z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x,rfl⟩ := f.surjective y
    let u := fun i ↦ toZModPow 2 (x i)
    let w := fun i ↦ ((u i).val : ℤ_[p])
    have h (i) : (p : ℤ_[p]) ^ 2 ∣ w i - x i := by
      rw [← Ideal.mem_span_singleton,← ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]
      exact (map_natCast _ _).trans (ZMod.natCast_zmod_val (u i))
    choose t ht using h
    have he : w - x = (p : ℤ_[p])^2 • t := funext ht
    refine ⟨u,Ideal.Quotient.eq.mpr ?_⟩
    change f w - f x ∈ modulus p O ^ 2
    rw [← map_sub,he,map_smul,Algebra.smul_def,map_pow,map_natCast,
      modulus,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  simpa only [Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card] using
    Nat.card_le_card_of_surjective a ha

include f in
theorem bound_basis (ι : Type u) [Fintype ι] (h : d ≤ D) :
    bound p O ι ≤ sizeBound p D (Fintype.card ι) := by
  rw [bound,Nat.card_congr Matrix.of.symm,Nat.card_fun,Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι)]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
    ((residue_size f).trans (Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos 2) h)) _) _

end BUFM.Control

end
end


-- Positive.EmbeddingComparison
section



/-! # Recovering a field embedding from inclusion of absolute Galois groups -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes InfiniteGalois
universe u v w
set_option maxHeartbeats 1200000

variable {L N K : Type u} [Field L] [Field N] [Field K]
    [NumberField L] [NumberField N] [NumberField K] [Algebra L N] [Algebra L K]
    (Q : FieldView L N) (W : FieldView L K)

omit [NumberField N] [NumberField K] in
theorem subfield_le (h : W.emb.range ≤ Q.emb.range) :
    Q.subfield.fieldRange ≤ W.subfield.fieldRange := by
  rw [← fixedField_fixingSubgroup W.subfield.fieldRange,← W.range_eq]
  rintro _ ⟨a,rfl⟩
  rw [mem_fixedField_iff]
  exact fun g hg ↦ (Q.mem_range _).mp (h hg) a

omit [NumberField N] [NumberField K] in
theorem compare (h : W.emb.range ≤ Q.emb.range) :
    ∃ f : N →ₐ[L] K, ∀ x, W.subfield (f x) = Q.subfield x := by
  let a : N ≃ₐ[L] Q.subfield.fieldRange := AlgEquiv.ofInjectiveField Q.subfield
  let b : K ≃ₐ[L] W.subfield.fieldRange := AlgEquiv.ofInjectiveField W.subfield
  let i := inclusion (Q.subfield_le W h)
  refine ⟨b.symm.toAlgHom.comp (i.comp a.toAlgHom),fun x ↦ ?_⟩
  exact congrArg (fun y : W.subfield.fieldRange ↦ y.val) (b.apply_symm_apply (i (a x)))

end BUFM.Reduction.FieldView

end
end


-- Positive.ViewComparison
section


/-! # Choosing algebraic closures compatibly in an intermediate extension -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes InfiniteGalois
universe u v w
set_option maxHeartbeats 1200000

variable {L N K : Type u} [Field L] [Field N] [Field K]
    [NumberField L] [NumberField N] [NumberField K] [Algebra L N] [Algebra L K]
    (Q : FieldView L N) (W : FieldView L K)

omit [NumberField N] [NumberField K] in
theorem between (h : W.emb.range ≤ Q.emb.range) :
    ∃ (_ : Algebra N K) (_ : IsScalarTower L N K) (Z : FieldView N K),
      ∀ g, Q.emb (Z.emb g) = W.emb g := by
  obtain ⟨f,hf⟩ := Q.compare W h
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower L N K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let e := Q.e.symm.trans W.e
  have he (x : N) : e (algebraMap N (AlgebraicClosure N) x) =
      algebraMap N (AlgebraicClosure K) x := by
    change W.e (Q.subfield x) = _
    rw [← hf,W.over,IsScalarTower.algebraMap_apply N K (AlgebraicClosure K)]
    rfl
  let Z : FieldView N K := ⟨{ e.toRingEquiv with commutes' := he }⟩
  have hz (x : AlgebraicClosure L) : Z.e (Q.e x) = W.e x :=
    congrArg W.e (Q.e.symm_apply_apply x)
  refine ⟨inferInstance,inferInstance,Z,?_⟩
  intro g
  apply AlgEquiv.ext
  intro x
  apply W.e.injective
  change W.e (actOn (Q.emb (Z.emb g)) x) = W.e (actOn (W.emb g) x)
  rw [W.compat,← hz,Q.compat,Z.compat,hz]

end BUFM.Reduction.FieldView

end
end


-- Positive.SignPreimage
section



/-! # The index of the pulled-back quadratic character -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes InfiniteGalois
universe u v w
set_option maxHeartbeats 1200000

variable {L N A : Type u} [Field L] [Field N] [Field A]
    [NumberField L] [NumberField N] [NumberField A] [Algebra L N] [Algebra L A]
    (Q : FieldView L N) (R : FieldView L A)

omit [NumberField A] [NumberField N] in
theorem quadratic_preimage (h : Module.finrank L N = 2) (hn : Nonreal N)
    {x : GK A} {φ : A →+* ℂ} (hx : RealLift φ x) :
    ((Q.quadratic h).comp R.emb).ker.index = 2 := by
  have hm : Function.Surjective ((Q.quadratic h).comp R.emb) := by
    intro z
    rcases Int.units_eq_one_or z with rfl|rfl
    · exact ⟨1,map_one _⟩
    exact ⟨x,negative h hn (R.descends_real hx)⟩
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hm,
    Nat.card_congr (Subgroup.topEquiv (G := ℤˣ)).toEquiv,Nat.card_eq_fintype_card,
    Fintype.card_units_int]

theorem extension_exists (h : Module.finrank L N = 2) :
    Nonempty (Extension ((Q.quadratic h).comp R.emb).ker) := by
  apply realization
  exact ((quadratic_lc (V' := Q) h).isOpen_fiber 1).preimage R.continuous

end BUFM.Reduction.FieldView

end
end


-- Positive.CMJoin
section


/-! # Constructing the quadratic compositum with compatible geometric points -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes InfiniteGalois
universe u v w
set_option maxHeartbeats 1200000

variable {L N A : Type u} [Field L] [Field N] [Field A]
    [NumberField L] [NumberField N] [NumberField A] [Algebra L N] [Algebra L A]
    (Q : FieldView L N) (R : FieldView L A)

/-- Realize the inverse image of the CM subgroup over the new real
field. The embedding of N is recovered from inclusion of fixed fields. -/
theorem cm_join (h : Module.finrank L N = 2) (hn : Nonreal N)
    {x : GK A} {φ : A →+* ℂ} (hx : RealLift φ x) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra A K)
      (_ : Algebra L K) (_ : IsScalarTower L A K)
      (_ : Algebra N K) (_ : IsScalarTower L N K)
      (V : FieldView A K) (Z : FieldView N K),
      Module.finrank A K = 2 ∧ ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g) := by
  obtain ⟨X⟩ := Q.extension_exists R h
  letI : Algebra L X.E := Algebra.compHom X.E (algebraMap L A)
  letI : IsScalarTower L A X.E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hi : (R.tower X.view).emb.range ≤ Q.emb.range := by
    rintro _ ⟨g,rfl⟩
    rw [← R.tower_emb,← quadratic_kernel (V' := Q) h]
    have hg : X.view.emb g ∈ X.view.emb.range := ⟨g,rfl⟩
    rw [X.image] at hg
    exact hg
  obtain ⟨u,v,Z,hZ⟩ := Q.between _ hi
  refine ⟨X.E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,u,v,X.view,Z,
    ?_,fun g ↦ (hZ g).trans (R.tower_emb X.view g).symm⟩
  rw [← X.view.index,X.image,Q.quadratic_preimage R h hn hx]

end BUFM.Reduction.FieldView

end
end


-- Positive.ConjugateUnit
section


/-! # A uniform power of every CM unit is fixed by conjugation -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

def ActsAsConjugation : Prop :=
  ∀ (φ : K →+* ℂ) (x : K), φ (c x) = starRingEnd ℂ (φ x)

def conjUnit : (𝓞 K)ˣ →* (𝓞 K)ˣ :=
  Units.map (RingOfIntegers.mapRingHom c).toMonoidHom

def asUnit (K : Type u) [Field K] : (𝓞 K)ˣ →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K).toMonoidHom

theorem fixed_torsion (h : ActsAsConjugation c) (u : (𝓞 K)ˣ) :
    u / conjUnit c u ∈ NumberField.Units.torsion K := by
  apply (NumberField.Units.mem_torsion K).mpr
  rintro ⟨_,φ,rfl⟩
  change ‖φ (asUnit K (u / conjUnit c u)).val‖ = 1
  rw [map_div,Units.val_div_eq_div_val,map_div₀,norm_div]
  change ‖φ (asUnit K u).val‖ / ‖φ (c (asUnit K u).val)‖ = 1
  rw [h,Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr (asUnit K u).ne_zero))

theorem power_fixed (h : ActsAsConjugation c) (u : (𝓞 K)ˣ) :
    u ^ (Fintype.card (NumberField.Units.torsion K)) =
      (conjUnit c u) ^ (Fintype.card (NumberField.Units.torsion K)) := by
  let y : NumberField.Units.torsion K := ⟨_,fixed_torsion c h u⟩
  have e := congrArg Subtype.val (pow_card_eq_one (x := y))
  change (u / conjUnit c u) ^ _ = 1 at e
  rwa [div_pow,div_eq_one] at e

end BUFM.Dwork.Hecke

end
end


-- Positive.HeckeMonomial
section


/-! # The monomial of algebraic infinity type in the ideal description of a Hecke character -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

abbrev conjugates (Ω : Type v) [Field Ω] [CharZero Ω] :=
  c.symm.arrowCongr (AlgEquiv.refl : Ω ≃ₐ[ℚ] Ω)

variable (a : (K →ₐ[ℚ] Ω) → ℤ)

def monomial : Kˣ →* Ωˣ :=
  ∏ φ, (Units.map φ.toRingHom.toMonoidHom) ^ a φ

omit [IsAlgClosed Ω] in
theorem monomial_eval (x : Kˣ) :
    (monomial a x).val = ∏ φ, φ x.val ^ a φ := by
  rw [monomial,MonoidHom.finset_prod_apply]
  change Units.coeHom Ω _ = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro φ _
  exact Units.val_zpow_eq_zpow_val (Units.map φ.toRingHom.toMonoidHom x) _

theorem norm_formula {w : ℤ} (ha : ∀ φ, a φ + a (conjugates c Ω φ) = w)
    (u : (𝓞 K)ˣ) :
    (monomial a (asUnit K u) * monomial a (asUnit K (conjUnit c u))).val =
      (algebraMap ℚ Ω (Algebra.norm ℚ (asUnit K u).val)) ^ w := by
  rw [Units.val_mul,monomial_eval,monomial_eval,
    ← Equiv.prod_comp (conjugates c Ω) (fun φ ↦ φ (asUnit K u).val ^ a φ),
    ← Finset.prod_mul_distrib,Algebra.norm_eq_prod_embeddings,← Finset.prod_zpow]
  have hp : ∏ φ : K →ₐ[ℚ] Ω, φ (asUnit K u).val ^ w =
      ∏ φ, conjugates c Ω φ (asUnit K u).val ^ w :=
    (Equiv.prod_comp (conjugates c Ω) (fun φ ↦ φ (asUnit K u).val ^ w)).symm
  rw [hp]
  apply Finset.prod_congr rfl
  intro φ _
  have hn : conjugates c Ω φ (asUnit K u).val ≠ 0 :=
    (map_ne_zero _).mpr (asUnit K u).ne_zero
  rw [← ha φ,add_comm,zpow_add₀ hn]
  rfl

end BUFM.Dwork.Hecke

end
end


-- Positive.UnitExponent
section


/-! # An explicit annihilator of the infinity type on CM units -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

variable (a : (K →ₐ[ℚ] Ω) → ℤ)

theorem norm_square {w : ℤ} (ha : ∀ φ, a φ + a (conjugates c Ω φ) = w) (u : (𝓞 K)ˣ) :
    (monomial a (asUnit K u) * monomial a (asUnit K (conjUnit c u))) ^ 2 = 1 := by
  have h := NumberField.Units.norm K u
  change |Algebra.norm ℚ (asUnit K u).val| = 1 at h
  have h₂ : (Algebra.norm ℚ (asUnit K u).val) ^ 2 = 1 := by
    rw [← sq_abs,h,one_pow]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,norm_formula c a ha,sq,← mul_zpow,← sq,← map_pow,h₂,map_one,
    one_zpow,Units.val_one]

abbrev exponent (K : Type u) [Field K] [NumberField K] :=
  Fintype.card (NumberField.Units.torsion K) * 2 * 2

theorem exponent_pos : 0 < exponent K := by
  unfold exponent
  exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos (by decide)) (by decide)

theorem unit_power (h : ActsAsConjugation c) {w : ℤ}
    (ha : ∀ φ, a φ + a (conjugates c Ω φ) = w) (u : (𝓞 K)ˣ) :
    monomial a (asUnit K u) ^ exponent K = 1 := by
  have hf := congrArg (monomial a ∘ asUnit K) (power_fixed c h u)
  simp only [Function.comp_apply,map_pow] at hf
  have he := congrArg (fun z : Ωˣ ↦ z ^ Fintype.card (NumberField.Units.torsion K))
    (norm_square c a ha u)
  dsimp only at he
  rw [one_pow,pow_right_comm,mul_pow,← hf,← sq] at he
  rw [exponent,pow_mul,pow_mul,he]

end BUFM.Dwork.Hecke

end
end


-- Positive.SeparationPrime
section



/-! # Separation of roots of unity by reduction in an auxiliary characteristic -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField
variable {q e : ℕ}

omit [IsAlgClosed Ω] in
theorem separation_prime (Ω : Type v) [Field Ω] [CharZero Ω]
    (h : q.Prime) (he : 0 < e) (hl : e < q) :
    ∃ I : Ideal (𝓞 Ω), (q : 𝓞 Ω ⧸ I) = 0 ∧ (e : 𝓞 Ω ⧸ I) ≠ 0 := by
  let P := Ideal.span {(q:ℤ)}
  haveI : P.IsPrime := (Ideal.span_singleton_prime
    (show (q:ℤ) ≠ 0 from Int.natCast_ne_zero.mpr h.ne_zero)).mpr (Nat.prime_iff_prime_int.mp h)
  obtain ⟨I,_,_,hI⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (𝓞 Ω))
    (by rw [Ideal.comap_bot_of_injective (algebraMap ℤ (𝓞 Ω)) (RingHom.injective_int _)]; exact bot_le)
  unfold P at hI
  have eq (b : ℕ) : (b : 𝓞 Ω ⧸ I) = 0 ↔ q ∣ b := by
    rw [← Int.natCast_dvd_natCast,← Ideal.mem_span_singleton,← hI,Ideal.mem_comap,
      ← Ideal.Quotient.eq_zero_iff_mem,map_natCast,map_natCast]
  exact ⟨I,(eq q).mpr dvd_rfl,fun x ↦ (not_le_of_gt hl) (Nat.le_of_dvd he ((eq e).mp x))⟩

end BUFM.Dwork.Hecke

end
end


-- Positive.IntegralMonomial
section



/-! # Integral values of the monomial on principal congruence units -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

variable (a : (K →ₐ[ℚ] Ω) → ℤ)

set_option synthInstance.maxHeartbeats 180000

def iu (a : (K →ₐ[ℚ] Ω) → ℤ) (u : (𝓞 K)ˣ) : (𝓞 Ω)ˣ :=
  ∏ φ, Units.map (RingOfIntegers.mapRingHom φ).toMonoidHom u ^ a φ

omit [IsAlgClosed Ω] in
theorem iu_val (u : (𝓞 K)ˣ) : asUnit Ω (iu a u) = monomial a (asUnit K u) := by
  rw [iu,map_prod,monomial,MonoidHom.finset_prod_apply]
  apply Finset.prod_congr rfl
  intro φ _
  rw [map_zpow]
  rfl

omit [IsAlgClosed Ω] in
theorem iu_reduce {q : ℕ} {I : Ideal (𝓞 Ω)} (hq : (q : 𝓞 Ω ⧸ I) = 0)
    {u : (𝓞 K)ˣ} (hu : (q : 𝓞 K) ∣ u.val - 1) :
    Ideal.Quotient.mk I (iu a u).val = 1 := by
  let f := Units.map (Ideal.Quotient.mk I).toMonoidHom
  suffices f (iu a u) = 1 from congrArg Units.val this
  rw [iu,map_prod]
  apply Finset.prod_eq_one
  intro φ _
  let t := RingOfIntegers.mapRingHom φ
  have he : f (Units.map t.toMonoidHom u) = 1 := by
    apply Units.ext
    change Ideal.Quotient.mk I (t u.val) = 1
    obtain ⟨y,hy⟩ := hu
    rw [← sub_eq_zero,← map_one (Ideal.Quotient.mk I),← map_sub,← map_one t,← map_sub,
      hy,map_mul,map_natCast,map_mul,map_natCast,hq,zero_mul]
  rw [map_zpow,he,one_zpow]

end BUFM.Dwork.Hecke

end
end
