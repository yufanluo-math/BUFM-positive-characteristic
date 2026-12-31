import CoreBatch10303
import CoreBatch10305
import CoreBatch00369
import BUFM.RootsUnchanged


-- Positive.AvatarInducer
section



/-! # The integral avatar gives an algebraic inducing character on the specified open subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

variable {W : RegularHecke D E a n}

variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

namespace SplitReciprocity
variable {A : CMReciprocity D H c} {P : SplitReciprocity V A E ℓ}
    {B : Set ℕ} {ψ : H →* ℤ_[ℓ]ˣ}

variable {ι : Type u} [Fintype ι] {Y : CMIndices K ι}

theorem inducing_character {A : CMReciprocity D Y.σ.ker Y.c} (P : SplitReciprocity V A E ℓ)
    (W : RegularHecke D E a n) (hc : NoConductor A W B) (hb : ℓ ∉ B)
    (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n) (hN : n+1 = Fintype.card ι)
    (hl : Labels V Y a) :
    ∃ ψ : Y.σ.ker →* ℤ_[ℓ]ˣ, Algebraic Y.σ Y.c Y.o ψ := by
  haveI := top_group (K := K)
  haveI := compact_galois (K := K)
  haveI : CompactSpace Y.σ.ker := isCompact_iff_compactSpace.mp
    (Y.σ.ker.isClosed_of_isOpen (Y.openKer.isOpen_fiber 1)).isCompact
  obtain ⟨χ,ht,hχ⟩ := P.toSplitCoordinates.descend W A.toReciprocity
  have hp : P.Realizes W χ := hχ
  obtain ⟨C,hC,hC'⟩ := finite_support A W
  refine ⟨χ,Y.cyc,Y.openKer,Y.infinity,Y.cm,ht,?_,hp.polarized ha hN,?_,?_⟩
  · exact ⟨insert ℓ C,hC.insert _,fun _ hv _ hw ↦ hp.outside hC' hv hw⟩
  · exact fun _ hv _ hw _ hg ↦ P.splits _ hv _ hw hg
  intro v hv l hw
  obtain ⟨j,hj⟩ := hp.local_labels hc hb hv hw
  obtain ⟨b,hb⟩ := hl j
  refine ⟨b,fun g x hx y hy ↦ ?_⟩
  rw [hj g x hx y hy,hb]

end SplitReciprocity

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ReciprocityLaws
section


/-! # Separating the class field theory input from the choice of a coefficient prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

variable {W : RegularHecke D E a n}

variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

/-- The abstract form of the split-prime assertion only asks for one
embedding of the chosen value field into the rational completion. -/
def EmbeddedPrimes : Prop :=
  ∀ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E →
    ∀ m b : ℕ, 0 < m → ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime),
      b < ℓ ∧ m ∣ ℓ-1 ∧ Nonempty (E →ₐ[ℚ] ℚ_[ℓ])

/-- Standard arithmetic inputs. The finite ideles and their topology
are fixed. No infinity type, Hecke character or induced representation
is supplied by these inputs. -/
def ReciprocityLaws.{b} : Prop :=
  ∀ {K F L : Type b} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra K L] [Algebra F L] (V : FieldView K L)
    (H : Subgroup (GK K)) (c : GK K) (J : L ≃ₐ[ℚ] L), V.emb.range = H →
    RealPart F J → (∀ t, V.subfield (J t) = actOn c (V.subfield t)) →
    ∃ (D : QuadraticData F J) (A : CMReciprocity D H c),
      ∀ (E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E),
      normalClosure ℚ L ℂ ≤ E →
      ∀ (ℓ : ℕ) (_ : Fact ℓ.Prime), Nonempty (E →ₐ[ℚ] ℚ_[ℓ]) →
        Nonempty (SplitReciprocity V A E ℓ)

open SplitReciprocity
variable {ι : Type u} [Fintype ι] {Y : CMIndices K ι}

theorem avatar_prime (hr : ReciprocityLaws.{u}) (hs : EmbeddedPrimes) (h : RealPart F J)
    (hY : V.emb.range = Y.σ.ker) (hj : ∀ t, V.subfield (J t) = actOn Y.c (V.subfield t))
    (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n) (hn : Odd n)
    (hN : n+1 = Fintype.card ι) (hl : Labels V Y a)
    (m b : ℕ) (hm : 0 < m) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), b < ℓ ∧ m ∣ ℓ-1 ∧
      ∃ ψ : Y.σ.ker →* ℤ_[ℓ]ˣ, Algebraic Y.σ Y.c Y.o ψ := by
  obtain ⟨D,A,hA⟩ := hr V _ _ _ hY h hj
  obtain ⟨E,hE,⟨W⟩⟩ := RegularHecke.choose D h ha hn
  obtain ⟨B,hB,hc⟩ := finite_support A W
  obtain ⟨z,hz⟩ := hB.bddAbove
  obtain ⟨ℓ,hℓ,hg,hd,he⟩ := hs E hE m (max b z) hm
  obtain ⟨P⟩ := hA E hE W.closure_le ℓ hℓ he
  have hb : ℓ ∉ B := fun h ↦ not_le.mpr hg ((hz h).trans (le_max_right _ _))
  exact ⟨ℓ,hℓ,(le_max_left _ _).trans_lt hg,hd,inducing_character P W hc hb ha hN hl⟩

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CofinalEmbeddings
section




/-! # A cofinal supply of rational completions satisfying a congruence -/
noncomputable section
namespace BUFM.PositiveBG
open Polynomial Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace CompletionPrime
variable {f : ℤ[X]} {p b : ℕ}

open PadicInt IntermediateField SinglePlace.Induction

theorem order_at_split {m : ℕ} [Fact p.Prime] (hm : 0 < m) (hp : m < p)
    {ζ : ℚ_[p]} (hζ : IsPrimitiveRoot ζ m) : m ∣ p-1 := by
  have hv : ‖ζ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
    rw [← norm_pow,hζ.pow_eq_one,norm_one,one_pow]
  let z : ℤ_[p] := ⟨ζ,hv.le⟩
  have hz : IsPrimitiveRoot z m :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap ℤ_[p] ℚ_[p]) hζ
      (IsFractionRing.injective _ _)
  have hn : (m : ZMod p) ≠ 0 :=
    fun he ↦ (not_le.mpr hp) (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff _ p m).mp he))
  have hs := Primes.reduce_primitive toZMod hn hz
  exact hs.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (hs.ne_zero hm.ne'))

theorem embedded : EmbeddedPrimes := by
  intro E hE m b hm
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)
  have hz : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hi : IsIntegral ℚ ζ := (hz.isIntegral hm).tower_top
  haveI : FiniteDimensional ℚ ℚ⟮ζ⟯ := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ (rfl : _ = ζ)
    exact hi
  let M := E ⊔ ℚ⟮ζ⟯
  haveI : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  haveI := NumberField.of_module_finite ℚ M
  let z : M := ⟨ζ,(show ℚ⟮ζ⟯ ≤ M from le_sup_right) (mem_adjoin_simple_self _ _)⟩
  have hr : IsPrimitiveRoot z m :=
    IsPrimitiveRoot.of_map_of_injective (f := M.val) hz M.val.injective
  obtain ⟨ℓ,hℓ,hg,⟨e⟩⟩ := prime_embedding M (max b m)
  refine ⟨ℓ,hℓ,(le_max_left _ _).trans_lt hg,?_,⟨e.comp (IntermediateField.inclusion le_sup_left)⟩⟩
  exact order_at_split hm ((le_max_right _ _).trans_lt hg)
    (hr.map_of_injective (f := e) e.injective)

end CompletionPrime
end BUFM.PositiveBG

end
end
