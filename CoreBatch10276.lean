import CoreBatch10273
import CoreBatch10270
import CoreBatch10269
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Topology.UniformSpace.AbstractCompletion


-- Positive.AdmissibleCohomology
section


/-! # Checking the hypotheses from a smooth Dwork fibre and a cyclotomic image -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag AtCoefficient Dwork.Binary Dwork.Matching
    SingleBlock SinglePlace CutAt
namespace AuxiliaryPrime
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K E k : Type u} [Field K] [NumberField K] [Field E] [Field k]
    {V : Curves.Valuation.{u} p} {j : FractionRing V.D →+* E}
    {W : GK K →* GL ι V.D} {T : GK K → GL ι k}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}

open Dwork.Correction Avoidance Completions
variable {H : Type u} [Field H] [NumberField H] [Algebra H K] {Q : FieldView H K}
    {κ : ℤ_[p] →+* V.D} {d : ℤ}

variable [CharZero V.D] [CharZero E] [IsAlgClosed E]
    {Λ : CoefficientTheory.{u}} {C : AlgebraicField K}

structure Cohomology (Λ : CoefficientTheory.{u}) (Q : FieldView H K)
    (e : ι ≃ Dwork.Index D.r) (T : GK K → GL ι k)
    (κ : ℤ_[p] →+* V.D) (j : FractionRing V.D →+* E) (W : GK K →* GL ι V.D) where
  comparison : Crystals p e (scalarExtension j W)
  regular : Λ.regularCrystal κ j W
  levels : ∀ m, IsLocallyConstant (modLevel W m)
  finite : FiniteRamification W
  pairing : TatePairing Q κ W ((D.m : ℤ)-2)
  f : k →+* ResidueField V.D
  red : ∀ g, latticeBar W g = GeneralLinearGroup.map f (T g)

theorem Cohomology.eligible (h : Cohomology Λ Q e T κ j W)
    (hr : RealBase H) (hi : Nonreal K) (hd : Module.finrank H K = 2)
    (hp : 2*(D.n + 1) < p) (hs : D.m ∣ p-1)
    (hx : ∀ ζ : K, ¬ IsPrimitiveRoot ζ p) (hb : CyclotomicSimple p T) :
    EligibleSystem Λ Q κ j W ((D.m : ℤ)-2) := by
  have hn := D.n_pos
  have he := rank_eq e
  exact ⟨hr,hi,hd,by omega,by omega,by omega,hx,hb.extend h.f h.red,h.regular,
    h.levels,h.finite,odd_power D κ,h.pairing,h.comparison.flags hs⟩

omit [NumberField H] in
theorem EligibleSystem.bound (h : EligibleSystem Λ Q κ j W d)
    (s : Submodule E (ι → E)) : 2*(Module.finrank E s + 1) ≤ p := by
  have hb := s.finrank_le
  rw [finrank_pi] at hb
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb 1)).trans h.large

end AuxiliaryPrime

end BUFM.PositiveBG

end
end


-- Positive.FermatComparison
section



/-! # The two block conditions in the change of coefficient prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {T : GK K →* GL ι k} {z : Frobenius K}

variable {Ω E : Type u} [Field Ω] [Field E] {i : k →+* Ω} {j : E →+* Ω}
    {N : Matrix ι ι Ω} {M : Module.End k (ι → k)}
    {M' : Module.End E (ι → E)}

variable {ℓ : ℕ} {R : GK K →* GL ι E}

open Ordinary OrderedFlag AtCoefficient CutAt Reduction.Avoidance
variable {π : ParameterData K ι Ω} {χ : Place K → Ω}
    {V : Curves.Valuation.{u} p} {b : FractionRing V.D →+* E}
    {W : GK K →* GL ι V.D} {μ : GK K →* V.Dˣ}

variable [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]

open Dwork.Hecke
variable {ψ : Ideals K →* Ωˣ}
variable [CharZero Ω] {a : (K →ₐ[ℚ] Ω) → ℤ}

open Dwork.Matching Dwork.Fermat Completions
variable {L : Type u} [Field L] [NumberField L] [Algebra L K]
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r} {ζ : K} {ξ : Ω}

variable {C : FermatChoice e ζ ξ} {κ : ℤ_[p] →+* V.D}

open Specialization

structure FermatComparison (C : FermatChoice e ζ ξ) (b : FractionRing V.D →+* E)
    (W : GK K →* GL ι V.D) (μ : GK K →* V.Dˣ) (R : GK K →* GL ι E)
    (ℓ : ℕ) (T : GK K →* GL ι k) where
  j : E →+* Ω
  π : ParameterData K ι Ω
  adic : AdicMap b
  levels : ∀ n, IsLocallyConstant (modLevel W n)
  i : k →+* Ω
  aux : CompatibleAt π ℓ i T
  traces : FibreCounts b j i W T
  auto : AutomorphicAt (π.twisted (IdealValues C.ψ)) p j R
  central : CentralFormula j R C.ψ C.weight
  integral : IntegralChar μ
  good : ∃ S : Set (Place K), S.Finite ∧ OnPrimes (valueMap b j) C.ψ μ S

variable {q : ℕ}

omit [Fact p.Prime] [CharZero E] [IsAlgClosed E] [T2Space E] in
theorem FermatComparison.companion (h : FermatComparison C b W μ R ℓ T)
    (A : Arithmetic.{u}) (hp : BlocksOver p T) (hq : BlocksOver q T)
    (hl : p ≠ ℓ) (hr : q.Prime) (h₁ : q ≠ p) (h₂ : q ≠ ℓ) :
    RegularAt (h.π.twisted (IdealValues C.ψ)) p ∧ Nonempty (FermatCompanion C b W μ R) := by
  obtain ⟨z,hz⟩ := at_prime A K hr
  exact ⟨(regular_at A hp hl h.aux).twist _,
    ⟨⟨h.j,h.π,h.adic,h.levels,.atPrime ℓ h.i T z (hz ▸ h₁) (hz ▸ h₂)
      (hq.at_frobenius hz) h.aux h.traces,h.auto,h.central,h.integral,h.good⟩⟩⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ShiftedWeights
section



/-! # Infinity types after a twist and normalization of the Fermat weights -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 2800000

open SingleBlock Primes Dwork.Hecke Dwork.Matching Dwork.Fermat
  Dwork.Correction Ordinary OrderedFlag AtCoefficient CutAt Reduction.Avoidance
  Specialization AuxiliaryPrime Completions
open scoped Classical
namespace SinglePlace
variable {K H Ω : Type u} [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra H K] [Field Ω] [CharZero Ω] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r} {ζ : K} {ξ : Ω}
    {a : (K →ₐ[ℚ] Ω) → ι → ℤ} {b : (K →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals K →* Ωˣ}

def translate (a : (K →ₐ[ℚ] Ω) → ι → ℤ) (b : (K →ₐ[ℚ] Ω) → ℤ) :=
  fun φ i ↦ a φ i + b φ

def weightZero (a : (K →ₐ[ℚ] Ω) → ι → ℤ) : Prop :=
  ∀ φ, ∃ u : ι ≃ Fin (Fintype.card ι), ∀ i, a φ i = (u i).val

def totalWeight (a : (K →ₐ[ℚ] Ω) → ι → ℤ) := fun φ ↦ ∑ i, a φ i

def fermatWeights (e : ι ≃ Dwork.Index D.r) (z : (K →ₐ[ℚ] Ω) → (ZMod D.m)ˣ) :=
  fun φ i ↦ hodgeAt (z φ) (labels D e) i

def fermatShift (e : ι ≃ Dwork.Index D.r) (z : (K →ₐ[ℚ] Ω) → (ZMod D.m)ˣ) :=
  fun φ ↦ shift (z φ) (labels D e)

omit [LinearOrder ι] in
theorem zero_of_fermat (e : ι ≃ Dwork.Index D.r) (z : (K →ₐ[ℚ] Ω) → (ZMod D.m)ˣ) :
    weightZero (translate (fermatWeights e z) (fermatShift e z)) := by
  intro φ
  exact normalized_interval (z φ) (sum_labels e)
    ((Dwork.exponent_inj D.odd D.size).comp e.injective) D.odd

omit [LinearOrder ι] in
theorem FermatChoice.same_indices {z : (K →ₐ[ℚ] Ω) → (ZMod D.m)ˣ}
    (h : IsPrimitiveRoot ξ D.m) (hz : ∀ φ, φ ζ = ξ ^ (filtrationIndex (z φ)).val.val) (C : FermatChoice e ζ ξ) :
    C.indices = z := by
  funext φ
  apply filtrationIndex_injective
  apply Units.ext
  apply ZMod.val_injective
  exact h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((C.labelsAt φ).symm.trans (hz φ))

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CentralQuotient
section


/-! # Recovering the initial central character from the normalized twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 2800000

open SingleBlock Primes Dwork.Hecke Dwork.Matching Dwork.Fermat
  Dwork.Correction Ordinary OrderedFlag AtCoefficient CutAt Reduction.Avoidance
  Specialization AuxiliaryPrime Completions
open scoped Classical
namespace SinglePlace
variable {K H Ω : Type u} [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra H K] [Field Ω] [CharZero Ω] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r} {ζ : K} {ξ : Ω}
    {a : (K →ₐ[ℚ] Ω) → ι → ℤ} {b : (K →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals K →* Ωˣ}

omit [LinearOrder ι] in
theorem translate_monomial (x : Kˣ) :
    monomial (totalWeight (translate a b)) x =
      monomial (totalWeight a) x * (monomial b x) ^ Fintype.card ι := by
  have he (φ) : totalWeight (translate a b) φ = totalWeight a φ + b φ * Fintype.card ι := by
    simp only [totalWeight,translate,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_comm]
  rw [monomial,monomial,monomial,MonoidHom.finset_prod_apply,MonoidHom.finset_prod_apply,
    MonoidHom.finset_prod_apply,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro φ _
  let u : Kˣ →* Ωˣ := Units.map φ.toRingHom.toMonoidHom
  have r : u ^ (b φ * (Fintype.card ι : ℤ)) = (u ^ b φ) ^ Fintype.card ι :=
    (zpow_mul u (b φ) (Fintype.card ι)).trans (zpow_natCast _ _)
  rw [he,zpow_add,r,MonoidHom.mul_apply,MonoidHom.pow_apply]

omit [LinearOrder ι] in
theorem divide_infinity {d q : ℕ} {δ : Ideals K →* Ωˣ}
    (h : InfinityType d (totalWeight (translate a b)) δ) (hψ : InfinityType q b ψ) :
    InfinityType (d*q) (totalWeight a) (δ / ψ ^ Fintype.card ι) := by
  intro x hx
  rw [MonoidHom.div_apply,MonoidHom.pow_apply,h x (hx.lower (dvd_mul_right _ _)),
    hψ x (hx.lower (dvd_mul_left _ _)),translate_monomial,mul_div_cancel_right]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CentralUntwist
section


/-! # The central determinant identity at unramified places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 2800000

open SingleBlock Primes Dwork.Hecke Dwork.Matching Dwork.Fermat
  Dwork.Correction Ordinary OrderedFlag AtCoefficient CutAt Reduction.Avoidance
  Specialization AuxiliaryPrime Completions
open scoped Classical
namespace SinglePlace
variable {K H Ω : Type u} [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra H K] [Field Ω] [CharZero Ω] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r} {ζ : K} {ξ : Ω}
    {a : (K →ₐ[ℚ] Ω) → ι → ℤ} {b : (K →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals K →* Ωˣ}

variable {E : Type u} [Field E] {j : E →+* Ω} {T : GK K →* GL ι E}
    {π : ParameterData K ι Ω}

def CentralAt (j : E →+* Ω) (T : GK K →* GL ι E)
    (a : (K →ₐ[ℚ] Ω) → ι → ℤ) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∃ δ : Ideals K →* Ωˣ, InfinityType d (totalWeight a) δ ∧
    AtGood fun z : Frobenius K ↦ j (T z.φ⁻¹).val.det = IdealValues δ z.v

theorem CentralAt.untwist (c : CentralAt j T (translate a b))
    {q : ℕ} (hq : q ≠ 0) (hψ : InfinityType q b ψ) :
    CentralFormula j T ψ (totalWeight a) := by
  obtain ⟨d,hd,δ,hδ,S,hS,hs⟩ := c
  refine ⟨d*q,mul_ne_zero hd hq,δ / ψ ^ Fintype.card ι,divide_infinity hδ hψ,S,hS,?_⟩
  intro z hz
  rw [hs z hz]
  simpa only [IdealValues,MonoidHom.div_apply,MonoidHom.pow_apply,Units.val_mul,Units.val_pow_eq_pow_val]
    using congrArg Units.val (mul_div_cancel ((ψ (primeIdeal z.v)) ^ Fintype.card ι)
      (δ (primeIdeal z.v))).symm

theorem CentralAt.fermat (C : FermatChoice e ζ ξ)
    (c : CentralAt j T
      (translate (fermatWeights e C.indices) (fermatShift e C.indices))) :
    CentralFormula j T C.ψ C.weight :=
  c.untwist C.prime.ne_zero C.infinity

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.LabelledParameters
section



/-! # Hodge labels and cuspidal parameters with a common coefficient field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 2800000

open SingleBlock Primes Dwork.Hecke Dwork.Matching Dwork.Fermat
  Dwork.Correction Ordinary OrderedFlag AtCoefficient CutAt Reduction.Avoidance
  Specialization AuxiliaryPrime Completions
open scoped Classical
namespace SinglePlace
variable {K H Ω : Type u} [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra H K] [Field Ω] [CharZero Ω] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r} {ζ : K} {ξ : Ω}
    {a : (K →ₐ[ℚ] Ω) → ι → ℤ} {b : (K →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals K →* Ωˣ}

/-- The three relations specify a coefficient embedding, the multiset
of labelled Hodge--Tate weights of a representation and the finite
parameters of a polarized regular algebraic cuspidal representation.
The third relation includes the CM condition on the fields. -/
structure Parameters.{a} where
  coefficients : ∀ {p : ℕ} [Fact p.Prime] {E Ω : Type a} [Field E] [CharZero E]
    [IsAlgClosed E] [TopologicalSpace E] [T2Space E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω],
    (ℤ_[p] →+* E) → (E →+* Ω) → Prop
  graded : ∀ {p : ℕ} [Fact p.Prime] {K ι E Ω : Type a} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω],
    (ℤ_[p] →+* E) → (E →+* Ω) → (GK K →* GL ι E) → ((K →ₐ[ℚ] Ω) → ι → ℤ) → Prop
  cusp : ∀ {H K ι Ω : Type a} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra H K] [Fintype ι] [LinearOrder ι] [Field Ω] [CharZero Ω] [IsAlgClosed Ω],
    FieldView H K → ParameterData K ι Ω → ((K →ₐ[ℚ] Ω) → ι → ℤ) → Prop

variable [IsAlgClosed Ω] {U : Parameters.{u}} {A₀ : Spectra.{u}} {Λ : CoefficientTheory.{u}}

def Parameters.recognition (U : Parameters.{u}) (Λ : CoefficientTheory.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {H K ι E Ω : Type u} [Field H] [NumberField H]
    [Field K] [NumberField K] [Algebra H K] [Fintype ι] [LinearOrder ι]
    [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E} {W : GK K →* GL ι V.D}
    {d : ℤ} (Q : FieldView H K) {i : E →+* Ω} {a : (K →ₐ[ℚ] Ω) → ι → ℤ},
      RealBase H → Nonreal K → finrank H K = 2 → Λ.automorphic κ j W d →
      U.graded (j.comp ((inc V).comp κ)) i (scalarExtension j W) a →
      ∃ π : ParameterData K ι Ω, U.cusp Q π a ∧ CompatibleAt π p i (scalarExtension j W)

def Parameters.twist (U : Parameters.{u}) : Prop :=
  ∀ {H K ι Ω : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra H K] [Fintype ι] [LinearOrder ι] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {Q : FieldView H K} {π : ParameterData K ι Ω} {a : (K →ₐ[ℚ] Ω) → ι → ℤ}
    {b : (K →ₐ[ℚ] Ω) → ℤ} {q : ℕ} {ψ : Ideals K →* Ωˣ},
    U.cusp Q π a → q ≠ 0 → InfinityType q b ψ →
    U.cusp Q (π.twisted (IdealValues ψ)) (translate a b)

def Parameters.galois (U : Parameters.{u}) (A₀ : Spectra.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {H K ι E Ω : Type u} [Field H] [NumberField H]
    [Field K] [NumberField K] [Algebra H K] [Fintype ι] [LinearOrder ι]
    [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {Q : FieldView H K} {π : ParameterData K ι Ω} {a : (K →ₐ[ℚ] Ω) → ι → ℤ}
    {i : ℤ_[p] →+* E} {j : E →+* Ω},
    U.coefficients i j → U.cusp Q π a → weightZero a →
    ∃ R : GK K →* GL ι E, AutomorphicAt π p j R ∧ CentralAt j R a ∧
      (RegularAt π p → A₀.polarized.attached Q i R)

structure ParameterLaws (U : Parameters.{u}) (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u}) :
    Prop where
  recognize : U.recognition Λ
  change : U.twist
  galois : U.galois A₀

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.GradedRestriction
section



/-! # Base change of labelled graded pieces and the embedding convention -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Dwork Dwork.Hecke Dwork.Matching SingleBlock OrderedFlag
namespace SinglePlace
variable {K B : Type u} [Field K] [Field B] [NumberField K] [NumberField B] [Algebra K B]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {D : Numbers} {e : ι ≃ Index D.r}
    {U : Parameters.{u}} {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E} {j : E →+* Ω}
    {r : GK K →* GL ι E} {ζ : K} {ξ : Ω}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2800000

def downEmbedding (φ : B →ₐ[ℚ] Ω) := φ.comp (IsScalarTower.toAlgHom ℚ K B)

/-- Functoriality of the labelled Hodge grading under restriction. -/
def Parameters.restricts (U : Parameters.{u}) : Prop :=
  ∀ {K B : Type u} [Field K] [Field B] [NumberField K] [NumberField B] [Algebra K B]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a : (K →ₐ[ℚ] Ω) → ι → ℤ} (Y : FieldView K B),
    U.graded κ j r a → U.graded κ j (r.comp Y.emb) (a ∘ downEmbedding)

/-- The label at one embedding determines all labels, including after extension. -/
def FermatGrading (U : Parameters.{u}) (κ : ℤ_[p] →+* E) (j : E →+* Ω) (r : GK K →* GL ι E)
    (e : ι ≃ Index D.r) (ζ : K) (ξ : Ω) : Prop :=
  ∀ z : (K →ₐ[ℚ] Ω) → (ZMod D.m)ˣ, (∀ φ, φ ζ = ξ ^ (filtrationIndex (z φ)).val.val) →
    U.graded κ j r (fermatWeights e z)

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.LabelledPeriods
section


/-! # Hodge--Tate labels via a basis of the semilinear representation over the completed closure -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K B : Type u} [Field K] [Field B] [NumberField K] [NumberField B] [Algebra K B]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 250000

/-- A realization of the completion of an algebraic closure of Q_p.
The norm condition fixes its topology on Q_p. -/
structure CompletionData (κ : ℤ_[p] →+* E) where
  C : Type u
  [field : NormedField C]
  [complete : CompleteSpace C]
  i : E →+* C
  norm : ∀ x, ‖i (κ x)‖ = ‖x‖
  dense : DenseRange i
  algebraic : letI := κ.toAlgebra; Algebra.IsAlgebraic ℤ_[p] E

attribute [instance] CompletionData.field CompletionData.complete

variable (D : CompletionData κ)

def label (j : E →+* Ω) (τ : AlgebraicClosure K →+* E) : K →ₐ[ℚ] Ω :=
  (j.comp (τ.comp (algebraMap K _))).toRatAlgHom

/-- Fix finitely many algebraic coefficients to pass to an open subgroup.
The convention is HT(ε) = -1. The automorphism of the completion and the
absolute Galois element must induce the same action at the chosen embedding. -/
def CompletionData.BasisAt (r : GK K →* GL ι E) (τ : AlgebraicClosure K →+* E) (b : ι → ℤ) : Prop :=
  ∃ (S : Finset E) (X : GL ι D.C), ∀ (α : D.C ≃+* D.C), Continuous α →
    (∀ z, α (D.i (κ z)) = D.i (κ z)) → (∀ z ∈ S, α (D.i z) = D.i z) →
    (∀ g i j, α (D.i ((r g).val i j)) = D.i ((r g).val i j)) ∧
    ∀ g : GK K, (∀ x, α (D.i (τ x)) = D.i (τ (actOn g x))) →
      D.i.mapMatrix (r g).val * α.toRingHom.mapMatrix X.val = X.val *
        Matrix.diagonal (fun i ↦ D.i (κ (((epsilon K p g)^(-b i)).val)))

def graded (κ : ℤ_[p] →+* E) (j : E →+* Ω) (r : GK K →* GL ι E)
    (a : (K →ₐ[ℚ] Ω) → ι → ℤ) : Prop :=
  Function.Bijective j ∧ ∃ D : CompletionData κ,
    ∀ τ : AlgebraicClosure K →+* E, D.BasisAt r τ (a (label j τ))

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.FiniteCoefficientNorm
section



/-! # Norm comparison on a finite extension of a complete field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

namespace Norms
variable {L : Type u} [Field L] {F : Type v} [NontriviallyNormedField F] [CompleteSpace F]
    {C B : Type u} [NormedField C] [NormedField B]

theorem finite_bound [Algebra F L] [FiniteDimensional F L] (f : L →+* C) (g : L →+* B)
    (hf : ∀ t : F, ‖f (algebraMap F L t)‖ = ‖t‖)
    (hg : ∀ t : F, ‖g (algebraMap F L t)‖ = ‖t‖) (x : L) : ‖g x‖ ≤ ‖f x‖ := by
  letI := NormedField.induced L C f f.injective
  letI := (g.comp (algebraMap F L)).toAlgebra
  letI : NormedAlgebra F L := ⟨fun a y ↦ le_of_eq (by
    rw [Algebra.smul_def]
    change ‖f (algebraMap F L a * y)‖ = ‖a‖ * ‖f y‖
    rw [map_mul,norm_mul,hf])⟩
  letI : NormedAlgebra F B := ⟨fun a y ↦ le_of_eq (by
    rw [Algebra.smul_def,norm_mul]
    exact congrArg (· * ‖y‖) (hg a))⟩
  let h : L →ₐ[F] B := { g with commutes' := fun _ ↦ rfl }
  let A : L →L[F] B := ⟨h.toLinearMap,h.toLinearMap.continuous_of_finiteDimensional⟩
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr ((map_ne_zero f).mpr hx)
  by_contra! he
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖A‖ ((one_lt_div hx').mpr he)
  rw [div_pow,lt_div_iff₀ (pow_pos hx' n),← norm_pow,← norm_pow,← map_pow,← map_pow] at hn
  exact (not_lt.mpr (A.le_opNorm (x^n))) hn

end Norms

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.AlgebraicCoefficientNorm
section



/-! # Uniqueness of the norm on an algebraic coefficient extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

namespace Norms
variable {L : Type u} [Field L] {F : Type v} [NontriviallyNormedField F] [CompleteSpace F]
    {C B : Type u} [NormedField C] [NormedField B]

theorem algebraic [Algebra F L] [Algebra.IsAlgebraic F L] (f : L →+* C) (g : L →+* B)
    (hf : ∀ t : F, ‖f (algebraMap F L t)‖ = ‖t‖)
    (hg : ∀ t : F, ‖g (algebraMap F L t)‖ = ‖t‖) (x : L) : ‖f x‖ = ‖g x‖ := by
  let L₀ := IntermediateField.adjoin F ({x} : Set L)
  haveI : FiniteDimensional F L₀ :=
    IntermediateField.adjoin.finiteDimensional ((Algebra.IsAlgebraic.isAlgebraic x).isIntegral (K := F))
  let y : L₀ := ⟨x,IntermediateField.subset_adjoin F _ (Set.mem_singleton _)⟩
  let i := L₀.val.toRingHom
  exact le_antisymm
    (finite_bound (F:=F) (g.comp i) (f.comp i) hg hf y)
    (finite_bound (F:=F) (f.comp i) (g.comp i) hf hg y)

end Norms

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.ComparePeriodNorms
section


/-! # The completed closures induce the same coefficient norm -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

variable (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
namespace CompletionData

omit [NumberField K] [CharZero E] [IsAlgClosed E] in
theorem scalar_injective (D : CompletionData κ) : Function.Injective κ := by
  intro a b h
  have he := D.norm (a-b)
  rw [map_sub,h,sub_self,map_zero,norm_zero,eq_comm,norm_eq_zero,sub_eq_zero] at he
  exact he

omit [NumberField K] [CharZero E] [IsAlgClosed E] in
theorem extends_padic (x : ℚ_[p]) :
    ‖D.i ((IsFractionRing.lift D.scalar_injective) x)‖ = ‖x‖ := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) x
  rw [map_div₀,map_div₀,IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap,
    norm_div,norm_div,D.norm,D.norm]
  rfl

omit [NumberField K] [CharZero E] [IsAlgClosed E] in
theorem compare_norm (D' : CompletionData κ) (x : E) : ‖D.i x‖ = ‖D'.i x‖ := by
  letI := κ.toAlgebra
  letI := (IsFractionRing.lift (K := ℚ_[p]) D.scalar_injective).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] E := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsFractionRing.lift_algebraMap D.scalar_injective x).symm
  haveI := D.algebraic
  haveI : Algebra.IsAlgebraic ℚ_[p] E := ⟨fun y ↦
    IsAlgebraic.extendScalars (IsFractionRing.injective ℤ_[p] ℚ_[p])
      (Algebra.IsAlgebraic.isAlgebraic y)⟩
  exact Norms.algebraic (F := ℚ_[p]) D.i D'.i D.extends_padic D'.extends_padic x

end CompletionData

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.RestrictLocalAutomorphism
section


/-! # Restriction of an automorphism of the completed coefficient field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

variable (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
namespace CompletionData

omit [CharZero E] [IsAlgClosed E] [NumberField K] in
theorem restrict (α : D.C ≃+* D.C) (h : ∀ x : K,
    α (D.i (τ (algebraMap K _ x))) = D.i (τ (algebraMap K _ x))) :
    ∃ g : GK K, ∀ x, α (D.i (τ x)) = D.i (τ (actOn g x)) := by
  letI := (D.i.comp τ).toAlgebra
  letI := ((D.i.comp τ).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) D.C := IsScalarTower.of_algebraMap_eq' rfl
  let β : D.C ≃ₐ[K] D.C := {α with commutes' := h}
  exact ⟨β.restrictNormal (AlgebraicClosure K),
    fun x ↦ (β.restrictNormal_commutes (AlgebraicClosure K) x).symm⟩

omit [CharZero E] [IsAlgClosed E] in
theorem root_lift (n : ℕ) (z : E) (hz : z^(p^n) = 1) :
    ∃ x, τ x = z ∧ x^(p^n) = 1 := by
  obtain ⟨y,hy⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^n)
  obtain ⟨d,_,hd⟩ := (hy.map_of_injective τ.injective).eq_pow_of_pow_eq_one hz
  exact ⟨y^d, (map_pow τ y d).trans hd,by rw [← pow_mul,mul_comm,pow_mul,hy.pow_eq_one,one_pow]⟩

omit [CharZero E] [IsAlgClosed E] in
theorem cyclotomic (α : D.C ≃+* D.C) (g : GK K)
    (h : ∀ x, α (D.i (τ x)) = D.i (τ (actOn g x)))
    (n : ℕ) (z : E) (hz : z^(p^n) = 1) :
    α (D.i z) = D.i z ^ (PadicInt.toZModPow n (epsilon K p g).val).val := by
  obtain ⟨x,rfl,hx⟩ := root_lift τ n z hz
  have ha : actOn g x = x ^ (PadicInt.toZModPow n (epsilon K p g).val).val :=
    CyclotomicCharacter.spec p ((MulSemiringAction.toRingAut
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (AlgebraicClosure K)) g) x hx
  rw [h,ha,map_pow,map_pow]

end CompletionData

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.HodgeEmbedding
section


/-! # Restriction of embeddings and coverage of the Hodge labels -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K B : Type u} [Field K] [Field B] [NumberField K] [NumberField B] [Algebra K B]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 250000

omit [CharZero E] [IsAlgClosed Ω] in
theorem covers (hj : Function.Bijective j) (φ : K →ₐ[ℚ] Ω) :
    ∃ τ : AlgebraicClosure K →+* E, label j τ = φ := by
  let e := RingEquiv.ofBijective j hj
  let f : K →+* E := e.symm.toRingHom.comp φ.toRingHom
  letI := f.toAlgebra
  let t : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  refine ⟨t.toRingHom,?_⟩
  ext x
  change j (t (algebraMap K _ x)) = φ x
  rw [t.commutes]
  exact e.apply_symm_apply (φ x)

omit [CharZero E] [IsAlgClosed Ω] [IsAlgClosed E] in
theorem label_down (Y : FieldView K B) (τ : AlgebraicClosure B →+* E) :
    label j (τ.comp Y.e.toRingEquiv.toRingHom) = downEmbedding (K:=K) (label j τ) := by
  ext x
  change j (τ (Y.e (algebraMap K _ x))) = j (τ (algebraMap B _ (algebraMap K B x)))
  rw [Y.e.commutes,IsScalarTower.algebraMap_apply K B]

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.PeriodMatrixRestriction
section


/-! # The same Hodge--Tate period matrix works on restriction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K B : Type u} [Field K] [Field B] [NumberField K] [NumberField B] [Algebra K B]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 250000

variable {D : CompletionData κ} {b : ι → ℤ}

omit [CharZero E] [IsAlgClosed E] in
theorem CompletionData.BasisAt.over (Y : FieldView K B) (τ : AlgebraicClosure B →+* E)
    (h : D.BasisAt r (τ.comp Y.e.toRingEquiv.toRingHom) b) :
    D.BasisAt (r.comp Y.emb) τ b := by
  obtain ⟨S,X,hX⟩ := h
  refine ⟨S,X,?_⟩
  intro α hc hz hs
  obtain ⟨he,hb⟩ := hX α hc hz hs
  refine ⟨fun g ↦ he (Y.emb g),?_⟩
  intro g hg
  have ht (x : AlgebraicClosure K) : α (D.i (τ (Y.e x))) =
      D.i (τ (Y.e (actOn (Y.emb g) x))) := by
    rw [Y.compat]
    exact hg _
  have e := hb (Y.emb g) ht
  rw [Y.cyclotomic] at e
  exact e

omit [CharZero E] [IsAlgClosed Ω] [IsAlgClosed E] in
theorem on_extension (Y : FieldView K B) (h : graded κ j r a) :
    graded κ j (r.comp Y.emb) (a ∘ downEmbedding) := by
  obtain ⟨hj,D,hw⟩ := h
  refine ⟨hj,D,?_⟩
  intro τ
  rw [Function.comp_apply,← label_down]
  exact (hw _).over Y τ

def parameters (U : Parameters.{u}) : Parameters.{u} where
  coefficients := U.coefficients
  graded := graded
  cusp := U.cusp

theorem restricts (U : Parameters.{u}) : (parameters U).restricts := by
  intro K B _ _ _ _ _ E Ω ι _ _ _ _ _ _ _ _ p _ κ j r a Y h
  exact on_extension Y h

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.CompletionUniformEquiv
section



/-! # Uniqueness of the completion with its dense coefficient map -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

variable (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
namespace CompletionData

omit [CharZero E] [IsAlgClosed E] in
theorem uniform_change (D' : CompletionData κ) :
    ∃ f : D.C ≃ᵤ D'.C, ∀ z, f (D.i z) = D'.i z := by
  letI := NormedField.induced E D.C D.i D.i.injective
  have ha : Isometry D.i := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    rfl
  have hb : Isometry D'.i := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact D'.compare_norm D (x-y)
  let A : AbstractCompletion E := ⟨D.C,D.i,inferInstance,inferInstance,inferInstance,ha.isUniformInducing,D.dense⟩
  let B : AbstractCompletion E := ⟨D'.C,D'.i,inferInstance,inferInstance,inferInstance,hb.isUniformInducing,D'.dense⟩
  exact ⟨A.compareEquiv B,A.compare_coe B⟩

end CompletionData

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.FinitePeriodBase
section


/-! # A finite set of coefficient constraints for all local restrictions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

variable (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
namespace CompletionData

open scoped Classical
def generators (τ : AlgebraicClosure K →+* E) : Finset E :=
  Finset.univ.image fun i ↦ τ (algebraMap K _ ((Module.finBasis ℚ K) i))

omit [CharZero E] [IsAlgClosed E] in
theorem fixes_base (α : D.C ≃+* D.C) (h : ∀ x ∈ generators τ, α (D.i x) = D.i x) :
    ∀ x : K, α (D.i (τ (algebraMap K _ x))) = D.i (τ (algebraMap K _ x)) := by
  let f₀ := ((D.i.comp τ).comp (algebraMap K (AlgebraicClosure K)))
  haveI : CharZero D.C := ⟨fun x y he ↦ Nat.cast_injective (R := K) (f₀.injective (by rwa [map_natCast,map_natCast]))⟩
  let f := ((D.i.comp τ).comp (algebraMap K (AlgebraicClosure K)))
  have he : (α.toRingHom.comp f).toRatAlgHom.toLinearMap = f.toRatAlgHom.toLinearMap := by
    apply (Module.finBasis ℚ K).ext
    intro i
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  intro x
  exact DFunLike.congr_fun he x

end CompletionData

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end
