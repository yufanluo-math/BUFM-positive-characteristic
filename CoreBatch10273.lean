import CoreBatch10270
import CoreBatch10261
import CoreBatch00752
import CoreBatch00191
import CoreBatch00200
import BUFM.WeakAdmissibility
import CoreBatch00243
import CoreBatch10255


-- Positive.TraceRecoversSupport
section



/-! # Recovering unramified places by identifying the full lattice -/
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

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

variable {L E : Type u} [Field L] [NumberField L] [Algebra L K] [Field E]
    {j : FractionRing V.D →+* E} {Q : FieldView L K} {ρ : GK K →* GL ι E}

open Ordinary OrderedFlag

variable [TopologicalSpace E]

omit [TopologicalSpace E] [NumberField K] [Fact p.Prime] in
theorem scalar_faithful (j : FractionRing V.D →+* E) (g : GK K)
    (h : scalarExtension j r₁ g = 1) : r₁ g = 1 := by
  have he : (j.comp (inc V)).mapMatrix (r₁ g).val =
      (j.comp (inc V)).mapMatrix (1 : GL ι V.D).val :=
    congrArg Units.val (h.trans (map_one (GeneralLinearGroup.map (j.comp (inc V)))).symm)
  apply Units.ext
  ext i l
  apply IsFractionRing.injective V.D (FractionRing V.D)
  apply j.injective
  exact congrArg (fun x : Matrix ι ι E ↦ x i l) he

variable [IsAlgClosed E] [T2Space E] [Nonempty ι]
theorem recover_support (A : Arithmetic.{u}) (Z : Parameter ρ (epsilon K p).ker)
    (hs : Semisimple ρ.range) (hu : FiniteRamification ρ)
    (hr : ∀ n, IsLocallyConstant (modLevel r₁ n)) (hj : AdicMap j)
    (hc : Continuous fun g ↦ (ρ g).val.trace)
    {S : Set (Place K)} (hf : S.Finite)
    (he : ∀ z : Frobenius K, z.v ∉ S →
      (scalarExtension j r₁ z.φ⁻¹).val.trace = (ρ z.φ⁻¹).val.trace) :
    GoodTraces j r₁ ρ := by
  have ht := hj.continuous hr
  have h := dense_equality (A.fields.split K) ht hc hf he
  obtain ⟨_,P,hP⟩ := Z.realize A.fields.endDensity hs (s := scalarExtension j r₁) h
  refine ⟨hr,?_,ht,hc,⟨S,hf,he⟩⟩
  obtain ⟨Q,hQ,hq⟩ := hu
  refine ⟨Q,hQ,fun v hv w hw g hg ↦ scalar_faithful j g ?_⟩
  have he' := (hP g).trans (hq v hv w hw g hg)
  have eq := mul_inv_eq_one.mp he'
  exact mul_left_cancel (eq.trans (mul_one P).symm)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ProjectedGoodPlaces
section



/-! # Normalized traces after a twist at all but finitely many places -/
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

def FibreCounts (b : FractionRing V.D →+* E) (j : E →+* Ω) (i : k →+* Ω)
    (W : GK K →* GL ι V.D) (T : GK K →* GL ι k) : Prop :=
  AtGood fun z : Frobenius K ↦ CommonCounts j i (Primes.norm z.v)
    (scalarExtension b W z.φ⁻¹).val (T z.φ⁻¹).val

def CharValues (b : FractionRing V.D →+* E) (j : E →+* Ω)
    (μ : GK K →* V.Dˣ) (χ : Place K → Ω) : Prop :=
  AtGood fun z : Frobenius K ↦ j (b (inc V (μ z.φ⁻¹).val)) = χ z.v

omit [NumberField K] [Fact p.Prime] in
theorem trace_scalar (b : FractionRing V.D →+* E) (g : GK K) :
    (scalarExtension b (twist W μ) g).val.trace =
      b (inc V (μ g).val) * (scalarExtension b W g).val.trace := by
  let f := b.comp (inc V)
  change (f.mapMatrix ((μ g).val • (W g).val)).trace =
    f (μ g).val * (f.mapMatrix (W g).val).trace
  rw [trace_mapped,trace_mapped,trace_smul,smul_eq_mul,map_mul]

omit [NumberField K] [Fact p.Prime] [CharZero k] in
theorem FibreCounts.compare (h : FibreCounts b j i W T)
    (h₁ : CompatibleAt π ℓ i T) (h₂ : CompatibleAt (π.twisted χ) p j R)
    (hμ : CharValues b j μ χ) :
    AtGood (fun z : Frobenius K ↦ (scalarExtension b (twist W μ) z.φ⁻¹).val.trace =
      (R z.φ⁻¹).val.trace) := by
  obtain ⟨S,hS,hs⟩ := ((AtGood.pair h h₁.good).pair h₂.good).pair hμ
  refine ⟨S,hS,fun z hz ↦ j.injective ?_⟩
  obtain ⟨⟨⟨h₃,h₄⟩,h₅⟩,h₆⟩ := hs z hz
  rw [trace_scalar,map_mul,h₆,h₃.compare,h₄,h₅]
  rfl

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.AuxiliaryCompanion
section


/-! # Identifying integral cohomology by means of an auxiliary prime -/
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

structure AutomorphicAt (π : ParameterData K ι Ω) (p : ℕ) (j : E →+* Ω)
    (R : GK K →* GL ι E) : Prop extends CompatibleAt π p j R where
  semi : Semisimple R.range
  cont : Continuous fun g ↦ (R g).val.trace
  unramified : FiniteRamification R

/-- The cohomology at the auxiliary prime is already identified with
the corresponding automorphic representation. At the target prime no
semisimplicity is assumed on the integral cohomology. -/
inductive Auxiliary (π : ParameterData K ι Ω) (b : FractionRing V.D →+* E)
    (j : E →+* Ω) (W : GK K →* GL ι V.D) : Prop
  | atPrime {k : Type u} [Field k] [CharZero k] (ℓ : ℕ) (i : k →+* Ω)
      (T : GK K →* GL ι k) (z : Frobenius K)
      (hp : Primes.below z.v ≠ p) (hl : Primes.below z.v ≠ ℓ)
      (he : InertiaBlock T z) (hπ : CompatibleAt π ℓ i T)
      (traces : FibreCounts b j i W T)

variable [Nonempty ι]

theorem Auxiliary.identify (A : Arithmetic.{u}) (h : Auxiliary π b j W)
    (a : AutomorphicAt (π.twisted χ) p j R) (hj : AdicMap b)
    (hr : ∀ n, IsLocallyConstant (modLevel W n))
    (hm : IntegralChar μ) (hμ : CharValues b j μ χ) :
    GoodTraces b (twist W μ) R ∧ Semisimple R.range ∧ Nonempty (Parameter R (epsilon K p).ker) := by
  cases h with
  | atPrime ℓ i T z hp hl he hπ ht =>
    obtain ⟨Z⟩ := hπ.auxiliary a.toCompatibleAt hl hp he
    obtain ⟨S,hS,hs⟩ := ht.compare hπ a.toCompatibleAt hμ
    exact ⟨recover_support A Z a.semi a.unramified (scalar_levels hr hm) hj a.cont hS hs,
      a.semi,⟨Z⟩⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TwistedCentralCharacter
section



/-! # Recovering the determinant at unramified places before the Hecke twist -/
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

abbrev valueMap (b : FractionRing V.D →+* E) (j : E →+* Ω) : V.D →+* Ω :=
  j.comp (b.comp (inc V))

omit [NumberField K] [Fact p.Prime] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E] in
theorem value_injective (b : FractionRing V.D →+* E) (j : E →+* Ω) :
    Function.Injective (valueMap b j) :=
  j.injective.comp (b.injective.comp (IsFractionRing.injective _ _))

omit [NumberField K] [Fact p.Prime] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E] in
theorem central_calculation (j : E →+* Ω) {P : GL ι E} (g : GK K)
    (h : P * scalarExtension b (twist W μ) g * P⁻¹ = R g) :
    j (R g).val.det = valueMap b j (μ g).val ^ Fintype.card ι * valueMap b j (W g).val.det := by
  have he : (R g).val.det = (scalarExtension b (twist W μ) g).val.det := by
    rw [← h]
    change (P.val * _ * P.inv).det = _
    rw [det_mul_comm,← Matrix.mul_assoc,P.inv_val,one_mul]
  rw [he]
  let f := b.comp (inc V)
  change j (f.mapMatrix ((μ g).val • (W g).val)).det = _
  rw [← RingHom.map_det,det_smul,map_mul,map_mul,map_pow,map_pow]
  rfl

def IdealValues (ψ : Ideals K →* Ωˣ) (v : Place K) := (ψ (primeIdeal v)).val

omit [Fact p.Prime] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E] in
theorem char_values {S : Set (Place K)} (hs : S.Finite)
    (h : OnPrimes (valueMap b j) ψ μ S) : CharValues b j μ (IdealValues ψ) :=
  ⟨S,hs,fun z hz ↦ congrArg Units.val (h z hz).symm⟩

variable [CharZero Ω]

def CentralFormula (j : E →+* Ω) (R : GK K →* GL ι E)
    (ψ : Ideals K →* Ωˣ) (a : (K →ₐ[ℚ] Ω) → ℤ) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∃ δ : Ideals K →* Ωˣ, InfinityType d a δ ∧
    AtGood fun z : Frobenius K ↦ j (R z.φ⁻¹).val.det =
      IdealValues ψ z.v ^ Fintype.card ι * IdealValues δ z.v

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CentralTypeFromCompanion
section


/-! # Comparison of the central character with the untwisted determinant -/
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

omit [CharZero E] in
theorem CentralFormula.det_type [Nonempty ι] (h : CentralFormula j R ψ a)
    (A : Arithmetic.{u}) (hc : CharValues b j μ (IdealValues ψ))
    (hs : Semisimple R.range) (Z : Parameter R (epsilon K p).ker)
    (hg : GoodTraces b (twist W μ) R) :
    HasType (valueMap b j) (GeneralLinearGroup.det.comp W) a := by
  obtain ⟨S,hS,ht⟩ := hg.match_at_good
  have he := dense_equality (A.fields.split K) hg.integral hg.associated hS ht
  obtain ⟨_,P,hP⟩ := Z.realize A.fields.endDensity hs (s := scalarExtension b (twist W μ)) he
  obtain ⟨d,hd,δ,hδ,hf⟩ := h
  obtain ⟨U,hU,h'⟩ := hf.pair hc
  refine ⟨d,hd,δ,hδ,U,hU,fun z hz ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := h' z hz
  have hm : valueMap b j (μ z.φ⁻¹).val = IdealValues ψ z.v := h₂
  rw [central_calculation j _ (hP _),hm] at h₁
  apply Units.ext
  exact (mul_left_cancel₀ (pow_ne_zero _ (ψ (primeIdeal z.v)).ne_zero) h₁).symm

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.FermatChoice
section




/-! # Selecting the Hecke character before enlarging the coefficient ring -/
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

structure FermatChoice {D : Dwork.Numbers} (e : ι ≃ Dwork.Index D.r) (ζ : K) (ξ : Ω) where
  indices : (K →ₐ[ℚ] Ω) → (ZMod D.m)ˣ
  labelsAt : ∀ φ, φ ζ = ξ ^ (filtrationIndex (indices φ)).val.val
  q : ℕ
  prime : q.Prime
  large : Dwork.Hecke.exponent K < q
  ψ : Ideals K →* Ωˣ
  infinity : InfinityType q (fun φ ↦ shift (indices φ) (labels D e)) ψ

omit [LinearOrder ι] in
theorem choose_fermat [IsAlgClosed Ω] (e : ι ≃ Dwork.Index D.r)
    (hr : RealBase L) (hi : Nonreal K) (hd : finrank L K = 2)
    (hz : IsPrimitiveRoot ζ D.m) (hx : IsPrimitiveRoot ξ D.m) :
    Nonempty (FermatChoice e ζ ξ) := by
  obtain ⟨u,hu⟩ := embedding_filtration hz hx
  have he : ∀ i, labels D e i ≠ 0 := fun i ↦ Dwork.exponent_ne D.odd D.size (e i)
  obtain ⟨q,hq,hl,ψ,hψ⟩ := fermat_character hr hi hd hz hx hu (sum_labels e) he D.odd 1
  rw [one_mul] at hψ
  exact ⟨⟨u,hu,q,hq,hl,ψ,hψ⟩⟩

def FermatChoice.weight (C : FermatChoice e ζ ξ) (φ : K →ₐ[ℚ] Ω) : ℤ :=
  ∑ i, hodgeAt (C.indices φ) (labels D e) i

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SplitPadicRoot
section



/-! # All the cyclotomic labels are defined over the split auxiliary field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Periods Jacquet Primes
namespace AtCoefficient
variable {p m : ℕ} [Fact p.Prime]

theorem split_primitive (hd : m ∣ p-1) : ∃ ζ : ℤ_[p], IsPrimitiveRoot ζ m := by
  let f := (PadicInt.residueField (p := p)).symm.toRingHom
  obtain ⟨χ,hχ,hf⟩ := lift_tame f (MonoidHom.id (ZMod p)ˣ)
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hu : IsPrimitiveRoot (χ x).val (Nat.card (ZMod p)ˣ) := by
    rw [IsPrimitiveRoot.coe_units_iff]
    refine ⟨hχ x,fun n hn ↦ ?_⟩
    rw [← hx]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    apply f.injective
    change f (x^n).val = f 1
    have h := hf (x^n)
    rw [map_pow χ,hn,Units.val_one,map_one] at h
    rw [map_one]
    exact h
  rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card] at hu
  obtain ⟨d,he⟩ := hd
  exact ⟨_,hu.pow (by have := (Fact.out : p.Prime).two_le; omega) (he.trans (mul_comm _ _))⟩

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.LocalFermatLabels
section


/-! # Constancy of the embedding labels at a split coefficient place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Hecke Dwork.Fermat Dwork.Matching Periods Jacquet Primes
namespace AtCoefficient
variable {p m : ℕ} [Fact p.Prime]

variable {E L S : Type u} [Field E] [Field L] [NeZero m]
    {ζ : L} {ξ : E} {κ : ℤ_[p] →+* L} {f : S → L →+* E}
    {χ : S → (ZMod m)ˣ}

theorem split_images (hd : m ∣ p-1) (hk : Function.Injective κ)
    (hz : IsPrimitiveRoot ζ m) {a b : L →+* E} (h : a.comp κ = b.comp κ) : a ζ = b ζ := by
  obtain ⟨η,hη⟩ := split_primitive hd
  obtain ⟨i,_,he⟩ := (hη.map_of_injective hk).eq_pow_of_pow_eq_one hz.pow_eq_one
  rw [← he,map_pow,map_pow]
  exact congrArg (fun F : ℤ_[p] →+* E ↦ F η ^ i) h

theorem local_indices (hd : m ∣ p-1) (hk : Function.Injective κ)
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (h : ∀ s t, (f s).comp κ = (f t).comp κ)
    (hχ : ∀ s, f s ζ = ξ ^ (filtrationIndex (χ s)).val.val) (s t : S) : χ s = χ t := by
  apply filtrationIndex_injective
  apply Units.ext
  apply ZMod.val_injective
  exact hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((hχ s).symm.trans ((split_images hd hk hz (h s t)).trans (hχ t)))

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.FermatSlopes
section



/-! # Newton slopes after locally normalizing the Fermat lines -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Periods Jacquet Primes
namespace AtCoefficient
variable {p m : ℕ} [Fact p.Prime]

variable {E L S : Type u} [Field E] [Field L] [NeZero m]
    {ζ : L} {ξ : E} {κ : ℤ_[p] →+* L} {f : S → L →+* E}
    {χ : S → (ZMod m)ˣ}

variable {ι : Type u} [Fintype ι] {s : ι → ZMod m} {q : ℕ}
    {ν : Slope E q} {α : ι → E}

theorem slope_zpow (ν : Slope E q) (d : ℤ) : ν.val ((q : E)^d) = d := by
  cases d with
  | ofNat n => simpa using ν.power n
  | negSucc n =>
    have h := ν.product ((q:E)^(n+1)) (((q:E)^(n+1))⁻¹)
      (pow_ne_zero _ ν.residue) (inv_ne_zero (pow_ne_zero _ ν.residue))
    rw [mul_inv_cancel₀ (pow_ne_zero _ ν.residue),ν.trivial,ν.power] at h
    rw [zpow_negSucc]
    push_cast at h ⊢
    linarith

def normalization (q : ℕ) (u : (ZMod m)ˣ) (s : ι → ZMod m) (α : ι → E) (i : ι) :=
  α i * (q : E) ^ shift u s

def InOrder (u : (ZMod m)ˣ) (s : ι → ZMod m) (e : ι ≃ Fin (Fintype.card ι)) :=
  ∀ i, hodgeAt u s i + shift u s = (e i).val

def byIndex (e : ι ≃ Fin (Fintype.card ι)) (x : ι → E) (i : ℕ) : E :=
  if h : i < Fintype.card ι then x (e.symm ⟨i,h⟩) else 0

theorem ordered_slopes {u : (ZMod m)ˣ} {e : ι ≃ Fin (Fintype.card ι)}
    (h : InOrder u s e) (hn : ∀ i, α i ≠ 0) (hν : ∀ i, ν.val (α i) = hodgeAt u s i) :
    Split (Fintype.card ι) ν (byIndex e (normalization q u s α)) := by
  intro i hi
  rw [byIndex,dif_pos hi,normalization]
  refine ⟨mul_ne_zero (hn _) (zpow_ne_zero _ ν.residue),?_⟩
  rw [ν.product _ _ (hn _) (zpow_ne_zero _ ν.residue),hν,slope_zpow,← Int.cast_add,h,
    Equiv.apply_symm_apply,Int.cast_natCast]

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.CrystalSubspaces
section


/-! # Crystalline flags from the subobject correspondence on the slope spaces -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Periods Jacquet Primes
namespace AtCoefficient
variable {p m : ℕ} [Fact p.Prime]

variable {E L S : Type u} [Field E] [Field L] [NeZero m]
    {ζ : L} {ξ : E} {κ : ℤ_[p] →+* L} {f : S → L →+* E}
    {χ : S → (ZMod m)ˣ}

variable {ι : Type u} [Fintype ι] {s : ι → ZMod m} {q : ℕ}
    {ν : Slope E q} {α : ι → E}

variable [DecidableEq ι] [Fintype S]
    {G : Type u} [Group G] {T : G →* GL ι E} {a : ℕ → E}

/-- We only use the subobject direction of the comparison equivalence.
The matrix is the local representation up to a character twist. -/
structure CrystallineComparison
    (B : S → Filtration E (Fintype.card ι)) (ν : Slope E q) (a : ℕ → E)
    (T : G →* GL ι E) where
  weak : ∀ A, total B A ≤ expected S ν a A
  sub : ∀ A, Eligible B 0 ν a A → Submodule E (ι → E)
  rank : ∀ A hA, finrank E (sub A hA) = A.card
  mono : ∀ A hA D hD, A ⊆ D → sub A hA ≤ sub D hD
  u : G → Eˣ
  stable : ∀ A hA g x, x ∈ sub A hA → (u g).val • ((T g).val *ᵥ x) ∈ sub A hA

structure FullFlag (T : G →* GL ι E) where
  V : ℕ → Submodule E (ι → E)
  rank : ∀ j ≤ Fintype.card ι, finrank E (V j) = j
  mono : ∀ i j, i ≤ j → j ≤ Fintype.card ι → V i ≤ V j
  stable : ∀ j ≤ Fintype.card ι, ∀ g x, x ∈ V j → (T g).val *ᵥ x ∈ V j

theorem CrystallineComparison.flag {B : S → Filtration E (Fintype.card ι)}
    (C : CrystallineComparison B ν a T) (h : Split (Fintype.card ι) ν a) :
    Nonempty (FullFlag T) := by
  have he (j) (hj : j ≤ Fintype.card ι) : Eligible B 0 ν a (indices (Fintype.card ι) j) :=
    h.chain (by rw [zero_mul,mul_zero,smul_zero]) (fun A _ ↦ C.weak A) hj
  let V := fun j ↦ if hj : j ≤ Fintype.card ι then C.sub _ (he j hj) else ⊤
  have hv (j) (hj : j ≤ Fintype.card ι) : V j = C.sub _ (he j hj) := dif_pos hj
  refine ⟨⟨V,?_,?_,?_⟩⟩
  · intro j hj
    rw [hv j hj,C.rank,length_indices hj]
  · intro i j hij hj
    simp only [V,dif_pos hj,dif_pos (hij.trans hj)]
    apply C.mono
    exact fun t ht ↦ in_indices.mpr ((in_indices.mp ht).trans_le hij)
  intro j hj g x hx
  simp only [V,dif_pos hj] at hx ⊢
  exact (Submodule.smul_mem_iff _ (C.u g).ne_zero).mp (C.stable _ _ g x hx)

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.CrystallineFermat
section


/-! # Ordinarity at a possibly ramified auxiliary prime with split cyclotomic coefficients -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Hecke Dwork.Fermat Dwork.Matching Periods Jacquet Primes
namespace AtCoefficient
variable {p m : ℕ} [Fact p.Prime]

variable {E L S : Type u} [Field E] [Field L] [NeZero m]
    {ζ : L} {ξ : E} {κ : ℤ_[p] →+* L} {f : S → L →+* E}
    {χ : S → (ZMod m)ˣ}

variable {ι : Type u} [Fintype ι] {s : ι → ZMod m} {q : ℕ}
    {ν : Slope E q} {α : ι → E}

variable [DecidableEq ι] [Fintype S]
    {G : Type u} [Group G] {T : G →* GL ι E} {a : ℕ → E}

variable {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}

/-- Crystalline comparison at a parameter reducing to the Fermat point.
The last field uses the constant special fibre and the subobjects of the
filtered Frobenius module, after a common local Tate twist. -/
structure FermatCrystal (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
    (T : G →* GL ι E) where
  L : Type u
  [field : Field L]
  S : Type u
  [fin : Fintype S]
  base : S
  κ : ℤ_[p] →+* L
  inj : Function.Injective κ
  f : S → L →+* E
  over : ∀ s t, (f s).comp κ = (f t).comp κ
  ζ : L
  ξ : E
  hz : IsPrimitiveRoot ζ D.m
  hx : IsPrimitiveRoot ξ D.m
  χ : S → (ZMod D.m)ˣ
  indices : ∀ s, f s ζ = ξ ^ (filtrationIndex (χ s)).val.val
  q : ℕ
  ν : Slope E q
  α : ι → E
  nonzero : ∀ i, α i ≠ 0
  lines : ∀ i, ν.val (α i) = hodgeAt (χ base) (labels D e) i
  crystal : ∀ (d : ι ≃ Fin (Fintype.card ι)), (∀ s, InOrder (χ s) (labels D e) d) →
    ∃ B : S → Filtration E (Fintype.card ι),
      Nonempty (CrystallineComparison B ν (byIndex d (normalization q (χ base) (labels D e) α)) T)

attribute [instance] FermatCrystal.field FermatCrystal.fin

theorem FermatCrystal.flag (h : FermatCrystal p e T) (hd : D.m ∣ p-1) :
    Nonempty (FullFlag T) := by
  have hi : Function.Injective (labels D e) := (Dwork.exponent_inj D.odd D.size).comp e.injective
  obtain ⟨d,h₀⟩ := normalized_interval (h.χ h.base) (sum_labels e) hi D.odd
  have hs (s : h.S) : InOrder (h.χ s) (labels D e) d := by
    rw [local_indices hd h.inj h.hz h.hx h.over h.indices s h.base]
    exact h₀
  obtain ⟨B,⟨C⟩⟩ := h.crystal d hs
  exact C.flag (ordered_slopes (hs _) h.nonzero h.lines)

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.CyclotomicReduction
section



/-! # The full residual representation at the auxiliary coefficient prime -/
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

def CyclotomicSimple (p : ℕ) [Fact p.Prime] (T : GK K → GL ι k) :=
  ∀ (B : Type u) [Field B] (b : k →+* B), SimpleAt b (T ∘ (epsBar K p).ker.subtype)

abbrev latticeBar (W : GK K →* GL ι V.D) (g : GK K) :=
  GeneralLinearGroup.map (residue V.D) (W g)

omit [NumberField K] in
theorem CyclotomicSimple.extend (h : CyclotomicSimple p T)
    (f : k →+* ResidueField V.D) (he : ∀ g, latticeBar W g = GeneralLinearGroup.map f (T g)) :
    CyclotomicSimple p (latticeBar W) := by
  intro B _ b S hS
  apply h B (b.comp f) S
  intro g x hx
  have ht := hS g x hx
  simp only [Function.comp_apply,he] at ht
  exact ht

omit [NumberField K] in
theorem CyclotomicSimple.full (h : CyclotomicSimple p T)
    (B : Type u) [Field B] (b : k →+* B) : SimpleAt b T := by
  intro S hs
  apply h B b S
  exact fun g ↦ hs g.val

end AuxiliaryPrime

end BUFM.PositiveBG

end
end


-- Positive.AuxiliaryPolarization
section



/-! # The polarization at the auxiliary prime of the odd-rank Dwork piece -/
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

def TatePairing (Q : FieldView H K) (κ : ℤ_[p] →+* V.D) (W : GK K →* GL ι V.D) (d : ℤ) :=
  ∀ (φ : H →+* ℂ) (x : GK H), RealLift φ x →
    ∃ (σ : GK K →* GK K) (J : GL ι V.D), (∀ g, Q.emb (σ g) * x = x * Q.emb g) ∧
      J.valᵀ = J.val ∧ Equation σ W J (cyclicPower K κ d)

def OddTate (H : Type u) [Field H] (κ : ℤ_[p] →+* V.D) (d : ℤ) : Prop :=
  ∀ (φ : H →+* ℂ) (x : GK H), RealLift φ x → cyclicPower H κ d x = -1

theorem odd_power (D : Dwork.Numbers) (κ : ℤ_[p] →+* V.D) : OddTate H κ ((D.m : ℤ)-2) := by
  intro φ x hx
  obtain ⟨d,hd⟩ := D.odd
  have he : (D.m : ℤ)-2 = ((2*d : ℕ):ℤ)-1 := by omega
  rw [he]
  exact cyclic_power_sign κ (even_two_mul _) hx

def LocalFlag (j : FractionRing V.D →+* E) (W : GK K →* GL ι V.D) :=
  ∀ v : atPrime K p, ∀ w, Above w v.val →
    Nonempty (FullFlag ((scalarExtension j W).comp (decomp w).subtype))

def Crystals (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r) (r : GK K →* GL ι E) :=
  ∀ v : atPrime K p, ∀ w, Above w v.val →
    Nonempty (FermatCrystal p e (r.comp (decomp w).subtype))

omit [NumberField K] in
theorem Crystals.flags (h : Crystals p e (scalarExtension j W)) (hd : D.m ∣ p-1) :
    LocalFlag j W := by
  intro v w hw
  obtain ⟨B⟩ := h v w hw
  exact B.flag hd

end AuxiliaryPrime

end BUFM.PositiveBG

end
end


-- Positive.FermatCompanion
section


/-! # Changing the coefficient prime on the CM field with the prescribed infinity type -/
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

structure FermatCompanion (C : FermatChoice e ζ ξ) (b : FractionRing V.D →+* E)
    (W : GK K →* GL ι V.D) (μ : GK K →* V.Dˣ) (R : GK K →* GL ι E) where
  j : E →+* Ω
  π : ParameterData K ι Ω
  adic : AdicMap b
  levels : ∀ n, IsLocallyConstant (modLevel W n)
  aux : Auxiliary π b j W
  auto : AutomorphicAt (π.twisted (IdealValues C.ψ)) p j R
  central : CentralFormula j R C.ψ C.weight
  integral : IntegralChar μ
  good : ∃ S : Set (Place K), S.Finite ∧ OnPrimes (valueMap b j) C.ψ μ S

theorem FermatCompanion.identify [IsAlgClosed Ω] (h : FermatCompanion C b W μ R)
    (A : Arithmetic.{u}) (κ : ℤ_[p] →+* V.D)
    (hr : RealBase L) (hi : Nonreal K) (hd : finrank L K = 2) :
    ∃ X : Dwork.Hecke.Frobenius K (GK K) V.D Ω, X.f = valueMap b h.j ∧
      Label X (GeneralLinearGroup.det.comp W) C.weight ∧
      Label X μ (fun φ ↦ shift (C.indices φ) (labels D e)) ∧
      Label X (cyclicPower K κ (-1)) (fun _ ↦ -1) ∧
      GoodTraces b (twist W μ) R ∧ Semisimple R.range ∧ Nonempty (Parameter R (epsilon K p).ker) := by
  letI : Nonempty ι := ⟨e.symm (Sum.inl 0)⟩
  obtain ⟨S,hS,hs⟩ := h.good
  have hμ := char_values hS hs
  obtain ⟨hg,ha,⟨Z⟩⟩ := h.aux.identify A h.auto h.adic h.levels h.integral hμ
  have hdet := h.central.det_type A hμ ha Z hg
  have ht : HasType (valueMap b h.j) μ (fun φ ↦ shift (C.indices φ) (labels D e)) :=
    ⟨C.q,C.prime.ne_zero,C.ψ,C.infinity,h.good⟩
  obtain ⟨σ,hσ⟩ := cm_involution hr hi hd
  obtain ⟨X,hX,h₁,h₂,h₃⟩ := common_type σ (A.fields.split K) hσ hi (value_injective b h.j) κ hdet ht
  exact ⟨X,hX,h₁,h₂,h₃,hg,ha,⟨Z⟩⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PotentialAtAuxiliary
section


/-! # The precise potential automorphy input used at the auxiliary prime -/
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

/-- The interpretation of the two predicates is external. The first
specifies an algebraic closure of the coefficient field, the adic
embedding of the integral ring, and a crystalline representation above
p with distinct labelled Hodge--Tate weights. The second specifies
automorphy of the polarized pair with multiplier epsilon to the power
-d, with respect to a compatible choice of complex embedding. -/
structure CoefficientTheory.{a} where
  regularCrystal : ∀ {p : ℕ} [Fact p.Prime] {K E : Type a} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E] {V : Curves.Valuation.{a} p} [CharZero V.D]
    {ι : Type a} [Fintype ι] [LinearOrder ι],
    (ℤ_[p] →+* V.D) → (FractionRing V.D →+* E) → (GK K →* GL ι V.D) → Prop
  automorphic : ∀ {p : ℕ} [Fact p.Prime] {K E : Type a} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E] {V : Curves.Valuation.{a} p} [CharZero V.D]
    {ι : Type a} [Fintype ι] [LinearOrder ι],
    (ℤ_[p] →+* V.D) → (FractionRing V.D →+* E) → (GK K →* GL ι V.D) → ℤ → Prop

variable [CharZero V.D] [CharZero E] [IsAlgClosed E]
    {Λ : CoefficientTheory.{u}} {C : AlgebraicField K}

structure EligibleSystem (Λ : CoefficientTheory.{u}) (Q : FieldView H K)
    (κ : ℤ_[p] →+* V.D) (j : FractionRing V.D →+* E)
    (W : GK K →* GL ι V.D) (d : ℤ) : Prop where
  real : RealBase H
  nonreal : Nonreal K
  degree : Module.finrank H K = 2
  oddPrime : 2 < p
  large : 2*(Fintype.card ι + 1) ≤ p
  pos : 0 < Fintype.card ι
  root : ∀ ζ : K, ¬ IsPrimitiveRoot ζ p
  simple : CyclotomicSimple p (latticeBar W)
  regular : Λ.regularCrystal κ j W
  levels : ∀ n, IsLocallyConstant (modLevel W n)
  finite : FiniteRamification W
  odd : OddTate H κ d
  pairing : TatePairing Q κ W d
  flag : LocalFlag j W

inductive AutomorphicExtension (Λ : CoefficientTheory.{u}) (Q : FieldView H K)
    (κ : ℤ_[p] →+* V.D) (j : FractionRing V.D →+* E)
    (W : GK K →* GL ι V.D) (d : ℤ) (C : AlgebraicField K) : Prop
  | extend {A B : Type u} [Field A] [NumberField A] [Field B] [NumberField B]
      [Algebra H A] [Algebra K B] [Algebra A B]
      (V₂ : FieldView H A) (Z₂ : FieldView K B) (Q₂ : FieldView A B)
      (hr : RealBase A) (hd : Module.finrank A B = 2)
      (hq : ∀ y, Q.emb (Z₂.emb y) = V₂.emb (Q₂.emb y))
      (hz : Z₂.subfield.fieldRange ⊓ C = ⊥)
      (ha : Λ.automorphic κ j (W.comp Z₂.emb) d)

/-- Single-representation CM case with equal initial fields,
using the stronger rank bound and Lemma 1.4.3(1) of BLGGT. -/
def PotentialTheorem (Λ : CoefficientTheory.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H E : Type u} [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra H K] [Field E] [CharZero E] [IsAlgClosed E]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
    {W : GK K →* GL ι V.D} {d : ℤ}, EligibleSystem Λ Q κ j W d →
    ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
      AutomorphicExtension Λ Q κ j W d C

end AuxiliaryPrime

end BUFM.PositiveBG

end
end
