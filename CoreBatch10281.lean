import CoreBatch10270
import CoreBatch10276
import CoreBatch00302
import CoreBatch10273
import CoreBatch00754
import CoreBatch00753
import CoreBatch00752
import CoreBatch00282
import CoreBatch10261
import CoreBatch00737
import CoreBatch00202


-- Positive.TransportParameterMatrices
section



/-! # Changing the coefficient field of a finite parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes Dwork.Hecke
    Specialization AuxiliaryPrime Completions
namespace SinglePlace
variable {K H C E Ω ι : Type u} [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra H K] [Field C] [Field E] [Field Ω] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {T : GK K →* GL ι E} {z : Frobenius K}
    {π : ParameterData K ι C} {i : E →+* C} {j : E →+* Ω}
    {N : Matrix ι ι C} {M : Module.End E (ι → E)}
    (f : C ≃+* Ω)
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 3800000

def ParameterData.move (π : ParameterData K ι C) (f : C ≃+* Ω) : ParameterData K ι Ω where
  value v := f (π.value v)
  N v := f.toRingHom.mapMatrix (π.N v)

omit [NumberField K] [Fact p.Prime] in
theorem ParameterData.regular (h : RegularAt (π.move f) p) : RegularAt π p := by
  intro v hv
  obtain ⟨ha,hb⟩ := h v hv
  let φ := f.toRingHom.mapMatrix (m := ι)
  have hf : Function.Injective φ := Matrix.map_injective f.injective
  constructor
  · exact hf (by rw [map_pow,map_zero];exact ha)
  intro n hn he
  apply hb n hn
  change (φ (π.N v))^n = 0
  rw [← map_pow,he,map_zero]

theorem MonodromyAt.move (h : MonodromyAt i M N) (e : ∀ x, f (i x) = j x) :
    MonodromyAt j M (f.toRingHom.mapMatrix N) := by
  obtain ⟨a,B,hB⟩ := h
  refine ⟨Units.map f.toMonoidHom a,GeneralLinearGroup.map f.toRingHom B,?_⟩
  have he := congrArg f.toRingHom.mapMatrix hB
  rw [map_mul,map_mul] at he
  have hw (A : Matrix ι ι E) : f.toRingHom.mapMatrix (i.mapMatrix A) = j.mapMatrix A := by
    ext r s
    exact e _
  have hs : f.toRingHom.mapMatrix (a.val • N) =
      (Units.map f.toMonoidHom a).val • f.toRingHom.mapMatrix N := by
    ext r s
    exact map_mul f _ _
  rw [hw,hs] at he
  exact he

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.PeriodCoefficientTheory
section




/-! # Regularity and crystallinity in the potential automorphy theorem -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Crystalline
variable {G R O ι V : Type u} [Group G] [CommRing R] [CommRing O] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {P : Matrix V V O}
open Dwork.DualPair.Integral
open scoped Classical
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 325000

open Primes SinglePlace OrderedFlag Ordinary AuxiliaryPrime

/-- One coefficient extension of the crystalline period ring for each
decomposition group and each coefficient ring. -/
structure Rings.{a} where
  atPlace : ∀ {p : ℕ} [Fact p.Prime] {K : Type a} [Field K] [NumberField K]
    {V : Curves.Valuation.{a} p} [CharZero V.D],
    (ℤ_[p] →+* V.D) → (v : atPrime K p) → (w : RootIdeal K) → Above w v.val →
      RingData (decomp w) V.D

def AllPlaces (B : Rings.{u}) {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
    {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D)
    (r : GK K → Matrix ι ι V.D) : Prop :=
  ∀ (v : atPrime K p) (w : RootIdeal K) (hw : Above w v.val),
    (B.atPlace κ v w hw).trivializes (fun g ↦ r g.val)

def Regular {p : ℕ} [Fact p.Prime] {K E ι : Type u} [Field K] [NumberField K]
    [Field E] [CharZero E] [Fintype ι] [LinearOrder ι]
    (i : ℤ_[p] →+* E) (r : GK K →* GL ι E) :=
  ∃ b : (K →ₐ[ℚ] E) → ι → ℤ, Hodge.graded i (RingHom.id E) r b ∧ ∀ φ, Function.Injective (b φ)

structure Automorphy.{a} where
  automorphic : ∀ {p : ℕ} [Fact p.Prime] {K E : Type a} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E] {V : Curves.Valuation.{a} p} [CharZero V.D]
    {ι : Type a} [Fintype ι] [LinearOrder ι],
    (ℤ_[p] →+* V.D) → (FractionRing V.D →+* E) → (GK K →* GL ι V.D) → ℤ → Prop

def theory (B : Rings.{u}) (A : Automorphy.{u}) : CoefficientTheory.{u} where
  regularCrystal κ j W :=
    AllPlaces B κ (fun g ↦ (W g).val) ∧ Regular (j.comp ((inc _).comp κ)) (scalarExtension j W)
  automorphic := A.automorphic

end Crystalline
end BUFM.PositiveBG

end
end


-- Positive.ScalarEnlargement
section


/-! # Preservation of congruences and residue matrices under enlargement -/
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

variable {R S k : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Field k] (f : R →+* S) [IsLocalHom f] {X : GL ι R} {Y : GL ι k}
    {r : GK K →* GL ι R} {σ : GK K →* GK K} {ν : GK K →* Rˣ}
    {i : k →+* ResidueField R}

namespace MoveLattice

theorem truncation {x y : R} {n : ℕ} (h : truncate R n x = truncate R n y) :
    truncate S n (f x) = truncate S n (f y) := by
  have hm : Ideal.map f (maximalIdeal R) ≤ maximalIdeal S := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    rw [Ideal.mem_comap,← residue_eq_zero_iff,← ResidueField.map_residue,
      (residue_eq_zero_iff z).mpr hz,map_zero]
  have ha := Ideal.mem_map_of_mem f (Ideal.Quotient.eq.mp h)
  rw [Ideal.map_pow,map_sub] at ha
  exact Ideal.Quotient.eq.mpr (Ideal.pow_right_mono hm _ ha)

omit [IsLocalHom f] in
abbrev rep (f : R →+* S) (r : GK K →* GL ι R) := (GeneralLinearGroup.map f).comp r

theorem reduction (h : GeneralLinearGroup.map (residue R) X = GeneralLinearGroup.map i Y) :
    GeneralLinearGroup.map (residue S) (GeneralLinearGroup.map f X) =
      GeneralLinearGroup.map ((ResidueField.map f).comp i) Y := by
  apply Units.ext
  ext a b
  rw [GeneralLinearGroup.map_apply,GeneralLinearGroup.map_apply,← ResidueField.map_residue]
  exact congrArg (ResidueField.map f) (congrArg (fun Z ↦ Z.val a b) h)

end MoveLattice

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.EnlargedPairing
section


/-! # Transport of the dyadic pairing and its coefficient systems -/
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

variable {p : ℕ} {V V' : Curves.Valuation.{u} p} {E L : Type u} [Field E] [Field L]
    {r : GK K →* GL ι V.D} {σ : GK K →* GK K} {ν : GK K →* V.Dˣ}
    {X : GL ι V.D} {T : GK K →* GL ι L}
    {i : L →+* Ω} {j : E →+* Ω}
    {b₀ : FractionRing V.D →+* E} {b₁ : FractionRing V'.D →+* E}
    (f : V.D →+* V'.D)

namespace MoveLattice

omit [NumberField K] in
theorem levels [IsLocalHom f] (h : ∀ n, IsLocallyConstant (modLevel r n)) :
    ∀ n, IsLocallyConstant (modLevel (rep f r) n) := by
  intro n
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(h n).eventually_eq g] with y hy
  ext a b
  exact truncation f (congrArg (fun M ↦ M a b) hy)

theorem symmetric (h : X.valᵀ = X.val) :
    (GeneralLinearGroup.map f X).valᵀ = (GeneralLinearGroup.map f X).val :=
  congrArg f.mapMatrix h

omit [NumberField K] in
theorem pairing (h : Equation σ r X ν) :
    Equation σ (rep f r) (GeneralLinearGroup.map f X) ((Units.map f.toMonoidHom).comp ν) := by
  intro g
  have ha := congrArg f.mapMatrix (h g)
  have hs : f.mapMatrix ((ν g).val • X.val) = f (ν g).val • f.mapMatrix X.val :=
    Matrix.map_smul' f _ _ (map_mul f)
  rw [map_mul,map_mul,hs] at ha
  exact ha

omit [NumberField K] in
theorem realization (hf : ∀ x, b₁ (inc V' (f x)) = b₀ (inc V x)) :
    scalarExtension b₁ (rep f r) = scalarExtension b₀ r := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  ext a b
  exact hf _

omit [NumberField K] [CharZero Ω] in
theorem counts (hf : ∀ x, b₁ (inc V' (f x)) = b₀ (inc V x))
    (h : FibreCounts b₀ j i r T) : FibreCounts b₁ j i (rep f r) T := by
  unfold FibreCounts
  rw [realization f hf]
  exact h

end MoveLattice

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.IntegralAvatar
section


/-! # Adjoining the values of the adic avatar of an algebraic Hecke character -/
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

variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E L k : Type u} [Field E] [CharZero E] [IsAlgClosed E]
    [TopologicalSpace E] [T2Space E] [Field L] [CharZero L] [Field k] [IsAlgClosed Ω]
    {b₀ : FractionRing V.D →+* E} {κ : ℤ_[p] →+* V.D} {j : E →+* Ω} {i : L →+* Ω}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}} {A₀ : Spectra.{u}}
    {r : GK K →* GL ι V.D} {σ : GK K →* GK K} {ν : GK K →* V.Dˣ}
    {X : GL ι V.D} {T : GK K →* GL ι L} {π : ParameterData K ι Ω}
    {t : GK K → GL ι k} {J : GL ι k} {ℓ : ℕ}

/-- A common finite extension of the coefficient ring and a character
over this extension with the geometric Frobenius normalization. -/
structure Avatar (b₀ : FractionRing V.D →+* E) (j : E →+* Ω)
    (ψ : Ideals K →* Ωˣ) where
  B : Curves.Valuation.{u} p
  [characteristic : CharZero B.D]
  f : V.D →+* B.D
  [localMap : IsLocalHom f]
  b₁ : FractionRing B.D →+* E
  commute : ∀ x, b₁ (inc B (f x)) = b₀ (inc V x)
  adic : AdicMap b₁
  μ : GK K →* B.Dˣ
  integral : IntegralChar μ
  good : ∃ S : Set (Place K), S.Finite ∧ OnPrimes (valueMap b₁ j) ψ μ S

attribute [instance] Avatar.characteristic Avatar.localMap

def Parameters.characters (U : Parameters.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K E Ω : Type u} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {b₀ : FractionRing V.D →+* E} {j : E →+* Ω}
    {q : ℕ} {b : (K →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals K →* Ωˣ},
    U.coefficients (b₀.comp ((inc V).comp κ)) j → AdicMap b₀ →
    q ≠ 0 → InfinityType q b ψ → Nonempty (Avatar b₀ j ψ)

omit [CharZero Ω] [CharZero V.D] [CharZero E] [IsAlgClosed E] [T2Space E] [IsAlgClosed Ω] in
theorem Avatar.embeddings (A : Avatar b₀ j ψ) :
    A.b₁.comp ((inc A.B).comp (A.f.comp κ)) = b₀.comp ((inc V).comp κ) := by
  ext x
  exact A.commute _

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.IntegralProjection
section


/-! # Integral projectors and simultaneous good-reduction counts -/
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

variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E L k : Type u} [Field E] [CharZero E] [IsAlgClosed E]
    [TopologicalSpace E] [T2Space E] [Field L] [CharZero L] [Field k] [IsAlgClosed Ω]
    {b₀ : FractionRing V.D →+* E} {κ : ℤ_[p] →+* V.D} {j : E →+* Ω} {i : L →+* Ω}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}} {A₀ : Spectra.{u}}
    {r : GK K →* GL ι V.D} {σ : GK K →* GK K} {ν : GK K →* V.Dˣ}
    {X : GL ι V.D} {T : GK K →* GL ι L} {π : ParameterData K ι Ω}
    {t : GK K → GL ι k} {J : GL ι k} {ℓ : ℕ}

/-- Information at the two coefficient primes before any use of
automorphy or an algebraic character. The comparison is via the
point counts on the full hypersurface. -/
structure IntegralProjection (p : ℕ) [Fact p.Prime] (U : Parameters.{u})
    (i : L →+* Ω) (T : GK K →* GL ι L) (σ : GK K →* GK K)
    (t : GK K → GL ι k) (J : GL ι k) where
  V : Curves.Valuation.{u} p
  [characteristic : CharZero V.D]
  E : Type u
  [field : Field E]
  [zero : CharZero E]
  [closed : IsAlgClosed E]
  [space : TopologicalSpace E]
  [sep : T2Space E]
  κ : ℤ_[p] →+* V.D
  b : FractionRing V.D →+* E
  j : E →+* Ω
  adic : AdicMap b
  coefficients : U.coefficients (b.comp ((inc V).comp κ)) j
  f : k →+* ResidueField V.D
  r : GK K →* GL ι V.D
  P : GL ι V.D
  ν : GK K →* V.Dˣ
  levels : ∀ n, IsLocallyConstant (modLevel r n)
  reduced : ∀ g, GeneralLinearGroup.map (residue V.D) (r g) = GeneralLinearGroup.map f (t g)
  matrix : GeneralLinearGroup.map (residue V.D) P = GeneralLinearGroup.map f J
  symmetric : P.valᵀ = P.val
  equation : Equation σ r P ν
  counts : FibreCounts b j i r T

attribute [instance] IntegralProjection.field IntegralProjection.zero IntegralProjection.closed
  IntegralProjection.space IntegralProjection.sep IntegralProjection.characteristic

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ProjectionPacket
section


/-! # Producing the normalized companion after enlarging the dyadic lattice -/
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

variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E L k : Type u} [Field E] [CharZero E] [IsAlgClosed E]
    [TopologicalSpace E] [T2Space E] [Field L] [CharZero L] [Field k] [IsAlgClosed Ω]
    {b₀ : FractionRing V.D →+* E} {κ : ℤ_[p] →+* V.D} {j : E →+* Ω} {i : L →+* Ω}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}} {A₀ : Spectra.{u}}
    {r : GK K →* GL ι V.D} {σ : GK K →* GK K} {ν : GK K →* V.Dˣ}
    {X : GL ι V.D} {T : GK K →* GL ι L} {π : ParameterData K ι Ω}
    {t : GK K → GL ι k} {J : GL ι k} {ℓ : ℕ}

open MoveLattice

omit [CharZero L] in
theorem IntegralProjection.packet (h : ParameterLaws U Λ A₀)
    (P : IntegralProjection p U i T σ t J)
    (C : FermatChoice e ζ ξ) (A : Avatar P.b P.j C.ψ)
    (hc : U.cusp Q π (fermatWeights e C.indices)) (hl : CompatibleAt π ℓ i T) :
    ∃ (R : GK K →* GL ι P.E)
      (B : FermatComparison C A.b₁ (rep A.f P.r) A.μ R ℓ T),
      RegularAt (B.π.twisted (IdealValues C.ψ)) p →
      A₀.polarized.attached Q (A.b₁.comp ((inc A.B).comp (A.f.comp P.κ))) R := by
  have ha := h.change hc C.prime.ne_zero C.infinity
  obtain ⟨R,hR,hdet,ht⟩ :=
    h.galois P.coefficients ha (zero_of_fermat e C.indices)
  refine ⟨R,⟨P.j,π,A.adic,MoveLattice.levels A.f P.levels,i,hl,
    MoveLattice.counts A.f A.commute P.counts,
    hR,CentralAt.fermat C hdet,A.integral,A.good⟩,?_⟩
  rw [A.embeddings]
  exact ht

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PairedProjectors
section


/-! # Two coefficient realizations before the potential automorphy theorem -/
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

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ}
    [CharZero V.D] {κ : ℤ_[ℓ] →+* V.D}
    {E k : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field k]
    {j : FractionRing V.D →+* E} {r : GK K →* GL ι V.D}
    {x : GK H} {t : GK K → GL ι k} {J : GL ι k}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}} {A₀ : Spectra.{u}}

/-- The weights of the auxiliary realization and the two projected
trace calculations are made with the same embedding of the cyclotomic
field. The dyadic integral realization includes the pairing at x. -/
inductive PairedProjectors (p : ℕ) [Fact p.Prime] (U : Parameters.{u}) (Q : FieldView H K)
    (x : GK H) (t : GK K → GL ι k) (J : GL ι k)
    (e : ι ≃ Dwork.Index D.r) (ζ : K) (κ : ℤ_[ℓ] →+* V.D)
    (j : FractionRing V.D →+* E) (r : GK K →* GL ι V.D) : Prop
  | pair {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (i : E →+* Ω)
    (ξ : Ω) (hξ : IsPrimitiveRoot ξ D.m) (z : (K →ₐ[ℚ] Ω) → (ZMod D.m)ˣ)
    (hz : ∀ φ, φ ζ = ξ ^ (filtrationIndex (z φ)).val.val)
    (weights : U.graded (j.comp ((inc V).comp κ)) i (scalarExtension j r) (fermatWeights e z))
    (realization : ∀ σ : GK K →* GK K, (∀ g, Q.emb (σ g) * x = x * Q.emb g) →
      Nonempty (IntegralProjection p U i (scalarExtension j r) σ t J))

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SmoothPencil
section



/-! # Geometric realizations over the two coefficient fields on a smooth fibre -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open SingleBlock Primes Dwork.Matching Ordinary OrderedFlag AtCoefficient CutAt
  Reduction.Avoidance Specialization AuxiliaryPrime Completions SinglePlace
open scoped Classical
variable {ι k k₁ : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field k₁]
    {K H : Type u} [Field H] [NumberField H] [Field K] [NumberField K] [Algebra H K]
    {D : Dwork.Numbers} {Δ : Type u} [Group Δ] {u₁ u₂ : Δ}

/-- A cohomological statement at an individual parameter. No
automorphy or matching is assumed at a point of this pencil. -/
inductive SmoothPencil (Λ : CoefficientTheory.{u}) (U : Parameters.{u})
    (Q : FieldView H K) (x : GK H) (t : GK H → GL ι k)
    (e : ι ≃ Dwork.Index D.r) (ζ : K) (ℓ : ℕ) [Fact ℓ.Prime] (t₁ : GK K → GL ι k₁)
    (G : Dwork.GeometricFibre D ι k₁ u₁ u₂) (parameter : K) : Prop
  | fibre {V : Curves.Valuation.{u} ℓ} [CharZero V.D] {E : Type u} [Field E]
    [CharZero E] [IsAlgClosed E] (κ : ℤ_[ℓ] →+* V.D) (j : FractionRing V.D →+* E)
    (r : GK K →* GL ι V.D)
    (aux : letI := matrixOrder ι
      Cohomology Λ Q e t₁ κ j r)
    (infinity : letI := matrixOrder ι
      Boundary G ℓ parameter (scalarExtension j r))
    (fibres : ∀ {A B : Type u} [Field A] [NumberField A] [Field B] [NumberField B]
      [Algebra H A] [Algebra K B] [Algebra A B]
      (V₂ : FieldView H A) (Z₂ : FieldView K B) (Q₂ : FieldView A B),
      RealBase A → finrank A B = 2 → (∀ y, Q.emb (Z₂.emb y) = V₂.emb (Q₂.emb y)) →
      ∀ (y : GK A) (φ : A →+* ℂ), RealLift φ y → V₂.emb y = x →
        letI := matrixOrder ι
        PairedProjectors 2 U Q₂ y (fun v ↦ t (Q.emb (Z₂.emb v))) (t x) e
          (algebraMap K B ζ) κ j (r.comp Z₂.emb))

end BUFM.PositiveBG

end
end


-- Positive.PencilSections
section




/-! # Specialization of a pair of local systems along the fixed paths -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Dwork Dwork.Matching Primes Specialization SinglePlace AuxiliaryPrime Completions
variable {ι k k₁ : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field k₁]
    {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N] [Algebra L N]
    {Q : FieldView L N} {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L}
    {D : Numbers} {e : ι ≃ Index D.r} {P : LinePaths pr D.m}
    {σ : GK L →* ℤ} {ζ : N} {ℓ : ℕ} [Fact ℓ.Prime]
    {M : System (σ.comp pr) ι k} {R : System (σ.comp pr) ι k₁}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}

def OnSections (Λ : CoefficientTheory.{u}) (U : Parameters.{u})
    (Q : FieldView L N) (P : LinePaths pr D.m) (e : ι ≃ Index D.r)
    (ζ : N) (ℓ : ℕ) [Fact ℓ.Prime] (M : System (σ.comp pr) ι k)
    (R : System (σ.comp pr) ι k₁) (J : Comparison.Punctures D pr M R) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 → (∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y)) →
    ∀ (t : H) (ht : t ^ D.m ≠ 1), (∀ v : Place H, Primes.below v = ℓ → Small v t 1) →
    ∀ (x : GK H) (φ : H →+* ℂ), RealLift φ x →
      SmoothPencil Λ U Q' x (M.mat ∘ P.path w t ht) e (algebraMap N K ζ) ℓ
        (R.mat ∘ ((P.path w t ht).comp Q'.emb)) J.E (algebraMap H K t)

abbrev quadraticSign (Q : FieldView L N) (d : finrank L N = 2) :=
  (Units.coeHom ℤ).comp (Q.quadratic d)

omit [NumberField N] in
theorem quadraticSign_ker (Q : FieldView L N) (d : finrank L N = 2) :
    (quadraticSign Q d).ker = Q.emb.range := by
  rw [← FieldView.quadratic_kernel (V' := Q) d]
  ext g
  exact ⟨fun h ↦ Units.ext h,fun h ↦ congrArg Units.val h⟩

end BUFM.PositiveBG

end
end


-- Positive.IntegralCharacterSheaf
section




/-! # Integral realization of a primitive character and its inverse on the parameter curve -/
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

structure Lattice (δ : GK L →* ℤ) (pr : Γ →* GK L) (D : Numbers)
    (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] (p : ℕ) [Fact p.Prime] where
  V : Curves.Valuation.{u} p
  [zero : CharZero V.D]
  κ : ℤ_[p] →+* V.D
  f : k ≃+* ResidueField V.D
  pair : Action (δ.comp pr) ((cyclicPower L κ ((D.m:ℤ) - 2)).comp pr) ι
  continuous : ∀ n : ℕ, IsLocallyConstant fun g ↦
    (Polar.πn (maximalIdeal V.D) n).mapMatrix (pair.full g).val

attribute [instance] Lattice.zero

namespace Lattice
variable (T : Lattice δ pr D ι k p)

def red : T.V.D →+* k := T.f.symm.toRingHom.comp (residue T.V.D)
def system := T.pair.residual T.red

omit [NumberField L] in
theorem reduce (g : Γ) :
    GeneralLinearGroup.map (residue T.V.D) (T.pair.top g) =
      GeneralLinearGroup.map T.f.toRingHom (T.system.mat g) := by
  apply Units.ext
  ext i j
  exact (T.f.apply_symm_apply (residue T.V.D ((T.pair.top g).val i j))).symm

omit [NumberField L] in
theorem locally : IsLocallyConstant T.system.mat := by
  apply T.pair.residual_locally
  have h := T.continuous 1
  let q := Ideal.Quotient.factor (show maximalIdeal T.V.D ^ 1 ≤ maximalIdeal T.V.D by simp)
  exact h.comp (T.f.symm.toRingHom.comp q).mapMatrix

end Lattice

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ArithmeticPath
section




/-! # The quadratic sign under specialization of an arithmetic path -/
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

variable {d : finrank L N = 2}

/-- The chosen section on the base field, together with its behavior on the
CM subgroup, at real places and on the Tate twist. -/
structure Path (δ : GK L →* ℤ) (pr : Γ →* GK L) (Q' : FieldView H K) where
  j : GK H →* Γ
  cont : Continuous j
  even : ∀ g, δ (pr (j (Q'.emb g))) = 1
  real : ∀ {φ : H →+* ℂ} {x : GK H}, RealLift φ x → δ (pr (j x)) = -1
  tate : ∀ {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p}
    (κ : ℤ_[p] →+* V.D) (m : ℤ) (x : GK H),
      cyclicPower L κ m (pr (j x)) = cyclicPower H κ m x

def sectionAt (P : LinePaths pr D.m) (Q : FieldView L N) (d : finrank L N = 2)
    (hn : Nonreal N) (W : FieldView L H) (Z : FieldView N K) (Q' : FieldView H K)
    (hs : ∀ y, Q.emb (Z.emb y) = W.emb (Q'.emb y)) (t : H) (ht : t^D.m ≠ 1) :
    Path (quadraticSign Q d) pr Q' where
  j := P.path W t ht
  cont := P.continuous W t ht
  even g := by
    rw [P.square,← hs,← MonoidHom.mem_ker,quadraticSign_ker]
    exact ⟨_,rfl⟩
  real hx := by
    rw [P.square]
    exact congrArg Units.val (FieldView.negative (V':=Q) d hn (W.descends_real hx))
  tate κ m x := by rw [P.square,power_pull]

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.PathOverCM
section


/-! # The same path on a further CM extension -/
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

variable {A B : Type u} [Field A] [Field B] [NumberField A] [NumberField B]
    [Algebra H A] [Algebra K B] [Algebra A B]
    {X : FieldView H A} {Y : FieldView K B} {Q₂ : FieldView A B}

namespace Path
omit [Algebra L H]
variable (J : Path δ pr Q')

def over (J : Path δ pr Q') (X : FieldView H A) (Y : FieldView K B)
    (Q₂ : FieldView A B) (hs : ∀ y, Q'.emb (Y.emb y) = X.emb (Q₂.emb y)) :
    Path δ pr Q₂ where
  j := J.j.comp X.emb
  cont := J.cont.comp X.continuous
  even g := by rw [MonoidHom.comp_apply,← hs]; exact J.even _
  real hx := J.real (X.descends_real hx)
  tate κ m x := by rw [MonoidHom.comp_apply,J.tate,power_pull]

abbrev inside (J : Path δ pr Q') := J.j.comp Q'.emb

omit [NumberField K] [NumberField H] [NumberField L] in
theorem positive (g : GK K) : δ.comp pr (J.inside g) = 1 := J.even g

omit [NumberField K] [NumberField H] [NumberField L] in
theorem conjugates {σ : GK K → GK K} {x : GK H}
    (hs : ∀ g, Q'.emb (σ g) * x = x * Q'.emb g) (g : GK K) :
    J.inside (σ g) * J.j x = J.j x * J.inside g := by
  rw [inside,MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul,hs,map_mul]

omit [NumberField B] [NumberField K] [NumberField L] in
theorem inside_over (hs : ∀ y, Q'.emb (Y.emb y) = X.emb (Q₂.emb y)) (g : GK B) :
    (J.over X Y Q₂ hs).inside g = J.inside (Y.emb g) :=
  congrArg J.j (hs g).symm

end Path

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FibreFromSection
section


/-! # Integral matrix and pairing at every specialized CM point -/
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

namespace Lattice
omit [Algebra L H]
variable (T : Lattice δ pr D ι k p) (J : Path δ pr Q')
    {φ : H →+* ℂ} {x : GK H} {σ : GK K →* GK K}

def fibre := T.pair.even J.inside J.positive

omit [NumberField K] [NumberField H] [NumberField L] in
theorem fibre_reduction (g : GK K) :
    GeneralLinearGroup.map (residue T.V.D) (T.fibre J g) =
    GeneralLinearGroup.map T.f.toRingHom (T.system.mat (J.j (Q'.emb g))) :=
  T.reduce _

omit [NumberField K] [NumberField L] in
theorem symmetric (hx : RealLift φ x) :
    (T.pair.top (J.j x)).valᵀ = (T.pair.top (J.j x)).val := by
  refine T.pair.symmetric (J.real hx) ?_ ?_
  · rw [← map_mul,hx.square,map_one]
  · rw [MonoidHom.comp_apply,J.tate]
    exact odd_power D T.κ φ x hx

omit [NumberField L] in
theorem equation (hx : RealLift φ x) (hs : ∀ g, Q'.emb (σ g) * x = x * Q'.emb g) :
    Equation σ (T.fibre J) (T.pair.top (J.j x)) (cyclicPower K T.κ ((D.m:ℤ)-2)) := by
  have he := T.pair.equation J.positive (J.real hx) (J.conjugates hs)
  have hu : (((cyclicPower L T.κ ((D.m:ℤ)-2)).comp pr).comp J.inside) =
      cyclicPower K T.κ ((D.m:ℤ)-2) := by
    ext g : 1
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,Path.inside,MonoidHom.comp_apply,J.tate,power_pull]
  rw [hu] at he
  exact he

end Lattice

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FibreLevels
section



/-! # Tate duality and finite levels at the specialized fibre -/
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
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

namespace Lattice
omit [Algebra L H]
variable (T : Lattice δ pr D ι k p) (J : Path δ pr Q')
    {φ : H →+* ℂ} {x : GK H} {σ : GK K →* GK K}

omit [NumberField L] [NumberField H] [NumberField K] in
theorem levels (n : ℕ) : IsLocallyConstant (modLevel (T.fibre J) n) :=
  (T.pair.top_locally (Polar.πn (maximalIdeal T.V.D) n) (T.continuous n)).comp_continuous
    (J.cont.comp Q'.continuous)

omit [NumberField L] in
theorem paired (hd : finrank H K = 2) :
    TatePairing Q' T.κ (T.fibre J) ((D.m:ℤ)-2) := by
  intro φ x hx
  obtain ⟨σ,hσ⟩ := Q'.induced_action hd x
  exact ⟨σ,T.pair.top (J.j x),hσ,T.symmetric J hx,T.equation J hx hσ⟩

end Lattice

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DyadicProjection
section



/-! # Realizing the dyadic comparison from a single integral sheaf -/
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
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

namespace Lattice
omit [Algebra L H]
variable (T : Lattice δ pr D ι k p) (J : Path δ pr Q')
    {φ : H →+* ℂ} {x : GK H} {σ : GK K →* GK K}

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] {b : FractionRing T.V.D →+* E}
    {Λ : CoefficientTheory.{u}} {U : Parameters.{u}} {e : ι ≃ Index D.r}

variable {Ω F : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field F] [CharZero F]
    [TopologicalSpace E] [T2Space E] {i : F →+* Ω} {j : E →+* Ω} {r : GK K →* GL ι F}

def projection (hx : RealLift φ x) (hs : ∀ g, Q'.emb (σ g) * x = x * Q'.emb g)
    (ha : AdicMap b) (hc : U.coefficients (b.comp ((inc T.V).comp T.κ)) j)
    (hf : FibreCounts b j i (T.fibre J) r) :
    IntegralProjection p U i r σ (fun g ↦ T.system.mat (J.j (Q'.emb g))) (T.system.mat (J.j x)) where
  V := T.V
  E := E
  κ := T.κ
  b := b
  j := j
  adic := ha
  coefficients := hc
  f := T.f.toRingHom
  r := T.fibre J
  P := T.pair.top (J.j x)
  ν := cyclicPower K T.κ ((D.m : ℤ)-2)
  levels := T.levels J
  reduced := T.fibre_reduction J
  matrix := T.reduce _
  symmetric := T.symmetric J hx
  equation := T.equation J hx hs
  counts := hf

end Lattice

end CharacterPair
end BUFM.PositiveBG

end
end
