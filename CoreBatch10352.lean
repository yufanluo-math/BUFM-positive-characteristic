import CoreBatch10344
import CoreBatch00738
import CoreBatch10309
import CoreBatch10270
import CoreBatch10275
import CoreBatch10308
import CoreBatch10301
import CoreBatch10306
import CoreBatch00402
import CoreBatch00734
import CoreBatch10299
import CoreBatch10350
import CoreBatch00299
import CoreBatch10279


-- Positive.SeedResidualIsomorphism
section



/-! # The residual isomorphism over the coefficient ring of the lift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

variable {Y : GK K → GL ι (ResidueField V₁.D)}

omit [CharZero V₁.D] [NumberField K] in
theorem same_reduction (α : ℤ_[ℓ] →+* V₁.D) (t : GK K →* GL ι ℤ_[ℓ]) (g : GK K) :
    latticeBar (integral α t) g = GeneralLinearGroup.map (redRing (ResidueField V₁.D)) (t g) := by
  apply Units.ext
  ext i j
  have h : ringChar (ResidueField V₁.D) ∣ ℓ^1 := by rw [ringChar.eq _ ℓ,pow_one]
  exact finite_scalar h ((residue V₁.D).comp α) (redRing (ResidueField V₁.D)) ((t g).val i j)

def OrdinaryResidual (S : Space B) (α : ℤ_[ℓ] →+* V₁.D)
    (Y : GK K → GL ι (ResidueField V₁.D)) :=
  ∃ (t : GK K →* GL ι ℤ_[ℓ]) (_ : Companion S α t) (P : GL ι (ResidueField V₁.D)),
    ∀ g, (Y g).val * P.val = P.val * (latticeBar (integral α t) g).val

theorem residual (C : Chebotarev K) (hd : S.Top D) (hm : S.Multiplicity) (hg : RealComparison B A)
    (hr : RealBase K) (hl : 2 < ℓ) (α : ℤ_[ℓ] →+* V₁.D)
    (h : D.congruent ℓ Y) : OrdinaryResidual S α Y := by
  obtain ⟨T,P,hT,hP⟩ := h
  obtain ⟨a⟩ := companion C hd hm hg hT hr hl α
  exact ⟨T,a,P,fun g ↦ by rw [same_reduction];exact hP g⟩

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.LiftFromCongruentForm
section



/-! # The two ordinary results applied after residual identification -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

/-- Weight-zero special case of BLGGT, Theorems 2.1.1(7)
    and 2.4.1 with the sufficient bound from Proposition 2.1.2.
    The residual hypothesis gives an ordinary Galois companion
    and a prime-to-ℓ level for its cuspidal representation. -/
def Space.Lifting (S : Space B) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K E : Type u} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {b : FractionRing V.D →+* E},
    RealBase K → 0 < Fintype.card ι → 2*(Fintype.card ι+1) ≤ ℓ →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    AlgebraicAt (b.comp ((inc V).comp κ)) →
    OrdinaryExponents (b.comp ((inc V).comp κ)) (scalarExtension b r) →
    CyclotomicSimple ℓ (latticeBar r) → OrdinaryResidual S κ (latticeBar r) →
    ∃ (j : E ≃+* B.C) (π : ParameterData K ι B.C),
      B.real π ∧ CompatibleAt π ℓ j.toRingHom (scalarExtension b r)


theorem lift (C : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K)
    (hd : S.Top D) (hm : S.Multiplicity) (hg : RealComparison B A) (h : S.Lifting) :
    B.Lift D := by
  intro ℓ _ K E _ _ _ _ _ ι _ _ V _ r J κ b hr hn hl hz hi ha h₁ h₂ hb ho hs hT
  exact h hr hn hl hz hi ha h₁ h₂ hb (ordinary_order.mp ho) hs (residual (C K) hd hm hg hr (by omega) κ hT)

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SimpleOrdinaryRealization
section






/-! # Simplicity of a characteristic-zero realization and its recovery from good traces -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

open BaseChange
variable {Y : OtherSpectra.{u}} {W : GK K →* GL ι V.D}


omit [NumberField K] [CharZero V.D] [CharZero E] [IsAlgClosed E] in
theorem simple_lift (A : Arithmetic.{u}) (b : FractionRing V.D →+* E)
    (h : CyclotomicSimple p (latticeBar W)) : Simple (scalarExtension b W).range := by
  let f := algebraMap (ResidueField V.D) (AlgebraicClosure (ResidueField V.D))
  refine across_fields (s := W) A (f.comp (residue V.D)) (b.comp (inc V))
    (b.injective.comp (IsFractionRing.injective V.D (FractionRing V.D))) ?_
  intro U hU
  apply h.full _ f U
  exact fun g x hx ↦ hU _ ⟨g,rfl⟩ x hx

def MatchesAtGood (π : ParameterData K ι B.C) (e : Closure V.D ≃+* B.C)
    (W : GK K →* GL ι V.D) : Prop :=
  AtGood fun z : Frobenius K ↦ e ((scalarExtension (base V) W z.φ⁻¹).val.trace) = π.value z.v


end Seed
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.IdentificationByGoodTraces
section


/-! # Recovery of the full realization from the conclusion at unramified places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

open BaseChange
variable {Y : OtherSpectra.{u}} {W : GK K →* GL ι V.D}


variable {e : Closure V.D ≃+* B.C} {r : GK K →* GL ι (Closure V.D)}

omit [CharZero V.D] in
theorem identify_lift [Nonempty ι] (A : Arithmetic.{u}) (C : Chebotarev K)
    (hs : CyclotomicSimple p (latticeBar W)) (ht : ∀ m, IsLocallyConstant (modLevel W m))
    (c : Coefficient.Comparison V.D) (h : MatchesAtGood π e W)
    (hr : letI := Valued.mk' c.A.valuation
          AutomorphicAt π p e.toRingHom r) :
    ∃ P : GL ι (Closure V.D), ∀ g, P * r g * P⁻¹ = scalarExtension (base V) W g := by
  letI := Valued.mk' c.A.valuation
  obtain ⟨D,hD,hd⟩ := AtGood.pair hr.good h
  have hc := (Coefficient.adic (V:=V) c).continuous (r₁:=W) ht
  refine same_realization (r:=r) (s:=scalarExtension (base V) W)
    Density.image_spanning (simple_lift A _ hs) (dense_equality C hr.cont hc hD ?_)
  intro z hz
  obtain ⟨h₁,h₂⟩ := hd z hz
  exact e.injective (h₁.trans h₂.symm)

theorem realize (A : Arithmetic.{u}) (C : Chebotarev K)
    (a : B.RealSystems Y) (hK : RealBase K) (hπ : B.real π)
    (κ : ℤ_[p] →+* V.D)
    (hs : CyclotomicSimple p (latticeBar W)) (ht : ∀ m, IsLocallyConstant (modLevel W m))
    (h : MatchesAtGood π e W) :
    ∃ (r : GK K →* GL ι (Closure V.D)) (P : GL ι (Closure V.D)),
      CompatibleAt π p e.toRingHom r ∧
        ∀ g, P * r g * P⁻¹ = scalarExtension (base V) W g := by
  obtain ⟨hn,U,hu,hw,_⟩ := a hK hπ
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hn
  obtain ⟨c⟩ := comparison_exists V.D
  letI := Valued.mk' c.A.valuation
  have he : AlgebraicComparison (fieldInc κ) e.toRingHom := .localField V κ c e
  obtain ⟨r,hr⟩ := hw he
  have g := hr.automorphic he hu A
  obtain ⟨P,hP⟩ := identify_lift A C hs ht c h g
  exact ⟨r,P,g.toCompatibleAt,hP⟩

end Seed
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.CoefficientClosureChange
section



/-! # Comparison of an arbitrary coefficient point with a fixed algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

open BaseChange
variable {Y : OtherSpectra.{u}} {W : GK K →* GL ι V.D}


omit [CharZero E] in
theorem compare_closure (hb : AlgebraicAt (b.comp ((inc V).comp κ))) :
    ∃ q : Closure V.D ≃+* E, ∀ x, q (base V x) = b x := by
  letI := (b.comp ((inc V).comp κ)).toAlgebra
  letI := ((inc V).comp κ).toAlgebra
  letI := b.toAlgebra
  haveI : IsScalarTower ℤ_[p] (FractionRing V.D) E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic ℤ_[p] E := hb
  haveI : Algebra.IsAlgebraic (FractionRing V.D) E :=
    Algebra.IsAlgebraic.extendScalars (R := ℤ_[p])
      ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ))
  haveI : IsAlgClosure (FractionRing V.D) E := ⟨inferInstance,inferInstance⟩
  let q := IsAlgClosure.equiv (FractionRing V.D) (Closure V.D) E
  exact ⟨q.toRingEquiv,fun x ↦ q.commutes x⟩

variable (q : Closure V.D ≃+* E) (hq : ∀ x, q (base V x) = b x)
    {r : GK K →* GL ι (Closure V.D)} {P : GL ι (Closure V.D)}

include hq in
omit [Fact p.Prime] [NumberField K] [CharZero E] [IsAlgClosed E] [CharZero V.D] in
theorem mapped_lattice (g : GK K) :
    GeneralLinearGroup.map q.toRingHom (scalarExtension (base V) W g) =
      scalarExtension b W g := by
  apply Units.ext
  ext i j
  exact hq _

include hq in
omit [Fact p.Prime] [NumberField K] [CharZero E] [IsAlgClosed E] [CharZero V.D] in
theorem mapped_conjugacy (h : ∀ g, P * r g * P⁻¹ = scalarExtension (base V) W g) :
    ChangeOfRealization.Intertwines q (GeneralLinearGroup.map q.toRingHom P) r
    (scalarExtension b W) := by
  intro g
  rw [← map_inv,← map_mul,← map_mul,h,mapped_lattice q hq]

end Seed
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OrdinaryOnClosure
section



/-! # Ordinary exponents under a change of algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

open BaseChange
variable {Y : OtherSpectra.{u}} {W : GK K →* GL ι V.D}


variable (q : Closure V.D ≃+* E) (hq : ∀ x, q (base V x) = b x)

include hq in
omit [NumberField K] [CharZero E] [IsAlgClosed E] [CharZero V.D] [Fact p.Prime] in
theorem mapped_entry (X : GL ι E) (g : GK K) (s t : ι) :
    let Y := GeneralLinearGroup.map q.symm.toRingHom X
    q ((Y.inv * (scalarExtension (base V) W g).val * Y.val) s t) =
      (X.inv * (scalarExtension b W g).val * X.val) s t := by
  intro Y
  have hx : GeneralLinearGroup.map q.toRingHom Y = X := by
    apply Units.ext
    ext u v
    exact q.apply_symm_apply _
  change (GeneralLinearGroup.map q.toRingHom (Y⁻¹ * scalarExtension (base V) W g * Y)).val s t = _
  rw [map_mul,map_mul,map_inv,hx,mapped_lattice q hq]
  rfl

include hq in
omit [NumberField K] [CharZero E] [IsAlgClosed E] [CharZero V.D] in
theorem at_closure
    (h : OrdinaryExponents (b.comp ((inc V).comp κ)) (scalarExtension b W)) :
    OrdinaryExponents (fieldInc κ) (scalarExtension (base V) W) := by
  intro v
  obtain ⟨X,a,h₁,h₂⟩ := h v
  refine ⟨GeneralLinearGroup.map q.symm.toRingHom X,a,?_,?_⟩
  · intro g s t hst
    apply q.injective
    rw [mapped_entry q hq,map_zero,h₁ g s t hst]
  · intro g hg s
    apply q.injective
    rw [mapped_entry q hq,h₂ g hg s]
    exact (hq _).symm

end Seed
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OrdinaryLiftingFromGoodPlaces
section


/-! # The lifting input needs no statement on the bad places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

open BaseChange
variable {Y : OtherSpectra.{u}} {W : GK K →* GL ι V.D}


/-- The comparison is fixed on the algebraic closure of the coefficient
field. The conclusion tests only Frobenius traces off a finite set. -/
def Space.TraceLifting (S : Space B) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [NumberField K]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D},
    RealBase K → 0 < Fintype.card ι → 2*(Fintype.card ι+1) ≤ ℓ →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    OrdinaryExponents (fieldInc κ) (scalarExtension (base V) r) →
    CyclotomicSimple ℓ (latticeBar r) → OrdinaryResidual S κ (latticeBar r) →
    ∃ (e : Closure V.D ≃+* B.C) (π : ParameterData K ι B.C),
      B.real π ∧ MatchesAtGood π e r

theorem Space.TraceLifting.full (A : Arithmetic.{u})
    (C : ∀ K : Type u, ∀ [Field K] [NumberField K], Chebotarev K)
    (a : B.RealSystems Y) (h : S.TraceLifting) : S.Lifting := by
  intro ℓ _ K E _ _ _ _ _ ι _ _ V _ r J κ b hK hn hl hz hJ ha hc hf hb ho hs hπ
  obtain ⟨q,hq⟩ := compare_closure hb
  obtain ⟨e,π,hP,ht⟩ := h hK hn hl hz hJ ha hc hf (at_closure q hq ho) hs hπ
  obtain ⟨T,P,hT,he⟩ := realize A (C K) a hK hP κ hs hc ht
  refine ⟨q.symm.trans e,π,hP,ChangeOfRealization.transfer q _ (mapped_conjugacy q hq he) ?_ hT⟩
  intro x
  exact congrArg e (q.symm_apply_apply x)

end Seed
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.GaloisRestrictionSemisimple
section




/-! # Semisimplicity after Galois base change for the potential automorphy step -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace NormalBaseChange
open Clifford
variable {G H E ι : Type u} [Group G] [Group H] [Field E]
    [Fintype ι] [LinearOrder ι] {r : G →* GL ι E}
    {W T U B : Submodule E (ι → E)}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 3800000


theorem restrict (f : H →* G) [f.range.Normal] (hs : Simple r.range) :
    Semisimple (r.comp f).range := by
  intro T hT
  have ht : Stable (linearAction r) f.range T := by
    rintro _ ⟨g,rfl⟩ x hx
    exact hT _ ⟨g,rfl⟩ x hx
  obtain ⟨W,hw,hc⟩ := complement hs ht
  refine ⟨W,?_,hc⟩
  rintro _ ⟨g,rfl⟩ x hx
  exact hw _ ⟨g,rfl⟩ x hx

open Completions AuxiliaryPrime Coefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} {W₀ : GK K →* GL ι V.D}

theorem realization [IsGalois K L] (A : Arithmetic.{u}) (Z : FieldView K L)
    (b : FractionRing V.D →+* E) (h : CyclotomicSimple p (latticeBar W₀)) :
    Semisimple (scalarExtension b (W₀.comp Z.emb)).range := by
  haveI := normal_range Z
  exact restrict Z.emb (Seed.simple_lift A b h)

end NormalBaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeightedCMAttachment
section






/-! # The Galois representation attached to one regular polarized CM form, at arbitrary weight -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary

open AtCoefficient CutAt Crystalline
namespace Potential
variable {B : Form.Catalogue.{u}} {H : Type u} [Field H] [NumberField H] [Algebra H K]
    {Q : FieldView H K} {W : GK K →* GL ι V.D} {d : ℤ}
    {e : Closure V.D ≃+* B.C} {π : ParameterData K ι B.C}
    {a : (K →ₐ[ℚ] B.C) → ι → ℤ} {Φ : Crystalline.Rings.{u}}


/-- Parts (2) and (3) of BLGGT, Theorem 2.1.1. Only the first
trace at good places, the nilpotent operator away from p and the
labelled Hodge–Tate multiplicities are retained. -/
def Attachment (B : Form.Catalogue.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H ι : Type u} [Field K] [NumberField K] [Field H]
    [NumberField H] [Algebra H K] [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {Q : FieldView H K}
    (κ : ℤ_[p] →+* V.D) (e : Closure V.D ≃+* B.C) (c : Coefficient.Comparison V.D)
    {π : ParameterData K ι B.C} {a : (K →ₐ[ℚ] B.C) → ι → ℤ},
    RealBase H → Nonreal K → finrank H K = 2 → B.cm Q π a →
    ∃ r : GK K →* GL ι (Closure V.D),
      (letI := Valued.mk' c.A.valuation
       AutomorphicAt π p e.toRingHom r) ∧
      Hodge.graded (Seed.fieldInc κ) e.toRingHom r a

def Traces (B : Form.Catalogue.{u}) (W : GK K →* GL ι V.D) : Prop :=
  ∀ {H : Type u} [Field H] [NumberField H] [Algebra H K] (Q : FieldView H K),
    RealBase H → Nonreal K → finrank H K = 2 →
    ∃ (e : Closure V.D ≃+* B.C) (π : ParameterData K ι B.C)
      (a : (K →ₐ[ℚ] B.C) → ι → ℤ), B.cm Q π a ∧ Seed.MatchesAtGood π e W

end Potential
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RealOrdinarySpectrum
section




/-! # The ordinary predicate and its Galois criterion at unramified level -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

open BaseChange
variable {Y : OtherSpectra.{u}} {W : GK K →* GL ι V.D}

open LargeResidual
variable {r s : GK K →* GL ι V₁.D}


/-- Iota-ordinarity on regular cuspidal parameters. The map from the
Galois coefficient field is included as part of the argument. -/
structure OrdinarySpectrum (B : Form.Catalogue.{u}) where
  ord : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] (V : Curves.Valuation.{u} ℓ) [CharZero V.D],
    (Closure V.D ≃+* B.C) → ParameterData K ι B.C → Prop

/-- Assertion (7) following BLGGT, Theorem 2.1.1, restricted to the
prime-to-ℓ level case and weight zero. -/
def FromOrdinaryGalois (O : OrdinarySpectrum B) (S : Space B) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {π : ParameterData K ι B.C} {κ : ℤ_[ℓ] →+* V.D} {e : Closure V.D ≃+* B.C}
    (c : Coefficient.Comparison V.D) {y : GK K →* GL ι (Closure V.D)},
    RealBase K → B.real π → S.level ℓ π →
    (letI := Valued.mk' c.A.valuation
     AutomorphicAt π ℓ e.toRingHom y) →
    OrdinaryExponents (fieldInc κ) y → O.ord V e π

def ConjugateReduction (r s : GK K →* GL ι V₁.D) : Prop :=
  ∃ X : GL ι (AlgebraicClosure (ResidueField V₁.D)),
    ∀ g, geometric (LargeResidual.reduction r) g * X = X * geometric (LargeResidual.reduction s) g

omit [Fact ℓ.Prime] [NumberField K] [CharZero V₁.D] in
theorem on_reductions (P : GL ι (ResidueField V₁.D))
    (h : ∀ g, (latticeBar r g).val * P.val = P.val * (latticeBar s g).val) :
    ConjugateReduction r s := by
  let f := GeneralLinearGroup.map (n:=ι)
    (algebraMap (ResidueField V₁.D) (AlgebraicClosure (ResidueField V₁.D)))
  refine ⟨f P,fun g ↦ ?_⟩
  change f (latticeBar r g) * f P = f P * f (latticeBar s g)
  rw [← map_mul,← map_mul]
  exact congrArg f (Units.ext (h g))

end Seed
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OrdinaryResidualOverClosure
section


/-! # Ordinarily automorphic reduction over the algebraic closure of the residue field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

open BaseChange
variable {Y : OtherSpectra.{u}} {W : GK K →* GL ι V.D}

open LargeResidual
variable {r s : GK K →* GL ι V₁.D}


/-- The comparison lattice need not be defined over the rational
ℓ-adic integers. The residual intertwiner is geometric. -/
structure OrdinaryModel (O : OrdinarySpectrum B) (r : GK K →* GL ι V₁.D) where
  π : ParameterData K ι B.C
  real : B.real π
  e : Closure V₁.D ≃+* B.C
  ordinary : O.ord V₁ e π
  c : Coefficient.Comparison V₁.D
  y : GK K →* GL ι (Closure V₁.D)
  associated : letI := Valued.mk' c.A.valuation
               AutomorphicAt π ℓ e.toRingHom y
  lattice : GK K →* GL ι V₁.D
  X : GL ι (Closure V₁.D)
  realizes : ∀ g, X * y g * X⁻¹ = scalarExtension (base V₁) lattice g
  congruent : ConjugateReduction r lattice

theorem ordinary_model {O : OrdinarySpectrum B}
    (h : FromOrdinaryGalois O S) (hK : RealBase K)
    (a : OrdinaryResidual S α (latticeBar r)) : Nonempty (OrdinaryModel O r) := by
  obtain ⟨t,b,X,hX⟩ := a
  have ho := h b.c hK b.π b.level b.associated b.ordinary
  refine ⟨⟨b.P,b.π,b.e,ho,b.c,b.r,b.associated,integral α t,b.X,?_,on_reductions X hX⟩⟩
  intro g
  rw [b.equal]
  apply Units.ext
  ext i j
  rfl

end Seed
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OrdinaryAutomorphyTheorem
section


/-! # The totally real ordinary lifting theorem with the adequacy condition stated separately -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

open BaseChange
variable {Y : OtherSpectra.{u}} {W : GK K →* GL ι V.D}

open LargeResidual
variable {r s : GK K →* GL ι V₁.D}


/-- Specialization of BLGGT, Theorem 2.4.1, to a symplectic pair
with multiplier epsilon^(1-n), and to weight zero. Only the unramified
trace consequence of automorphy is used. -/
def OrdinaryTheorem (O : OrdinarySpectrum B) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [NumberField K]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D},
    RealBase K → 0 < Fintype.card ι → 2 < ℓ →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    OddTate K κ ((Fintype.card ι : ℤ) - 1) →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    OrdinaryExponents (fieldInc κ) (scalarExtension (base V) r) →
    Simple (geometric (LargeResidual.reduction r)).range →
    Adequate (geometric (LargeResidual.restricted r)).range ℓ →
    Nonempty (OrdinaryModel O r) →
    ∃ (e : Closure V.D ≃+* B.C) (π : ParameterData K ι B.C),
      B.real π ∧ MatchesAtGood π e r

theorem trace_lifting {O : OrdinarySpectrum B}
    (a : LargePrimeTheorem.{u}) (h₁ : FromOrdinaryGalois O S)
    (h₂ : OrdinaryTheorem O) : S.TraceLifting := by
  intro ℓ _ K _ _ ι _ _ V _ r J κ hK hn hl hz hJ ha hc hf ho hs hw
  exact h₂ hK hn (by omega) hz hJ ha (LargeResidual.odd κ J ha) hc hf ho
    (LargeResidual.simple r hs) (LargeResidual.adequate r a hn hl hs)
    (ordinary_model h₁ hK hw)

end Seed
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.GradedOrdinaryLifting
section



/-! # Ordinary automorphy and ordinary lifting in the graded-character formulation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

variable {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt

open BaseChange
variable {Y : OtherSpectra.{u}} {W : GK K →* GL ι V.D}

open LargeResidual
variable {r s : GK K →* GL ι V₁.D}


open OrdinaryGrading PlaceRing
variable {Z : ReciprocitySystem.{u}}
/-- Assertion (7) following BLGGT, Theorem 2.1.1, restricted to the
prime-to-ℓ level case and weight zero. -/
def FromGradedGalois (Z : ReciprocitySystem.{u}) (O : OrdinarySpectrum B) (S : Space B) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {π : ParameterData K ι B.C} {κ : ℤ_[ℓ] →+* V.D} {e : Closure V.D ≃+* B.C}
    (c : Coefficient.Comparison V.D) {y : GK K →* GL ι (Closure V.D)},
    RealBase K → B.real π → S.level ℓ π →
    (letI := Valued.mk' c.A.valuation
     AutomorphicAt π ℓ e.toRingHom y) →
    OnUnits Z (fieldInc κ) y → O.ord V e π

/-- Specialization of BLGGT, Theorem 2.4.1, to a symplectic pair
with multiplier epsilon^(1-n), and to weight zero. Only the unramified
trace consequence of automorphy is used. -/
def GradedLifting (Z : ReciprocitySystem.{u}) (O : OrdinarySpectrum B) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [NumberField K]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D},
    RealBase K → 0 < Fintype.card ι → 2 < ℓ →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    OddTate K κ ((Fintype.card ι : ℤ) - 1) →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    OnUnits Z (fieldInc κ) (scalarExtension (base V) r) →
    Simple (geometric (LargeResidual.reduction r)).range →
    Adequate (geometric (LargeResidual.restricted r)).range ℓ →
    Nonempty (OrdinaryModel O r) →
    ∃ (e : Closure V.D ≃+* B.C) (π : ParameterData K ι B.C),
      B.real π ∧ MatchesAtGood π e r

variable {O : OrdinarySpectrum B}

theorem FromGradedGalois.exponents (ha : FromGradedGalois Z O S)
    (h : CyclotomicNorm Z) : FromOrdinaryGalois O S := by
  intro ℓ hℓ K ι fK nK fι lι V zV π κ e c y hK hp hl hy ho
  exact ha c hK hp hl hy (on_units h ho)

theorem GradedLifting.exponents (hr : GradedLifting Z O)
    (h : CyclotomicNorm Z) : OrdinaryTheorem O := by
  intro ℓ hℓ K fK nK ι fι lι V zV R J κ hK hn hl hz hs hJ ht hc hf ho
  exact hr hK hn hl hz hs hJ ht hc hf (on_units h ho)

end Seed
end SinglePlace
end BUFM.PositiveBG

end
end
