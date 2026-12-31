import CoreBatch10335
import CoreBatch10299
import CoreBatch10331
import CoreBatch10323
import CoreBatch10256
import CoreBatch10291
import CoreBatch10283
import CoreBatch10308


-- Positive.FullPacketLanglands
section



/-! # A single semisimple representation with local comparison at all finite places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}


open DescentPrime Primes.Marking.Ambient.Projection LocalComparison

/-- The cuspidal spectrum is restricted to CM fields. Both kinds of local compatibility
are imposed on the same standard semisimple realization for a comparison. -/
def Packets.fullLanglands (Ψ : Packets.{u}) (U : DefiniteCatalogue.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime],
    ∀ P : Packet N (Fintype.card ι), Ψ.cusp Q p P →
    let D := U.group Q (Fintype.card ι)
    ∃ (π : D.linear) (B : Operators P), D.RACSDC π ∧ D.weightAt π = D.unit ∧
      B.LocalLanglands (U.components Q ι) π ∧
      (∀ y : Place N, Primes.below y = p → B.full y) ∧
      ∀ (V : Curves.Valuation.{u} p) [CharZero V.D] (c : Coefficient.Comparison V.D),
        ∃ t, B.Galois c t ∧
          ∀ (κ : ℤ_[p] →+* V.D), 2 ≤ Fintype.card ι →
          ∀ v : atPrime N p, ∀ w, Above w v.val →
            Nonempty (Steinberg.Data ((base V).comp ((inc V).comp κ)) t v.val w)

variable {Ψ : Packets.{u}} {U : DefiniteCatalogue.{u}}

theorem Packets.fullLanglands.basic (h : Ψ.fullLanglands U) : Ψ.langlands U := by
  intro L N _ _ _ _ _ ι _ _ _ Q p _ _ P hP
  obtain ⟨π,B,ha,hb,hc,hd,hg⟩ := h (ι := ι) Q p P hP
  refine ⟨π,B,ha,hb,hc,hd,?_⟩
  intro V _ c
  obtain ⟨t,ht,_⟩ := hg V c
  exact ⟨t,ht⟩

theorem Packets.fullLanglands.filtered (h : Ψ.fullLanglands U) : Ψ.filteredAt := by
  intro L N _ _ _ _ _ p _ ι _ _ Q P hn hP V _ κ c
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_,_,_,_,_,_,hg⟩ := h (ι := ι) Q p P hP
  obtain ⟨t,ht,hf⟩ := hg V c
  exact ⟨t,ht.attached,hf κ hn⟩


end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TheTwoFormulasForTheCenteringCharacterOnTheInitialCMField
section





/-! # The unique principal square root at an odd prime and the exact power at two -/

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
namespace AuxiliaryCM

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000

omit [NumberField M] [NumberField L] in
theorem PriorCM.finite_multiplier (a : s.PriorCM I Q W₀)
    (hy : Y.Standard) (hp : p ≠ 2) (κ : ℤ_[p] →+* s.R.D) :
    seedFactor s.f η s.j = Tate.finitePart N κ (Fintype.card (Rows (D.JAny × Fin n) O)) := by
  letI : Algebra F N := Algebra.compHom N (algebraMap F M)
  letI : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq' rfl
  ext g : 1
  have hv := compare_cyclic κ s.f (Fintype.card (Rows (D.JAny × Fin n) O)) (J.tower I) g
  have hr : η (s.j g) =
      oddChar p (Fintype.card (Rows (D.JAny × Fin n) O)) U.D.D (J.tower I).emb g := by
    refine (congrArg (fun z : D.A →* U.D.Dˣ ↦ z (s.j g)) (hy.1 hp)).trans ?_
    exact congrArg (fun x ↦ oddChar p (Fintype.card (Rows (D.JAny × Fin n) O))
      U.D.D (MonoidHom.id (GK F)) x) (a.left g)
  exact Tate.tame_power_at (f := s.f) (j' := s.j) (η := η) g g (by rw [hr,hv])
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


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
namespace AuxiliaryCM

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000

open Isobaric

omit [NumberField M] in
theorem Centered.odd_formula (r : Centered A₀ b₁) (hy : Y.Standard) (hp : p ≠ 2) :
    ∀ g : GK N, residue s.R.D (r.ξ g).val = 1 ∧
      r.ξ g ^ 2 = (Tate.cyc N b₁.ring g / Tate.teich N b₁.ring g) ^
        ((Fintype.card (Rows (D.JAny × Fin n) O) : ℤ)-1) ∧
      ∀ t : s.R.Dˣ, residue s.R.D t.val = 1 →
        t ^ 2 = (Tate.cyc N b₁.ring g / Tate.teich N b₁.ring g) ^
          ((Fintype.card (Rows (D.JAny × Fin n) O) : ℤ)-1) → t = r.ξ g := by
  intro g
  have hs := r.central.square g
  rw [b₁.first.finite_multiplier hy hp b₁.ring] at hs
  have hh := hs.trans (Tate.quotient_value g b₁.ring _)
  exact ⟨r.central.odd hp g,hh,fun _ h₁ h₂ ↦
    square_eq (odd_residue_two _ hp) h₁ (r.central.odd hp g) (h₂.trans hh.symm)⟩
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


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
namespace AuxiliaryCM

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000

omit [NumberField M] in
theorem Centered.dyadic_formula (r : Centered A₀ b₁) (hy : Y.Standard) (hp : p = 2) :
    seedFactor s.f η s.j = 1 ∧
      ∃ m : ℕ, Fintype.card (Rows (D.JAny × Fin n) O) = 2*m+1 ∧
        ∀ g : GK N, r.ξ g = Tate.cyc N b₁.ring g ^ m := by
  obtain ⟨m,hm,hξ⟩ := r.central.dyadic hp
  refine ⟨(congrArg (fun z ↦ seedFactor s.f z s.j) (hy.2 hp)).trans
    (seedFactor.trivial _ _),m,hm,?_⟩
  intro g
  rw [hξ,Tate.value,neg_neg,zpow_natCast]
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TheConjugateDualEquationAndTheOriginalPolarizedLattice
section



/-! # The same pairing before and after undoing the centering character -/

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
namespace AuxiliaryCM

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000

open Dwork.Correction

omit [NumberField M] in
theorem Centered.polarized_model (r : Centered A₀ b₁) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    ∃ w : GK N →* GL (Rows (D.JAny × Fin n) O) s.R.D,
      A₀.selfDual.models.realizes Q b₁.ring w ∧
      Equation s.σ w s.q (cyclicPower N b₁.ring
        ((Fintype.card (Rows (D.JAny × Fin n) O) : ℤ)-1)) ∧
      (∀ v : atPrime N p, ∀ x, Above x v.val → Nonempty (SteinbergInput r.j b₁.ring w x 1)) ∧
      twist w r.ξ = s.r ∧
      OriginLattice (D.modelAny P) (D.conjugate c) η s.f s.j s.σ (twist w r.ξ) s.q := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  have ht : twist (twist s.r r.ξ⁻¹) r.ξ = s.r := by
    rw [twist_pair,show r.ξ⁻¹ * r.ξ = 1 by ext g : 1; simp]
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact one_smul s.R.D (s.r g).val
  refine ⟨_,r.auto,r.central.csd s.match_at_origin.pairing,r.localAt,ht,?_⟩
  rw [ht]
  exact s.match_at_origin
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.GoodPolynomialsFromWeil
section


/-! # Good polynomials of the common Weil system under a change of scalars -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}

omit [NumberField N] [Fact p.Prime] [CharZero V.D] in
theorem good_map (h : Realization W c t) (he : ∀ x, f (i x) = c.j.symm x)
    (hz : Primes.below z.v ≠ p) (hv : (W.Φ z).charpoly = (R.good z.v).val.charpoly) :
    PolynomialAt i.toRingHom (t z.φ⁻¹).val (matrix f R z.v) := by
  have hi : i.toRingHom.comp c.j.toRingHom = f.symm.toRingHom := by
    ext a
    apply f.injective
    exact (he (c.j a)).trans ((c.j.symm_apply_apply _).trans (f.apply_symm_apply _).symm)
  unfold PolynomialAt
  rw [h.frobenius _ hz,hv,Polynomial.map_map,hi]
  change _ = (f.symm.toRingHom.mapMatrix (R.indexed z.v).val).charpoly
  rw [RingHom.mapMatrix_apply,Matrix.charpoly_map,Satake.Data.indexed,
    Satake.Data.reindex_char]

omit [CharZero V.D] [Fact p.Prime] in
theorem good_coefficients (E : Arithmetic.{u}) (h : Realization W c t)
    (he : ∀ x, f (i x) = c.j.symm x) :
    Form.Normalized.Coefficients i.toRingHom t (matrix f R) := by
  obtain ⟨S,hS,hs⟩ := W.good
  have hp := RationalSet.finite N (Set.finite_singleton p)
  refine ⟨_,hS.union hp,fun z hz ↦ ?_⟩
  have hv : Primes.below z.v ≠ p := fun e ↦ hz (.inr e)
  obtain ⟨hd,hn,ha⟩ := hs z (fun e ↦ hz (.inl e))
  exact ⟨unramified (h.galois E) hv (fun w hw ↦ ⟨hn,ha w hw⟩),good_map h he hv hd⟩

end Common

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.GaloisComparisonsTogether
section



/-! # One Galois realization for both local compatibility statements -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

/-- Local compatibility for every comparison. When the complex form is
conjugate self-dual and Steinberg up to twist at the coefficient prime,
the comparison there refers to the same semisimple representation. -/
def Systems (W : Weil R) (csd : Prop) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
    (c : Coefficient.Comparison V.D),
    ∃ t : GK N →* GL ι (Closure V.D), Realization W c t ∧
      (csd → R.full p → ∀ (κ : ℤ_[p] →+* V.D), 2 ≤ Fintype.card ι →
        ∀ v : atPrime N p, ∀ w, Above w v.val →
          Nonempty (Steinberg.Data ((base V).comp ((inc V).comp κ)) t v.val w))

variable {W : Weil R} {j : Closure V.D ≃+* Ω}
    {B : Form.Catalogue.{u}} {a₀ : ParameterData N ι B.C} {csd : Prop}

omit [Fact p.Prime] in
theorem system (E : Arithmetic.{u}) (h : Realization W c t)
    (he : ∀ x, f (j x) = c.j.symm x) (ha : Describes f R a) :
    letI := Valued.mk' c.A.valuation
    Form.Normalized.System a (matrix f R) p j.toRingHom t := by
  letI := Valued.mk' c.A.valuation
  exact ⟨h.semi,h.continuous,good_coefficients E h he,
    fun z hz ↦ h.comparison j he _ (ha.monodromy z.v) hz⟩

theorem companions (E : Arithmetic.{u}) (hw : Systems W csd)
    (ha : Describes B.complex R a₀) :
    B.Companions a₀ (matrix B.complex R) := by
  intro q _ F _ _ _ _ _ l i hi
  cases hi with
  | localField V κ c j =>
    let c' : Coefficient.Comparison V.D := { c with j := B.complex.symm.trans j.symm }
    obtain ⟨t,ht,_⟩ := hw V c'
    exact ⟨t,system (c := c') E ht (j := j) (fun x ↦ rfl) ha⟩

end Common

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SystemsOnOneCatalogue
section



/-! # Compatible Galois systems on the prime-independent complex spectrum -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

/-- The two cuspidal cases of local-global compatibility. Selecting a CM
form in the conjugate self-dual part also specifies the corresponding
linear representation in the definite-group catalogue, with its local tests. -/
structure Families (C : Satake.Catalogue.{u}) (U : DefiniteCatalogue.{u}) : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (R : Satake.Data N (Fintype.card ι)),
    Completions.RealBase N → C.real R → ∃ W : Weil R, Systems (ι := ι) W False
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    [Fintype ι] [LinearOrder ι] (Q : FieldView L N) (R : Satake.Data N (Fintype.card ι)),
    C.polarized Q R → ∃ W : Weil R, Systems (ι := ι) W (C.csd Q R) ∧
      (C.csd Q R → let D := U.group Q (Fintype.card ι)
        ∃ π : D.linear, D.RACSDC π ∧ D.weightAt π = D.unit ∧
          (ops W).LocalLanglands (U.components Q ι) π)

variable {C : Satake.Catalogue.{u}} {U : DefiniteCatalogue.{u}}

theorem Families.full (h : Families C U) (E : Arithmetic.{u}) :
    C.cmForms.fullLanglands U := by
  rintro L N _ _ _ _ _ ι _ _ _ Q p _ P ⟨R,hR,hc,hp,rfl⟩
  obtain ⟨W,hw,hl⟩ := h.cm Q R hR
  obtain ⟨π,hπ,hw',hl'⟩ := hl hc
  refine ⟨π,ops W,hπ,hw',hl',fun y hy ↦ index W hp hy,?_⟩
  intro V _ c
  obtain ⟨t,ht,ha⟩ := hw V c
  exact ⟨t,ht.galois E,ha hc hp⟩

end Common

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PrimeIndependentIdentification
section


/-! # Identifying the complex representations before varying the coefficient prime -/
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

open OrderedFlag Coefficient BaseChange Ordinary

namespace Form
namespace Catalogue
open Normalized
variable (B : Catalogue.{u}) (Y : OtherSpectra.{u})

open BaseChange.LocalComparison.Common Primes.Marking.Ambient.Projection
variable (S : Satake.Catalogue.{u})

/-- Both identifications concern complex forms only. They specify a single
set of local parameters, including all monodromy operators, for each
representation. There is no change-of-prime conclusion in this input. -/
structure Identification (B : Catalogue.{u}) (S : Satake.Catalogue.{u}) : Prop where
  cm : ∀ {H K ι : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra H K] [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {π : ParameterData K ι B.C} {a : (K →ₐ[ℚ] B.C) → ι → ℤ},
    B.cm Q π a → weightZero a →
    ∃ R, S.polarized Q R ∧ Describes B.complex R π ∧ Central (matrix B.complex R) a
  real : ∀ {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {π : ParameterData K ι B.C}, RealBase K → B.real π →
    ∃ R, S.real R ∧ Describes B.complex R π

variable {B S} {U : DefiniteCatalogue.{u}}

theorem Identification.cmSystems (h : B.Identification S) (j : Families S U)
    (E : Arithmetic.{u}) : B.CmSystems S.allForms := by
  intro H K ι _ _ _ _ _ _ _ Q π a hπ ha
  obtain ⟨R,hR,hd,he⟩ := h.cm hπ ha
  obtain ⟨W,hw,_⟩ := j.cm Q R hR
  exact ⟨_,hd.traces,he,companions E hw hd,fun _ _ hp ↦
    ⟨R.packet,⟨R,hR,hd.full hp,rfl⟩,powers B.complex R⟩⟩

theorem Identification.realSystems (h : B.Identification S) (j : Families S U)
    (E : Arithmetic.{u}) : B.RealSystems S.allForms := by
  intro K ι _ _ _ _ π hK hπ
  obtain ⟨R,hR,hd⟩ := h.real hK hπ
  obtain ⟨W,hw⟩ := j.real R hK hR
  exact ⟨R.positive,_,hd.traces,companions E hw hd,fun _ _ hp ↦
    ⟨R.packet,⟨R,hR,hd.full hp,rfl⟩,powers B.complex R⟩⟩
end Catalogue

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AmbientGaloisSystems
section



/-! # Local comparisons before selection of any subobjects -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}



/-- Away from the coefficient prime one uses Frobenius semisimplification
with monodromy. At the coefficient prime only the Weil semisimplification
of a Steinberg twist enters the comparison. -/
def AmbientSystems (W : Weil R) (csd : Prop) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
    (c : Coefficient.Comparison V.D),
    ∃ t : GK N →* GL ι (Closure V.D), Realization W c t ∧
      (csd → R.full p → ∀ (κ : ℤ_[p] →+* V.D), 2 ≤ Fintype.card ι →
        ∀ v : atPrime N p, ∀ w, Above w v.val →
          Nonempty (Steinberg.AtPrime ((base V).comp ((inc V).comp κ)) t v.val w))


variable {W : Weil R} {csd : Prop}

omit [NumberField N] in
theorem AmbientSystems.usual (h : AmbientSystems (ι := ι) W csd) : Systems (ι := ι) W csd := by
  intro p _ V _ c
  obtain ⟨t,ht,h₀⟩ := h V c
  refine ⟨t,ht,?_⟩
  intro h₁ hp κ hn v w hw
  letI := Valued.mk' c.A.valuation
  obtain ⟨D⟩ := h₀ h₁ hp κ hn v w hw
  exact ⟨D.recover⟩

end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FamiliesFromAmbient
section



/-! # One ambient isocrystal for each comparison at the coefficient prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}



structure AmbientFamilies (C : Satake.Catalogue.{u}) (U : DefiniteCatalogue.{u}) : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (R : Satake.Data N (Fintype.card ι)),
    Completions.RealBase N → C.real R → ∃ W : Weil R, AmbientSystems (ι := ι) W False
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    [Fintype ι] [LinearOrder ι] (Q : FieldView L N) (R : Satake.Data N (Fintype.card ι)),
    C.polarized Q R → ∃ W : Weil R, AmbientSystems (ι := ι) W (C.csd Q R) ∧
      (C.csd Q R → let D := U.group Q (Fintype.card ι)
        ∃ π : D.linear, D.RACSDC π ∧ D.weightAt π = D.unit ∧
          (ops W).LocalLanglands (U.components Q ι) π)

variable {C : Satake.Catalogue.{u}} {U : DefiniteCatalogue.{u}}


theorem AmbientFamilies.usual (h : AmbientFamilies C U) : Families C U where
  real R hl hr := by
    obtain ⟨W,hW⟩ := h.real R hl hr
    exact ⟨W,hW.usual⟩
  cm Q R hr := by
    obtain ⟨W,hW,h'⟩ := h.cm Q R hr
    exact ⟨W,hW.usual,h'⟩

end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.LocalTestsOnTheWeilTable
section



/-! # Local tests for unramified classes and single-block parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 450000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


variable {s : GK N →* GL ι (Closure V.D)}

def UnramifiedParameter (R : Satake.Data N n) (v : Place N) : Prop :=
  R.monodromy v = 0 ∧ ∀ w hw, R.finitePart.act v w hw = 1

def SingleString (R : Satake.Data N n) (v : Place N) : Prop :=
  R.monodromy v ^ n = 0 ∧ ∀ m < n, R.monodromy v ^ m ≠ 0

omit [NumberField N] [LinearOrder ι] in
theorem spherical_criterion (W : Weil R) (v : Place N) :
    (ops W).spherical v ↔ UnramifiedParameter R v := by
  obtain ⟨u,hu⟩ := prime_above v
  exact ⟨fun h ↦ ⟨(h u hu).1,fun x hx ↦ (h x hx).2⟩,
    fun h x hx ↦ ⟨h.1,h.2 x hx⟩⟩

omit [NumberField N] [LinearOrder ι] in
theorem full_criterion (W : Weil R) (v : Place N) :
    (ops W).full (ι:=ι) v ↔ SingleString R v := by
  obtain ⟨u,hu⟩ := prime_above v
  constructor
  · intro h
    refine ⟨W.nil v,?_⟩
    intro m hm he
    exact h u hu (pow_eq_zero_of_le (Nat.le_sub_one_of_lt hm) he)
  exact fun h _ _ ↦ h.2 _ (Nat.sub_lt R.positive Nat.one_pos)

omit [NumberField N] in
theorem normalized_polynomial (f : Frobenius N) (a : ι → ℂ) :
    (normalized f a).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C
        (((Real.sqrt (Primes.norm f.v) : ℝ) : ℂ) ^ (Fintype.card ι - 1) * a i)) := by
  rw [normalized,← diagonal_smul,LocalBasis.diagonal_poly]
  rfl

end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.CuspidalClasses
section





/-! # Normalized Satake polynomials of arbitrary cuspidal isomorphism classes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions


/-- A class is an isomorphism class, without choices of a realization or
of Satake bases. Polynomials at the exceptional places are immaterial. -/
structure Spectrum (N : Type u) [Field N] [NumberField N] (n : ℕ) where
  Rep : Type u
  good : Rep → Place N → Polynomial ℂ
  dual : Rep → Rep
  move : (N ≃ₐ[ℚ] N) → Rep → Rep
  fixed : ∀ π, move AlgEquiv.refl π = π

variable (G : Spectrum N n) (π : G.Rep) (R : Data N n) (s : N ≃ₐ[ℚ] N)

def Records :=
  ∃ D : Set (Place N), D.Finite ∧ ∀ v, v ∉ D → G.good π v = (R.good v).val.charpoly

def StrongMultiplicityOne :=
  ∀ π σ : G.Rep, (∃ D : Set (Place N), D.Finite ∧ ∀ v, v ∉ D →
    G.good π v = G.good σ v) → π = σ

structure AtUnramified : Prop where
  dual : ∀ (π : G.Rep) (R : Data N n), Records G π R →
    ∃ D : Set (Place N), D.Finite ∧ ∀ v, v ∉ D →
      G.good (G.dual π) v =
        ((Primes.norm v : ℂ) ^ (n - 1) • (R.good v)⁻¹.val).charpoly
  change : ∀ (π : G.Rep) (s : N ≃ₐ[ℚ] N), ∃ D : Set (Place N), D.Finite ∧ ∀ v, v ∉ D →
    G.good (G.move s π) v = G.good π (moved s.toRingEquiv v)


end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SatakeMultiplicityOne
section


/-! # Conjugate self-duality over any field automorphism from strong multiplicity one -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions


variable {G : Spectrum N n} {π : G.Rep} {R : Data N n}

theorem dual_by_polynomials (h : StrongMultiplicityOne G) (t : AtUnramified G)
    (P : Records G π R) (s : N ≃ₐ[ℚ] N) :
    G.move s π = G.dual π ↔ R.dual s := by
  obtain ⟨U,hU,hu⟩ := t.dual π R P
  obtain ⟨V,hV,hv⟩ := t.change π s
  obtain ⟨L,hL,hl⟩ := P
  have hF := hU.union (hV.union (hL.preimage (moved_injective s.toRingEquiv).injOn))
  constructor
  · intro e
    refine ⟨_,hF,fun v h ↦ ?_⟩
    rw [← hl _ (fun q ↦ h (.inr (.inr q))),← hv _ (fun q ↦ h (.inr (.inl q))),e,
      hu _ (fun q ↦ h (.inl q))]
  · rintro ⟨D,hD,hd⟩
    apply h
    refine ⟨_,hD.union hF,fun v h ↦ ?_⟩
    rw [hv _ (fun q ↦ h (.inr (.inr (.inl q)))),
      hl _ (fun q ↦ h (.inr (.inr (.inr q)))),hu _ (fun q ↦ h (.inr (.inl q))),
      hd _ (fun q ↦ h (.inl q))]

theorem real_by_polynomials (h : StrongMultiplicityOne G) (t : AtUnramified G)
    (P : Records G π R) : π = G.dual π ↔ R.dual AlgEquiv.refl := by
  simpa only [G.fixed] using dual_by_polynomials h t P AlgEquiv.refl

end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end
