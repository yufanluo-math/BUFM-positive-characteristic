import CoreBatch10287
import CoreBatch00293
import CoreBatch00735
import CoreBatch10280
import CoreBatch10272
import CoreBatch10285
import CoreBatch10281
import CoreBatch10283
import BUFM.SpectralPowers
import CoreBatch10290
import CoreBatch10291
import BUFM.ViewBelow
import CoreBatch00299
import CoreBatch10278


-- Positive.TransferOnComponents
section






/-! # Local comparisons on individual automorphic components at the three kinds of places -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {w : Full X.WeightIndex Ω₀ D₀.D p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₂ : UnitScalars S₀ τ₀ k} {q : L.oldGroup k →* Matrix ι ι F}

omit [Fintype Ω₀]


open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

open Control.Rectangle
variable {A : Type u} {P₀ : Adeles.Level A Y}
    {U₀ : X.t × Fin (Fintype.card ι) → Translates A}
    [MulAction (Factors X.WeightIndex Ω₀ p b') Y] {y : Y → F}

open Control.Cover
def TransferOnComponents {A : Type u} (T₀ : CompactPoints A) (b' : ℕ) (B : Primes.Ground L p ρ) (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (j : ℂ ≃+* F)
    (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ) (D₁ : ∀ k, UnitScalars S₀ τ₀ k)
    (η : Ω₀ →* D₀.Dˣ) {V₀ : Set (Place K)} (hv : ContainsP V₀ p)
    (R₀ : Representatives A (GoodIndex ρ V₀))
    (α : GoodIndex ρ V₀ → ℕ → F) :
    OnComponents (Factors X.WeightIndex Ω₀ p b') T₀ (X.t × Fin (Fintype.card ι)) F
      (cmGroup ρ →* Matrix ι ι F) :=
  fun {_} [_] {_} a P₀ U U₀ r ↦
    (∃ W : Transfer L ρ κ hv j, r = W.rep θ ∧ ∀ i : GoodIndex ρ V₀,
      W.Unramified i.z U (R₀.good i) a ∧ α i = W.complex.values j i.z) ∧
    (∀ k : X.t, Nonempty (OrdinarySite U a (D₁ k) (r.comp (cmOld B k)) P₀ U₀ Ω₀ b')) ∧
    OldAtSite (Δ := Factors X.WeightIndex Ω₀ p b') X η r (fun k ↦ cmOld B k (X.away k).τ) P₀ U a (MonoidHom.inr _ Ω₀)


variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {R₀ : Representatives A (GoodIndex ρ V₀)}
    {T₀ : CompactPoints A} {hv : ContainsP V₀ p}

omit [IsTopologicalRing F] in
theorem TransferOnComponents.to_level [CharZero F] :
    Restriction (TransferOnComponents T₀ b' B₀ κ θ j S₀ τ₀ D₁ η hv R₀)
      (TransferBefore A b' B₀ κ θ j S₀ τ₀ D₁ η hv R₀) := by
  intro Y _ E a P' U R' r α hl hn H
  obtain ⟨⟨W,hr,hw⟩,hord,hold⟩ := H
  refine ⟨⟨W,hr,fun i ↦ ⟨(hw i).1.model hl hn,(hw i).2⟩⟩,?_,hold.model j hl hn⟩
  intro k
  obtain ⟨D⟩ := hord k
  exact D.model j hl hn

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TransportHodgeLabels
section



/-! # Weights of one automorphic form at different coefficient identifications -/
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

open scoped Classical
variable [CharZero C] [CharZero Ω] {a : (K →ₐ[ℚ] C) → ι → ℤ}
    {b : (K →ₐ[ℚ] Ω) → ι → ℤ} {d : (K →ₐ[ℚ] C) → ℤ} {q : ℕ}
    {ψ : Ideals K →* Cˣ}
namespace Form

def Matches (f : C ≃+* Ω) (a : (K →ₐ[ℚ] C) → ι → ℤ) (b : (K →ₐ[ℚ] Ω) → ι → ℤ) :=
  Hodge.SameWeights a (b ∘ axes K f)

variable {f}

omit [LinearOrder ι] [Fintype ι] in
theorem Matches.twist (h : Matches f a b) (d : (K →ₐ[ℚ] Ω) → ℤ) :
    Matches f (translate a (d ∘ axes K f)) (translate b d) := by
  intro φ
  obtain ⟨σ,hσ⟩ := h φ
  exact ⟨σ,fun i ↦ congrArg (· + d (axes K f φ)) (hσ i)⟩

omit [LinearOrder ι] in
theorem Matches.zero (h : Matches f a b) (hb : weightZero b) : weightZero a := by
  intro φ
  obtain ⟨σ,hσ⟩ := h φ
  obtain ⟨t,ht⟩ := hb (axes K f φ)
  refine ⟨σ.symm.trans t,fun i ↦ ?_⟩
  have he := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply] at he
  exact he.trans (ht _)

omit [LinearOrder ι] in
theorem Matches.total (h : Matches f a b) :
    totalWeight a ∘ axes K f.symm = totalWeight b := by
  funext φ
  obtain ⟨σ,hσ⟩ := h ((axes K f).symm φ)
  refine Finset.sum_equiv σ.symm (by simp) ?_
  intro i _
  simpa only [Equiv.apply_symm_apply,Function.comp_apply] using hσ (σ.symm i)

variable [CharZero E] [IsAlgClosed E] {κ : ℤ_[p] →+* E}

theorem compare (ht : Hodge.TateVanishing.{u}) (h : Hodge.graded κ i T a)
    (h' : Hodge.graded κ j T b) (e : ∀ x, f (i x) = j x) : Matches f a b := by
  apply Hodge.graded.same ht h
  obtain ⟨_,D,hD⟩ := h'
  refine ⟨h.1,D,fun τ ↦ ?_⟩
  have he : axes K f (Hodge.label i τ) = Hodge.label j τ := by
    ext x
    exact e _
  rw [Function.comp_apply,he]
  exact hD τ

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.MoveCentralFormula
section


/-! # Transport of the central character and finite twists -/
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

open scoped Classical
variable [CharZero C] [CharZero Ω] {a : (K →ₐ[ℚ] C) → ι → ℤ}
    {b : (K →ₐ[ℚ] Ω) → ι → ℤ} {d : (K →ₐ[ℚ] C) → ℤ} {q : ℕ}
    {ψ : Ideals K →* Cˣ}
namespace Form

variable {f}

theorem central (h : CentralAt i T a) (e : ∀ x, f (i x) = j x) (w : Matches f a b) :
    CentralAt j T b := by
  obtain ⟨q,hq,δ,hd,S,hS,hs⟩ := h
  refine ⟨q,hq,push f δ,w.total ▸ infinity f hd,S,hS,fun z hz ↦ ?_⟩
  exact (e _).symm.trans (congrArg f (hs z hz))

omit [CharZero C] [CharZero Ω] in
theorem move_twist (π : ParameterData K ι C) (f : C ≃+* Ω) (ψ : Ideals K →* Ωˣ) :
    (π.twisted (IdealValues (push f.symm ψ))).move f = (π.move f).twisted (IdealValues ψ) := by
  unfold ParameterData.twisted ParameterData.move
  congr 1
  funext v
  rw [map_mul,push_value,f.apply_symm_apply]

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ComplexCuspForms
section



/-! # Complex-valued cuspidal parameters with labelled infinity type -/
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

open Ordinary OrderedFlag
namespace Form

/-- Finite and infinite parameters of complex cuspidal representations.
    The field C is a copy of the complex numbers in the working universe.
    The CM predicate includes polarization and regular algebraicity.
    The totally real predicate uses weight zero. -/
structure Catalogue.{a} where
  C : Type a
  [field : Field C]
  [zero : CharZero C]
  [closed : IsAlgClosed C]
  complex : C ≃+* ℂ
  cm : ∀ {H K ι : Type a} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra H K] [Fintype ι] [LinearOrder ι],
    FieldView H K → ParameterData K ι C → ((K →ₐ[ℚ] C) → ι → ℤ) → Prop
  real : ∀ {K ι : Type a} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ParameterData K ι C → Prop

attribute [instance] Catalogue.field Catalogue.zero Catalogue.closed

namespace Catalogue
variable (B : Catalogue.{u})

def cusp [CharZero Ω] (Q : FieldView H K) (π : ParameterData K ι Ω)
    (b : (K →ₐ[ℚ] Ω) → ι → ℤ) : Prop :=
  ∃ (f : B.C ≃+* Ω) (π₀ : ParameterData K ι B.C) (a : (K →ₐ[ℚ] B.C) → ι → ℤ),
    B.cm Q π₀ a ∧ π₀.move f = π ∧ Matches f a b

def parameters : Parameters.{u} where
  coefficients := AlgebraicComparison
  graded := Hodge.graded
  cusp := B.cusp

def Twist : Prop :=
  ∀ {H K ι : Type u} [Field H] [NumberField H] [Field K] [NumberField K] [Algebra H K]
    [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {π : ParameterData K ι B.C} {a : (K →ₐ[ℚ] B.C) → ι → ℤ}
    {b : (K →ₐ[ℚ] B.C) → ℤ} {q : ℕ} {ψ : Ideals K →* B.Cˣ},
    B.cm Q π a → q ≠ 0 → InfinityType q b ψ →
    B.cm Q (π.twisted (IdealValues ψ)) (translate a b)

theorem twist (h : B.Twist) : B.parameters.twist := by
  intro H K ι Ω _ _ _ _ _ _ _ _ _ _ Q π a b q ψ hπ hq hψ
  obtain ⟨f,P,A,hP,rfl,hw⟩ := hπ
  exact ⟨f,_,_,h hP hq (infinity f.symm hψ),move_twist P f ψ,hw.twist b⟩

end Catalogue

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ComplexCompanions
section


/-! # Galois companions with complex-valued parameters -/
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

open Ordinary OrderedFlag
namespace Form
namespace Catalogue
variable (B : Catalogue.{u})

def Galois (A : Spectra.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {H K ι E : Type u} [Field H] [NumberField H]
    [Field K] [NumberField K] [Algebra H K] [Fintype ι] [LinearOrder ι]
    [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
    {Q : FieldView H K} {π : ParameterData K ι B.C} {a : (K →ₐ[ℚ] B.C) → ι → ℤ}
    {i : ℤ_[p] →+* E} {j : E →+* B.C},
    AlgebraicComparison i j → B.cm Q π a → weightZero a →
    ∃ T : GK K →* GL ι E, AutomorphicAt π p j T ∧ CentralAt j T a ∧
      (RegularAt π p → A.polarized.attached Q i T)

theorem galois {A : Spectra.{u}} (h : B.Galois A) : B.parameters.galois A := by
  intro p _ H K ι E Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q π a i j hi hπ ha
  obtain ⟨f,P,b,hP,rfl,hw⟩ := hπ
  have he : ∀ x, f ((f.symm.toRingHom.comp j) x) = j x := fun x ↦ f.apply_symm_apply (j x)
  obtain ⟨T,ht,hc,hr⟩ := h (AlgebraicComparison.move f.symm hi) hP (hw.zero ha)
  exact ⟨T,ht.move f he,central hc he hw,fun h ↦ hr (ParameterData.regular f h)⟩

end Catalogue

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ComplexPotentialAutomorphy
section


/-! # Automorphy expressed by a single complex representation -/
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

open Ordinary OrderedFlag
namespace Form
namespace Catalogue
variable (B : Catalogue.{u})

open Crystalline

/-- The complex representation supplied by potential automorphy,
    retaining only the unramified traces, local monodromy away from p
    and labelled Hodge numbers. -/
def realized [CharZero E] [IsAlgClosed E] (κ : ℤ_[p] →+* E) (T : GK K →* GL ι E) : Prop :=
  ∀ {H : Type u} [Field H] [NumberField H] [Algebra H K] (Q : FieldView H K),
    RealBase H → Nonreal K → finrank H K = 2 →
    ∃ (j : E ≃+* B.C) (π : ParameterData K ι B.C) (a : (K →ₐ[ℚ] B.C) → ι → ℤ),
      B.cm Q π a ∧ CompatibleAt π p j.toRingHom T ∧ Hodge.graded κ j.toRingHom T a

def automorphy : Automorphy.{u} where
  automorphic κ j W _ := B.realized (j.comp ((inc _).comp κ)) (scalarExtension j W)

theorem recognition (Φ : Rings.{u}) (ht : Hodge.TateVanishing.{u}) :
    B.parameters.recognition (theory Φ B.automorphy) := by
  intro p _ H K ι E Ω _ _ _ _ _ _ _ _ _ _ _ _ _ V _ κ j W d Q i a hr hn hd hw ha
  obtain ⟨j',π,b,hπ,hc,hb⟩ := hw Q hr hn hd
  let f := j'.symm.trans (RingEquiv.ofBijective i ha.1)
  have he : ∀ x, f (j'.toRingHom x) = i x := fun x ↦ congrArg i (j'.symm_apply_apply x)
  exact ⟨_,⟨f,π,b,hπ,rfl,compare ht hb ha he⟩,hc.move f he⟩

theorem laws (Φ : Rings.{u}) {A : Spectra.{u}} (ht : Hodge.TateVanishing.{u})
    (h : B.Twist) (g : B.Galois A) :
    ParameterLaws B.parameters (theory Φ B.automorphy) A :=
  ⟨B.recognition Φ ht,B.twist h,B.galois g⟩

end Catalogue

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.NormalizedSatakePowers
section




/-! # Normalized Satake matrices and the power sums of good Frobenii -/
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

open OrderedFlag Coefficient BaseChange
namespace Form
namespace Normalized
variable [IsAlgClosed C] {U : Place K → Matrix ι ι C}
    {κ : ℤ_[p] →+* E} {P : Packet K (Fintype.card ι)}

variable {A : Matrix ι ι E}

def PolynomialAt (i : E →+* C) (A : Matrix ι ι E) (N : Matrix ι ι C) : Prop :=
  Polynomial.map i A.charpoly = N.charpoly

theorem PolynomialAt.powers (h : PolynomialAt i A N) (m : ℕ) :
    i (A ^ m).trace = (N ^ m).trace := by
  have hc : (i.mapMatrix A).charpoly = N.charpoly := by
    rw [RingHom.mapMatrix_apply,Matrix.charpoly_map]
    exact h
  have ht : i (A ^ m).trace = (i.mapMatrix (A ^ m)).trace := by
    simp [Matrix.trace]
  rw [ht, map_pow, Matrix.trace_eq_sum_roots_charpoly,
    Matrix.trace_eq_sum_roots_charpoly (N ^ m), Patch.spectral_powers hc]

omit [IsAlgClosed C] in
theorem PolynomialAt.det (h : PolynomialAt i A N) : i A.det = N.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff,Matrix.det_eq_sign_charpoly_coeff,
    ← show Polynomial.map i A.charpoly = N.charpoly from h,Polynomial.coeff_map,
    map_mul,map_pow,map_neg,map_one]

def Coefficients (i : E →+* C) (T : GK K →* GL ι E) (U : Place K → Matrix ι ι C) :=
  AtGood fun z : Frobenius K ↦ Primes.Unramified T z.v ∧ PolynomialAt i (T z.φ⁻¹).val (U z.v)

def Values (U : Place K → Matrix ι ι C) (π : ParameterData K ι C) :=
  AtGood fun z : Frobenius K ↦ (U z.v).trace = π.value z.v

def PowerSums (e : C ≃+* ℂ) (U : Place K → Matrix ι ι C) (P : Packet K (Fintype.card ι)) :=
  AtGood fun z : Frobenius K ↦ ∀ m : ℕ, 0 < m → P.powerSum z.v m = e ((U z.v)^m).trace

omit [NumberField K] in
theorem Coefficients.traces (h : Coefficients i T U) (hπ : Values U π) :
    AtGood (fun z : Frobenius K ↦ i (T z.φ⁻¹).val.trace = π.value z.v) := by
  obtain ⟨S,hS,hg⟩ := AtGood.pair h hπ
  refine ⟨S,hS,fun z hz ↦ ?_⟩
  obtain ⟨⟨_,hc⟩,ht⟩ := hg z hz
  simpa only [pow_one,ht] using hc.powers 1

end Normalized

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeilRestrictionAtPlaces
section




/-! # The inertial and monodromy parts of local restriction -/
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

open Dwork.Hecke Conjugation
namespace Satake

namespace Data
variable {R : Data N n} {T : Data K n}
    {s : N ≃ₐ[ℚ] N} {t : K ≃ₐ[ℚ] K}

/-- Only the displayed consequences of restriction of the Weil–Deligne
parameter at every finite place will be used. -/
structure Restriction (Z : FieldView N K) (R : Data N n) (T : Data K n) : Prop where
  good : R.transfer T
  finitePart : ∀ v w (hw : Above w v), ∃ b : GL (Fin n) ℂ, ∀ g : Primes.inertia w,
    T.finitePart.act v w hw g =
      b * R.finitePart.act _ _ (Z.above_below hw) (inertiaMap Z w g) * b⁻¹
  operator : ∀ v, Transport (R.monodromy (Reduction.below N v)) (T.monodromy v)

theorem Restriction.strong (h : Restriction Z R T) : Strong Z R.packet T.packet :=
  ⟨powers h.good,h.finitePart⟩

omit [Fact p.Prime] in
theorem Restriction.level (h : Restriction Z R T) (hR : R.full p) : T.full p :=
  fun v hv ↦ (h.operator v).full (hR _ ((FieldView.residue_below v p).mpr hv))

/-- The unramified local parameters of a finite-order twist and the
invariance of monodromy up to choice of basis and normalization. -/
structure Twist (R U : Data N n) (χ : GK N →* ℂˣ) : Prop where
  good : AtGood fun z : Frobenius N ↦ (U.good z.v).val.charpoly =
    ((χ z.φ⁻¹).val • (R.good z.v).val).charpoly
  operator : ∀ v, Transport (R.monodromy v) (U.monodromy v)

omit [Fact p.Prime] [NumberField N] in
theorem Twist.level {U : Data N n} {χ : GK N →* ℂˣ} (h : Twist R U χ)
    (hR : R.full p) : U.full p :=
  fun v hv ↦ (h.operator v).full (hR v hv)

end Data

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.AbsenceOfSelfTwist
section



/-! # Detecting absence of an automorphic self-twist on unramified polynomials -/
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

open Dwork.Hecke Conjugation
namespace Satake

namespace Data
variable {R : Data N n} {T : Data K n}
    {s : N ≃ₐ[ℚ] N} {t : K ≃ₐ[ℚ] K}

variable {χ : GK N →* ℂˣ}

def FixedPolynomial (R : Data N n) (χ : GK N →* ℂˣ) : Prop :=
  AtGood fun z : Frobenius N ↦ ((χ z.φ⁻¹).val • (R.good z.v).val).charpoly =
    (R.good z.v).val.charpoly

omit [NumberField N] in
theorem fixed (h : R.FixedPolynomial χ) : FixedBy R.packet χ := by
  obtain ⟨S,hS,hs⟩ := h
  haveI : Nonempty (Fin n) := ⟨⟨0,R.positive⟩⟩
  refine ⟨S,hS,fun z hz ↦ ?_⟩
  have ht := TracePairing.powers_of_characteristic (hs z hz) 1
  rw [TracePairing.scalar_trace,pow_one] at ht
  exact ht

theorem local_character (he : χ.ker = Z.emb.range) : IsLocallyConstant χ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hi : Continuous fun y : GK N ↦ y * x⁻¹ := continuous_id.mul continuous_const
  have ho : IsOpen (χ.ker : Set (GK N)) := he.symm ▸ Z.opened
  have h := (ho.preimage hi).mem_nhds (x := x)
    (show x * x⁻¹ ∈ χ.ker by rw [mul_inv_cancel]; exact χ.ker.one_mem)
  refine Filter.Eventually.mono h ?_
  intro y hy
  have hh := MonoidHom.mem_ker.mp (show y * x⁻¹ ∈ χ.ker from hy)
  rwa [map_mul,map_inv,mul_inv_eq_one] at hh

def NoTwist (Z : FieldView N K) (R : Data N n) : Prop :=
  ∃ χ : GK N →* ℂˣ, IsLocallyConstant χ ∧ χ.ker = Z.emb.range ∧ ¬ R.FixedPolynomial χ

theorem excludes (h : ∃ χ : GK N →* ℂˣ, χ.ker = Z.emb.range ∧ ¬ FixedBy R.packet χ) :
    NoTwist Z R := by
  obtain ⟨χ,he,hn⟩ := h
  exact ⟨χ,local_character he,he,fun hw ↦ hn (fixed hw)⟩

end Data

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ComplexLocalCatalogue
section






/-! # Complex weight-zero spectra before imposing any prime-dependent local condition -/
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

open Dwork.Hecke Conjugation
namespace Satake

/-- The real predicate parametrizes self-dual regular algebraic cuspidal
representations. The CM predicate parametrizes polarized cuspidal
representations. The last predicate records conjugate self-duality. All
three concern weight zero and are independent of the coefficient prime. -/
structure Catalogue.{a} where
  real : ∀ {N : Type a} [Field N] [NumberField N] {n : ℕ}, Data N n → Prop
  polarized : ∀ {L N : Type a} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {n : ℕ}, FieldView L N → Data N n → Prop
  csd : ∀ {L N : Type a} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {n : ℕ}, FieldView L N → Data N n → Prop

namespace Catalogue
variable (S : Catalogue.{u}) {R : Data N n} {T : Data K n}

def allForms : OtherSpectra.{u} where
  real := fun {_} _ _ p {_} P ↦ ∃ R, S.real R ∧ R.full p ∧ R.packet = P
  polarized := fun {_ _} _ _ _ _ _ Q p {_} P ↦
    ∃ R, S.polarized Q R ∧ R.full p ∧ R.packet = P

def cmForms : Packets.{u} where
  cusp := fun {_ _} _ _ _ _ _ Q p {_} P ↦
    ∃ R, S.polarized Q R ∧ S.csd Q R ∧ R.full p ∧ R.packet = P

theorem includes : S.allForms.includes S.cmForms := by
  rintro L N _ _ _ _ _ p _ n Q P ⟨R,hr,_,hf,he⟩
  exact ⟨R,hr,hf,he⟩

structure DualityLaws (S : Catalogue.{u}) : Prop where
  real : ∀ {N : Type u} [Field N] [NumberField N] {n : ℕ} (R : Data N n),
    Completions.RealBase N → S.real R → R.dual AlgEquiv.refl
  test : ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {n : ℕ} (Q : FieldView L N) (R : Data N n) (s : N ≃ₐ[ℚ] N),
    CM Q → ActsAsConjugation s → S.polarized Q R → (S.csd Q R ↔ R.dual s)

theorem multiplicity (E : Arithmetic.{u}) (h : S.DualityLaws) :
    S.allForms.cmCriterion S.cmForms := by
  rintro L N ι _ _ _ _ _ _ _ p _ Q P s hQ hs ⟨R,hr,hp,rfl⟩
  have hi : Nonempty ι := Fintype.card_pos_iff.mp R.positive
  exact ⟨hi,R.indexed,R.index_presents,fun he ↦ ⟨R,hr,
    (h.test Q R s hQ hs hr).mpr (R.from_indexed E he),hp,rfl⟩⟩

end Catalogue

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.StrongCyclicInput
section


/-! # Prime cyclic base change and twisting before imposing Steinberg type -/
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

open Dwork.Hecke Conjugation
namespace Satake

namespace Catalogue
variable (S : Catalogue.{u}) {R : Data N n} {T : Data K n}

/-- In the two base change assertions the target is required to be
polarized. Neither conjugate self-duality nor a Steinberg condition is
part of the target assertion. The rank is the same at every place. -/
structure Operations (S : Catalogue.{u}) : Prop where
  twist : ∀ {N L : Type u} [Field N] [Field L] [NumberField N] [NumberField L] [Algebra L N]
    {n : ℕ} (Q : FieldView L N) (R : Data N n) (χ : GK N →* ℂˣ),
    S.polarized Q R → IsLocallyConstant χ →
    ∃ U, S.polarized Q U ∧ Data.Twist R U χ
  quadratic : ∀ {N K : Type u} [Field N] [NumberField N] [Field K] [NumberField K] [Algebra N K]
    {n : ℕ} (Z : FieldView N K) (R : Data N n),
    CM Z → S.real R → Data.NoTwist Z R →
    ∃ T, S.polarized Z T ∧ Data.Restriction Z R T
  cyclic : ∀ {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K]
    [Algebra A K] [IsGalois N K] {n : ℕ} (Q : FieldView L N)
    (W : FieldView A K) (Z : FieldView N K) (R : Data N n), CM Q → CM W →
    S.polarized Q R → S.csd Q R →
    (finrank N K = 1 ∨ ((finrank N K).Prime ∧ Data.NoTwist Z R)) →
    ∃ T, S.polarized W T ∧ Data.Restriction Z R T

theorem twists (h : S.Operations) : S.allForms.finiteTwist := by
  rintro N L _ _ _ _ _ n p _ Q P χ ⟨R,hr,hp,rfl⟩ hc
  obtain ⟨T,ht,hT⟩ := h.twist Q R χ hr hc
  exact ⟨R.positive,T.packet,R.good,T.good,⟨T,ht,hT.level hp,rfl⟩,R.presents,T.presents,hT.good⟩

end Catalogue

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CyclicPreservesSteinberg
section


/-! # Preservation of conjugate self-duality and Steinberg type at every coefficient prime -/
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

open Dwork.Hecke Conjugation
namespace Satake

namespace Catalogue
variable (S : Catalogue.{u}) {R : Data N n} {T : Data K n}

theorem quadratic (h : S.Operations) (j : S.DualityLaws) :
    S.allForms.quadratic S.cmForms := by
  rintro N K _ _ _ _ _ p _ n Z P hz _ ⟨R,hr,hp,rfl⟩ he
  obtain ⟨T,ht,hT⟩ := h.quadratic Z R hz hr (Data.excludes he)
  obtain ⟨t,ht'⟩ := cm_involution hz.real hz.imaginary hz.degree
  have hu := Data.change_dual (real_id hz.real) ht' (j.real R hz.real hr) hT.good
  have hc := (j.test Z T t hz ht' ht).mpr hu
  exact ⟨T.packet,⟨T,ht,hc,hT.level hp,rfl⟩,hT.strong⟩

theorem cyclic (h : S.Operations) (j : S.DualityLaws) : S.cmForms.strongChange := by
  rintro K L N A _ _ _ _ _ _ _ _ _ _ _ _ p _ n Q W Z P hq hw _ ⟨R,hr,hd,hp,rfl⟩ he
  obtain ⟨T,ht,hT⟩ := h.cyclic Q W Z R hq hw hr hd
    (he.imp_right (fun ha ↦ ⟨ha.1,Data.excludes ha.2⟩))
  obtain ⟨s,hs⟩ := cm_involution hq.real hq.imaginary hq.degree
  obtain ⟨t,ht'⟩ := cm_involution hw.real hw.imaginary hw.degree
  have hu := Data.change_dual hs ht' ((j.test Q R s hq hs hr).mp hd) hT.good
  have hc := (j.test W T t hw ht' ht).mpr hu
  exact ⟨T.packet,⟨T,ht,hc,hT.level hp,rfl⟩,hT.strong⟩

end Catalogue

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SemisimplePacketLattice
section






/-! # Identifying the semisimple representation of a packet with an integral realization -/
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


variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

omit [NumberField N] in
theorem lattice_semisimple [IsAlgClosed E] (C : AdicField (j.comp ((inc V).comp κ)))
    (hs : Semisimple s.range) (hb : ∀ g, B * scalarExtension j r g * B⁻¹ = s g) :
    Semisimple (scalarExtension (base V) r).range := by
  obtain ⟨_,e,he,_⟩ := C.comparison
  apply TraceCriterion.transport e.symm B _ hs
  have hf : ∀ x, e.symm (base V x) = j x := fun x ↦ by rw [← he,e.symm_apply_apply]
  intro g
  have hh : GeneralLinearGroup.map e.symm.toRingHom (scalarExtension (base V) r g) =
      scalarExtension j r g := by
    ext i k
    exact hf _
  rw [hh,hb]

omit [Fact p.Prime] in
theorem Attached.identify (h : Attached c P t)
    (hC : Chebotarev N) (hr : Matches c P r) (hs : Semisimple (scalarExtension (base V) r).range) :
    ∃ R : GL ι (Closure V.D), ∀ g, R * scalarExtension (base V) r g * R⁻¹ = t g := by
  exact TraceCriterion.conjugate hs h.semi (hr.all h hC)

end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FilteredPacketModels
section


/-! # Using the filtered comparison for one semisimple model of each packet -/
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


def Packets.filteredAt (D : Packets.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    (Q : FieldView L N) (P : Packet N (Fintype.card ι)),
    2 ≤ Fintype.card ι → D.cusp Q p P →
    ∀ (V : Curves.Valuation.{u} p) [CharZero V.D] (κ : ℤ_[p] →+* V.D)
      (c : Coefficient.Comparison V.D), ∃ t : GK N →* GL ι (Closure V.D),
      Attached c P t ∧
      ∀ v : atPrime N p, ∀ w, Above w v.val →
        Nonempty (Steinberg.Data ((base V).comp ((inc V).comp κ)) t v.val w)

namespace OtherSpectra
variable {Y : OtherSpectra.{u}} {D : Packets.{u}}

theorem by_models (Y : OtherSpectra.{u}) (h : D.filteredAt)
    (H : ∀ (N : Type u) [Field N] [NumberField N], Chebotarev N) :
    (D.projections (Y.spectra D)).periodComparison := by
  intro p _ L N _ _ _ _ _ ι _ _ V _ Q κ r hn hr
  obtain ⟨E,_,_,_,_,_,j,s,⟨hE,hi,C,P,hP,a⟩,B,hB⟩ := hr
  obtain ⟨c,hc⟩ := a.matches_lattice hB
  obtain ⟨t,ht,hf⟩ := h Q P hn hP V κ c
  obtain ⟨R,hR⟩ := ht.identify (H N) hc (lattice_semisimple C hi hB)
  refine ⟨Closure V.D,inferInstance,base V,fun v w hw ↦ ?_⟩
  obtain ⟨d⟩ := hf v w hw
  refine ⟨d.localParameters.on_lattice R⁻¹ ?_⟩
  intro g
  change (R⁻¹ * t g).val = (scalarExtension (base V) r g * R⁻¹).val
  rw [← hR,← mul_assoc,inv_mul_cancel_left]

end OtherSpectra

end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end
