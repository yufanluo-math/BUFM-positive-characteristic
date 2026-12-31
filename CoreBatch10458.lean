import CoreBatch00558
import Extended755.E125
import CoreBatch00569
import CoreBatch10240
import CoreBatch10261
import CoreBatch00561
import CoreBatch10289
import CoreBatch10301
import CoreBatch10296
import CoreBatch10347
import CoreBatch10342
import CoreBatch10344
import CoreBatch00737
import CoreBatch10358
import CoreBatch10329
import CoreBatch10316
import CoreBatch10366
import CoreBatch10355


-- Extended755.E133
section



/-! # Finite Tate coefficients suffice for the duality input. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : LocalSymbols.{u}} {K : Type u} [Field K] [NumberField K]

open Sites Completions
structure FinitePairings (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : P.ClassTraces K, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], FinalArrow.ExactAtTwo I.finite.withReal.assembled.invariants p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.Infinite.Separate K p

theorem FinitePairings.cohomology (h : FinitePairings P K) : AllPairings P K :=
  ⟨h.finite,h.global,h.three,h.exactness,fun t p _ ↦ (h.cups t p).full⟩

theorem FinitePairings.cochain (h : FinitePairings P K) : ComplexPairings P K :=
  h.cohomology.cochain

end PlaceRing.DirectArtin
end BUFM.PositiveBG
end
end


-- Extended755.E140
section



/-! # Finite ring formulation of the compact duality input. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : LocalSymbols.{u}} {K : Type u} [Field K] [NumberField K]

open Sites Completions
structure RingPairings (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : P.ClassTraces K, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], FinalArrow.ExactAtTwo I.finite.withReal.assembled.invariants p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.FiniteRing.EachRing K p


theorem RingPairings.finiteTraces (h : RingPairings P K) : FinitePairings P K :=
  ⟨h.finite,h.global,h.three,h.exactness,fun t p _ ↦ (h.cups t p).separate⟩

theorem RingPairings.cochain (h : RingPairings P K) : ComplexPairings P K :=
  h.finiteTraces.cochain

end PlaceRing.DirectArtin
end BUFM.PositiveBG
end
end


-- Positive.PreservingTheOriginalDeterminantOrderOnTheInitialCMField
section




/-! # Restriction of the paired lattice on the full cyclotomic kernel already over the first CM field -/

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

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000

omit [NumberField M] [NumberField L] in
theorem PriorCM.retains (a : s.PriorCM I Q W₀) :
    let f := coeff (truncate U.D.D Y.lock.n)
      (PairedModel.matrix O (D.modelAny P) (D.conjugate c) η)
    ∀ g : D.A, epsilon F p (D.j g) = 1 →
      ∃ y : GK N, f (s.j y) = f g ∧ epsilon N p y = 1 := by
  letI : Algebra F N := Algebra.compHom N (algebraMap F M)
  letI : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq' rfl
  intro f g hg
  obtain ⟨y,z,hz,he,h₀⟩ := Y.prior.kept N (J.tower I) I a.first (fun _ ↦ rfl) g hg
  have h : z = s.j y := D.open_subgroup.injective (hz.trans (a.left y).symm)
  exact ⟨y,h ▸ he,h₀⟩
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

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000

omit [NumberField M] [NumberField L] in
theorem PriorCM.initial_order (a : s.PriorCM I Q W₀) :
    Avoidance.Preserves (parts (coarse (D.modelAny P) D.HAny))
      (subgroupValues (D.modelAny P) (D.conjugate c) η O D.HAny) Y.lock.n
      (fun y : (epsilon N p).ker ↦
        PairedModel.matrix O (D.modelAny P) (D.conjugate c) η (s.j y.val)) := by
  apply Avoidance.Retained.preserves Y.lock.reserve
  intro g
  obtain ⟨y,h,hχ⟩ := a.retains g.val g.property
  exact ⟨⟨y,hχ⟩,h⟩
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TheIntegralDiagonalChangeBetweenTwoInducingBases
section



/-! # Changing sections in an induced representation over a ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

namespace Integral
variable {G ι : Type u} {k : Type v} [Group G] [Fintype ι] [LinearOrder ι] [CommRing k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

variable {H : Type u} [Group H] {j : H →* G} {d : H}
    {s : Section σ c o} {t : Section (σ.comp j) d o}

def change (s : Section σ c o) (t : Section (σ.comp j) d o) (η : σ.ker →* kˣ) :
    GL ι k := basisChange 1 fun i ↦ η (adjust s t i)

theorem intertwine (s : Section σ c o) (t : Section (σ.comp j) d o) (η : σ.ker →* kˣ) (g : H) :
    (induce s η (j g)).val * (change s t η).val =
      (change s t η).val * (induce t (η.comp (under σ j)) g).val := by
  rw [col,col]
  change _ * columns 1 (fun i ↦ η (adjust s t i)) =
    columns 1 (fun i ↦ η (adjust s t i)) * _
  simp only [prod,mul_one,one_mul,Equiv.Perm.one_apply,MonoidHom.comp_apply]
  apply congrArg (columns (σ (j g)))
  funext i
  rw [← map_mul,← map_mul,cocycles]


theorem preserves_diagonal (s : Section σ c o) (t : Section (σ.comp j) d o)
    (η : σ.ker →* kˣ) (a : ι → k) : Commute (change s t η).val (Matrix.diagonal a) := by
  show columns 1 (fun i ↦ η (adjust s t i)) * Matrix.diagonal a = Matrix.diagonal a * columns 1 (fun i ↦ η (adjust s t i))
  ext i l
  rw [mul_diagonal,diagonal_mul]
  by_cases h : i=l
  · subst l
    exact mul_comm _ _
  · simp [columns,h]

theorem matrix_restriction (s : Section σ c o) (t : Section (σ.comp j) d o)
    (η : σ.ker →* kˣ) (g : H) :
    (induce s η (j g)).val = (change s t η).val *
      (induce t (η.comp (under σ j)) g).val * (change s t η)⁻¹.val := by
  rw [← intertwine,Units.mul_inv_cancel_right]

theorem unchanged_on_diagonal (s : Section σ c o) (t : Section (σ.comp j) d o)
    (η : σ.ker →* kˣ) (g : H) (a : ι → k)
    (h : (induce t (η.comp (under σ j)) g).val = Matrix.diagonal a) :
    (induce s η (j g)).val = Matrix.diagonal a := by
  rw [matrix_restriction s t,h,(preserves_diagonal s t η a).eq,Units.mul_inv_cancel_right]

end Integral
end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.TheOriginalIntegralWitnessAfterEveryRealExtensionWithTheSameReduction
section




/-! # Restriction preserves the given integral representation and alternating pairing -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 3200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

open Isometries DiagonalOrbit
variable {D : InductionSpectrum.{u}}

theorem witness_for_induction (H : D.CyclicLaws) (hK : RealBase K) (hl : 2 < ℓ)
    (he : Even (Fintype.card ι)) (a : Algebraic σ c o θ) (s : Section σ c o) :
    D.Witness (Integral.induce s θ) (Integral.pairing s (normPower ℓ (Fintype.card ι) K)) := by
  haveI : Nonempty ι := ⟨o⟩
  obtain ⟨hs,hp⟩ := a.polarization s he
  exact ⟨Fintype.card_pos,he,hs,hp,a.continuous s,a.ramification s,
    fun v ↦ a.split_at s v.char v.above,s.cuspidal H hK hl a⟩

theorem same_integral_witness (s : Section σ c o) (t : Section (σ.comp V.emb) d o)
    {J J' : GL ι ℤ_[ℓ]} (h : D.Witness (Integral.induce s θ) J)
    (h' : D.Witness (Integral.induce t (θ.comp (under σ V.emb))) J') :
    D.Witness ((Integral.induce s θ).comp V.emb) J := by
  have hr := Integral.matrix_restriction s t θ
  refine ⟨h.positive,h.even,h.skew,?_,?_,?_,?_,?_⟩
  · intro g
    rw [MonoidHom.comp_apply,h.pairing]
    change (powerCharacter _ (epsilon K ℓ (V.emb g))).val • J.val = _
    rw [V.cyclotomic]
    rfl
  · intro m
    exact (h.continuous m).comp_continuous V.continuous
  · obtain ⟨S,hS,hout⟩ := h'.conductor
    refine ⟨S,hS,?_⟩
    intro v hv w hw g hg
    apply Units.ext
    rw [MonoidHom.comp_apply,hr,hout v hv w hw g hg,Units.val_one,mul_one]
    exact (Integral.change s t θ).val_inv
  · intro v
    obtain ⟨a,ξ,hξ,hdiag⟩ := h'.localType v
    exact ⟨a,ξ,hξ,fun g ↦ Integral.unchanged_on_diagonal s t θ _ _ (hdiag g)⟩
  · have he : (fun g ↦ (((Integral.induce s θ).comp V.emb) g).val.trace) =
        fun g ↦ (Integral.induce t (θ.comp (under σ V.emb)) g).val.trace := by
      funext g
      rw [MonoidHom.comp_apply,hr,Matrix.trace_units_conj]
    rw [he]
    exact h'.unramifiedCusp

end SinglePlace.Induction
end BUFM.PositiveBG

end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 3200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

open Isometries DiagonalOrbit
variable {D : InductionSpectrum.{u}}

omit [Finite k] in
theorem witness_after_every_restriction (H : D.CyclicLaws) (hK : RealBase K) (hl : 2 < ℓ)
    (he : Even (Fintype.card ι)) (a : Algebraic σ c o θ) (s : Section σ c o)
    (V : FieldView K L) (hr : RealBase L)
    (h : ∀ g, ∃ x, s.induce (reduceChar k θ) (V.emb x) = s.induce (reduceChar k θ) g) :
    D.Witness ((Integral.induce s θ).comp V.emb)
      (Integral.pairing s (normPower ℓ (Fintype.card ι) K)) := by
  obtain ⟨φ,hc⟩ := a.infinity
  obtain ⟨d,ψ,hd,hc'⟩ := V.choose_lift hc hr
  obtain ⟨t⟩ := (s.orbit.restrict hd.square hc' (fun g ↦ by
    obtain ⟨y,hy⟩ := h g
    exact ⟨y,s.same_perm hy⟩)).exists_section
  have hrange := Section.range (s := s) (j := V.emb) (η := reduceChar k θ) h
  have ht := a.over V ⟨ψ,hd⟩ hc' hrange
  exact same_integral_witness s t (witness_for_induction H hK hl he a s)
    (witness_for_induction H hr hl he ht t)

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.TheUniformOrdinaryWitnessAndTheTwoFiniteQuotients
section





/-! # A single symplectic representation before all totally real extensions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 3200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

open Isometries DiagonalOrbit
variable {D : InductionSpectrum.{u}}

/-- One integral representation and one alternating form, chosen before
any totally real extension. Keeping the residual image alone suffices
for the weight-zero ordinary witness after base change. -/
theorem universal_induced_witness (r : RationalInertia.{u}) (a : Specializations.{u})
    (H : D.CyclicLaws) (hK : RealBase K) (hn : 0 < Fintype.card ι)
    (he : Even (Fintype.card ι)) (m B : ℕ) (hm : 0 < m) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), B < ℓ ∧ m ∣ ℓ-1 ∧
      2*(Fintype.card ι+1) < ℓ ∧
      ∃ (T : GK K →* GL ι ℤ_[ℓ]) (J : GL ι ℤ_[ℓ]), D.Witness T J ∧
      ∀ (k : Type u) [Field k] [Finite k] [CharP k ℓ],
        CyclotomicSimple ℓ (fun g ↦ GeneralLinearGroup.map (redRing k) (T g)) ∧
        ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (V : FieldView K L),
          RealBase L → (∀ g, ∃ x, GeneralLinearGroup.map (redRing k) (T (V.emb x)) =
            GeneralLinearGroup.map (redRing k) (T g)) → D.Witness (T.comp V.emb) J := by
  obtain ⟨Y⟩ := choose_indices r hK hn he
  obtain ⟨b,hb⟩ := place_bound r K
  obtain ⟨ℓ,hℓ,hlarge,hm',θ,hθ⟩ :=
    a hK Y m (B+b+2*(Fintype.card ι+1)) hm
  haveI := hℓ
  have h₀ : 2*(Fintype.card ι+1) < ℓ := by omega
  have h₁ : 2 < ℓ := by omega
  obtain ⟨s⟩ := Y.orbit.exists_section
  refine ⟨ℓ,hℓ,by omega,hm',h₀,Integral.induce s θ,_,
    witness_for_induction H hK h₁ he hθ s,?_⟩
  intro k _ _ _
  have hf := hb ℓ (by omega)
  constructor
  · have hdiag := hθ.separation (k := k) s h₀.le hf
    have htr := s.moves (reduceChar k θ) (Y.transitive hθ hf)
    simpa only [reduction] using cyclotomic hdiag htr
  · intro L _ _ _ V hr h
    apply witness_after_every_restriction (k:=k) H hK h₁ he hθ s V hr
    simpa only [reduction] using h

end SinglePlace.Induction
end BUFM.PositiveBG

end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 3200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

open Isometries DiagonalOrbit
variable {D : InductionSpectrum.{u}}

open InductionSpectrum

def PreservesTwoReductions (T : GK K →* GL ι ℤ_[ℓ])
    (k : Type u) [Field k] [CharP k ℓ] (V : FieldView K L) : Prop :=
  ∀ g, ∃ x, GeneralLinearGroup.map (redRing k) (T (V.emb x)) =
    GeneralLinearGroup.map (redRing k) (T g) ∧ epsBar L ℓ x = epsBar K ℓ g

omit [NumberField K] [NumberField L] [Finite k] in
theorem PreservesTwoReductions.simple {T : GK K →* GL ι ℤ_[ℓ]}
    (h : PreservesTwoReductions T k V)
    (hs : CyclotomicSimple ℓ (fun g ↦ GeneralLinearGroup.map (redRing k) (T g))) :
    CyclotomicSimple ℓ (fun g ↦ GeneralLinearGroup.map (redRing k) ((T.comp V.emb) g)) := by
  intro E _ f W hw
  apply hs E f W
  intro g x hx
  obtain ⟨y,hy,he⟩ := h g.val
  have hm : y ∈ (epsBar L ℓ).ker := MonoidHom.mem_ker.mpr
    (he.trans (MonoidHom.mem_ker.mp g.property))
  change f.mapMatrix (GeneralLinearGroup.map (redRing k) (T g.val)).val *ᵥ x ∈ W
  rw [← hy]
  exact hw ⟨y,hm⟩ x hx

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.TheSameOrdinaryCompanionForEveryRetainedResidualImage
section





/-! # A weight-zero companion for the restriction of the original symplectic representation -/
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

open InductionSpectrum
variable {k : Type u} [Field k] [CharP k ℓ]

theorem full_ordinary_witness (E₀ : Arithmetic.{u}) {J : GL ι ℤ_[ℓ]}
    (h : D.Witness t J)
    (hc : CyclotomicSimple ℓ (fun g ↦ GeneralLinearGroup.map (redRing k) (t g))) :
    D.OrdinaryWitness t :=
  ⟨h.positive,h.even,h.continuous,h.conductor,h.localType,
    fun _ _ i hi ↦ lift_simple E₀ hc i hi,h.unramifiedCusp,h.powers⟩

/-- An integral auxiliary representation over the original field,
with an ordinary companion for its actual restriction to every indicated
totally real extension. Only the two reductions have to be preserved. -/
theorem all_real_extensions (E₀ : Arithmetic.{u}) (r : RationalInertia.{u})
    (a : Induction.ReciprocityLaws.{u}) (a' : Induction.EmbeddedPrimes) (H : D.CyclicLaws)
    (hd : S.Top D) (hm : S.Multiplicity) (hg : RealComparison B A)
    (hK : RealBase K) (hn : 0 < Fintype.card ι) (he : Even (Fintype.card ι))
    (m b₀ : ℕ) (hp : 0 < m) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), b₀ < ℓ ∧ m ∣ ℓ-1 ∧
      2*(Fintype.card ι+1) < ℓ ∧
      ∃ (T : GK K →* GL ι ℤ_[ℓ]) (J : GL ι ℤ_[ℓ]), D.Witness T J ∧
      ∀ (k : Type u) [Field k] [Finite k] [CharP k ℓ],
        CyclotomicSimple ℓ (fun g ↦ GeneralLinearGroup.map (redRing k) (T g)) ∧
        ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (V : FieldView K L),
          RealBase L → PreservesTwoReductions T k V →
            D.Witness (T.comp V.emb) J ∧ D.OrdinaryWitness (T.comp V.emb) ∧
            ∀ {R : Curves.Valuation.{u} ℓ} [CharZero R.D] (α : ℤ_[ℓ] →+* R.D),
              Nonempty (Companion (V₁:=R) S α (T.comp V.emb)) := by
  obtain ⟨ℓ,hℓ,hb,hmod,hlarge,T,J,hT,hs⟩ :=
    universal_induced_witness r (specializations_from_ideles a a') H hK hn he m b₀ hp
  haveI := hℓ
  refine ⟨ℓ,hℓ,hb,hmod,hlarge,T,J,hT,?_⟩
  intro k _ _ _
  obtain ⟨hi,hv⟩ := hs k
  refine ⟨hi,?_⟩
  intro L _ _ _ V hr h
  have h₁ := hv V hr (fun g ↦ by obtain ⟨x,hx,_⟩ := h g; exact ⟨x,hx⟩)
  have h₂ := full_ordinary_witness E₀ h₁ (h.simple hi)
  refine ⟨h₁,h₂,?_⟩
  intro R _ α
  exact companion (E₀.fields.split L) hd hm hg h₂ hr (by omega) α

end Seed
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AllTheSpecifiedCompletionsContainThePrimaryRoots
section



/-! # Primitive roots in the fraction fields of the actual completed rings -/

noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
open Primes.Catalogue Primes.Catalogue.FullSpace
open RationalSet Reduction.Avoidance
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 280000
namespace Completions
variable {L A : Type u} [Field L] [Field A] [NumberField L] [NumberField A]
    [Algebra L A] {p b t m D n h : ℕ} [Fact p.Prime] {d : Set ℕ}
    {R : FieldView L A} {U : OpenNormalSubgroup (GK L)} {B : AlgebraicField L}
    {T : Type u} [Fintype T]
open PlaceRing.DirectArtin.AlgebraicUnits
omit [NumberField L] in
theorem Specification.completed_roots (s : Specification R U d p t D b h)
    {v : Place A} (hv : v ∈ atField A d) :
    ∃ ζ : FractionRing (PlaceRing.O v), IsPrimitiveRoot ζ (p^2) := by
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨C⟩ := chart_exists hw
  exact AtCoefficient.Demushkin.primitive_local C hw
    (s.mu v hv hw (k:=2) (by decide) le_rfl)
end Completions
end BUFM.PositiveBG

end
end


-- Positive.DefiniteLevels
section



/-! # Level data on the definite group independent of the initial linear-group representation -/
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
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000

open DescentPrime Reduction
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] {J : FieldView K K'}
    {u : Auxiliary ρ S p} {D' : Definite J (Fintype.card ι)}
    {B : cmGroup ρ → Matrix ι ι D₀.D}
    {W₀ : C₀.Shape} {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

variable [TopologicalSpace D₀.D] [CompactSpace D₀.D] [T2Space D₀.D] [IsTopologicalRing D₀.D] 
    [Nonempty ι] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic D₀.D F] [T2Space F]
    {M : SplitComponents ι D'} {hs : ContainsP S p}
inductive DefiniteLevels (N : Marking L p ρ C hS A) [DecidableEq N.J]
    (B₀ : Primes.Ground L p ρ) (s₀ : GK K →* Point e ψ)
    (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ) (D₁ : ∀ k, UnitScalars S₀ τ₀ k)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ)
    (M : SplitComponents ι D') (j : ℂ ≃+* F) (hs : ContainsP S p) : Prop
  | forms {A₁ X₁ Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀]
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (η : Ω₀ →* D₀.Dˣ)
    (hΩ : IsPGroup p Ω₀)
    (T₀ : CompactPoints A₁) [NonarchimedeanGroup T₀.H] (C₀ : Grid.{u}) [MulAction C₀.GroupAt A₁]
    [Fintype C₀.V] [Nonempty C₀.ι] {W₀ : C₀.Shape}
    [TopologicalSpace C₀.GroupAt] [IsTopologicalGroup C₀.GroupAt]
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive)
    {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}
    (he : CompactPoints.OrdinaryLevel c₀ W₀ R₀ P₁ U₀)
    (hb : CompactPoints.Box c₀ U₀ (allFactors W₀.K) V)
    (hf : letI := T₀.act
          M.Factorization S p W₀ V j R₀ P₁)
    (hd : BaseModels L T₀ R₀ U₀ κ hs j)
    {u₀ : ℕ} (ht : ProductTransfers T₀ C₀ R₀ P₁ κ θ j hs B₀ S₀ τ₀ D₁ η u₀)

omit [NumberField K'] in
theorem DefiniteLevels.for_initial (hi : Function.Injective (algebraMap D₀.D F))
    (hc : Continuous (algebraMap D₀.D F))
    {π : D'.linear} (hg : M.Initial S B j π)
    (hl : DefiniteLevels N B₀ s₀ S₀ τ₀ D₁ κ θ M j hs) :
    AutomorphicLevels N B₀ s₀ S₀ τ₀ D₁ κ θ B M := by
  cases hl with
  | forms R₀ P₁ η hΩ T₀ C₀ hp he hb hf hd ht =>
    obtain ⟨W,hw⟩ := he.level.decomposition j
    exact .forms R₀ P₁ η j hi hc hΩ T₀ C₀ hp he hb hf hg hs
      (hd.decomposition hw he.level) (ht.smooth.spaces hw).spectral

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.JointAdeles
section



/-! # Finite image from the adelic spectrum and its local comparisons -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.DemushkinTheorem.{u}) (T : Completions.SolubleLaws.{u})
    (Y : BaseChange.OtherSpectra.{u}) (Ψ : BaseChange.Packets.{u})
    (hi : Y.includes Ψ) (hq : Y.quadratic Ψ) (ht : Y.twists) (hu : Y.uniqueness Ψ)
    (hk : Ψ.filtered) (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (R₁ : PlaceRing.ReciprocitySystem.{u}) (hL : D.adeles R₁ E) (hd : D.classical) (hr : Ψ.langlands D)

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws (Hodge.parameters B) Λ (Ψ.projections (Y.spectra Ψ)))
    (hc : (Hodge.parameters B).characters) (g : CharacterPair.Families Λ (Hodge.parameters B))
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting)
    (r' : R.galois (Hodge.parameters B) (Ψ.projections (Y.spectra Ψ)))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) (Hodge.parameters B))
    (M : Specialization.Approximation.{u})

include L T hi hq ht hu hk h₂ A S T₀ h hc g c r r' I e M hL hd hr

theorem torsion_from_adeles : Torsion.{u,u} :=
  torsion_from_hyperspecial E L T Y Ψ hi hq ht hu hk h₂ D hL.levels hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M

theorem away_from_adeles : Unramified.{u,u} :=
  away (torsion_from_adeles E L T Y Ψ hi hq ht hu hk h₂ D R₁ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_adeles : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_adeles E L T Y Ψ hi hq ht hu hk h₂ D R₁ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end
