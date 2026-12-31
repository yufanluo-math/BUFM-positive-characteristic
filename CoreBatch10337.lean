import CoreBatch10329
import CoreBatch10331
import CoreBatch10334
import CoreBatch10323
import CoreBatch00743
import CoreBatch10275
import CoreBatch10289
import CoreBatch10320
import CoreBatch00296
import CoreBatch10297
import CoreBatch10272


-- Positive.FullLevels
section



/-! # One comparison over the coefficient field for every Taylor--Wiles marking -/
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

open SinglePlace

inductive FullLevels (L : Catalogue S T) (C : ClassicalPrimes K p) (hS : S.Finite)
    {X : FullSpace L p b₀ ι D₀.D} [DecidableEq X.WeightIndex]
    (B₀ : Primes.Ground L p ρ) (s₀ : GK K →* Point e ψ)
    (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ) (D₁ : ∀ k, UnitScalars S₀ τ₀ k)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (u : Auxiliary ρ S p)
    (J : FieldView K K') (q₀ : GK K' → Matrix ι ι D₀.D)
    (T' : WeilInertia K' (Fintype.card ι)) : Prop
  | forms [Nonempty ι] [TopologicalSpace D₀.D] [CompactSpace D₀.D] [T2Space D₀.D]
    [IsTopologicalRing D₀.D] {F : Type u} [Field F] [CharZero F] [Algebra D₀.D F]
    [IsAlgClosed F] [Algebra.IsAlgebraic D₀.D F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] (hi : Function.Injective (algebraMap D₀.D F))
    (hu : Continuous (algebraMap D₀.D F)) (j : ℂ ≃+* F)
    {D' : Definite J (Fintype.card ι)} (M : SplitComponents ι D') (a : D'.Inputs u)
    {π : D'.linear} (hπ : M.Attached j q₀ T' π)
    (A : Set ℕ) (hA : A.Finite) (hs : ContainsP S p)
    (hl : ∀ N : Marking L p ρ C hS A,
      ∃ _ : DecidableEq N.J, LocalDefiniteLevels N B₀ S₀ τ₀ D₁ κ θ M j hs)

omit [NumberField K'] in
theorem FullLevels.matrices {q₀ : GK K' → Matrix ι ι D₀.D} {T' : WeilInertia K' (Fintype.card ι)}
    (h : PositiveField J ρ) (ha : Admissible J S u.ℓ)
    (hg : ∀ v ∉ S, SplitComponents.InertiaTrivial J q₀ v)
    (ht : ∀ v ∈ S, WeilSpectrum.TrivialAt (ι := ι) T' J v)
    (hc : SplitComponents.Compatible θ (SplitComponents.atSubgroup h q₀) s₀)
    (hn : Tate.Normalization κ ρ ψ θ)
    (hl : FullLevels L C hS B₀ s₀ S₀ τ₀ D₁ κ θ u J q₀ T') :
    ∃ A : Set ℕ, A.Finite ∧ ∀ N : Marking L p ρ C hS A,
      ∃ _ : DecidableEq N.J, MatrixLevels N B₀ s₀ S₀ τ₀ D₁ := by
  cases hl with
  | forms hi hu j M a hπ A hA hs hl =>
    have hx := hπ.initial h hs hg ht
    refine ⟨A,hA,?_⟩
    intro N
    obtain ⟨dn,v⟩ := hl N
    exact ⟨dn,v.matrices hi hu hx ha a hc hn⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TwistedOnCM
section






/-! # Identification of the pre-twist matrix on the selected CM subgroup -/
set_option autoImplicit false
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

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

namespace LocalData
variable {e H} (w : e.LocalData H b l)


open AtCoefficient SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {χ : GK A →* s.R.Dˣ}

open Primes.Marking.Ambient.Projection

omit [NumberField M] in
theorem beforeTwist (f : w.FramesAt b₁.ring) (hc : CharacterBounds N p b)
    (he : ∀ g : cmGroup (result Y e.base), χ g.val = r.ξ (e.downTo g)) :
    SplitComponents.Compatible χ (e.onSubgroup r) (w.atSystem E f hc).t := by
  intro g
  have hm : ((w.atSystem E f hc).t g.val).mat = s.r (e.downTo g) :=
    ((w.atFrames E f).choice hc).matching.pos g
  rw [he,hm]
  rfl


end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CenteredForms
section





/-! # Definite automorphic spaces for the given representation after base change -/
set_option autoImplicit false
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

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

open DescentPrime Primes.Marking.Ambient.Projection
set_option maxHeartbeats 10200000
set_option synthInstance.maxHeartbeats 800000

def Centered.AtForms {b₁ : PotentialCMData s I Q W₀} (r : Centered A₀ b₁)
    (E : Arithmetic.{u}) (L₀ : LocalLaws.{u}) (Φ : WeilSpectrum A₀) (a : s.Prescriptions I Q W₀ C)
    (H₀ : OpenNormalSubgroup (GK N)) : Prop :=
  ∀ (A : Type u) [Field A] [NumberField A] [Algebra L A]
    [Algebra F A] [IsScalarTower F L A] (R : FieldView L A)
    (K : Type u) [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    (V' : FieldView A K) (Z : FieldView N K) {T : Type u} [Fintype T]
    (X : Catalogue (atField A a.d) T) (e : Selected a R V' Z X)
    {b j : ℕ} {U₀ : OpenNormalSubgroup (GK L)},
    (∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup) →
    ∀ ho : Outcome a.B U₀ a.d p a.threshold (Requirements.copies (D.JAny × Fin n) O) j b b₁.l R,
    BUFM.Control.sizeBound p j (Fintype.card (Rows (D.JAny × Fin n) O)) ≤ b →
    ∀ (hc : CharacterBounds N p b) (H : Primes.Ground X p (result Y e.base))
      (w : e.LocalData H b b₁.l) (f : w.FramesAt b₁.ring),
      ∀ χ : GK A →* s.R.Dˣ,
      Tate.Normalization b₁.ring (result Y e.base) (tameCharacter s.f (Y.common e.base)) χ →
      (∀ g : cmGroup (result Y e.base), χ g.val = r.ξ (e.downTo g)) →
      ∀ u : Auxiliary (result Y e.base) (atField A a.d) p,
      Admissible V' (atField A a.d) u.ℓ →
      ∀ T' : WeilInertia K (Fintype.card (Rows (D.JAny × Fin n) O)),
        (letI := matrixOrder (Rows (D.JAny × Fin n) O)
         Φ.occurs V' b₁.ring ((twist s.r r.ξ⁻¹).comp Z.emb) T') →
        ∃ _ : DecidableEq (w.atSystem E f hc).X.WeightIndex,
          FullLevels X (E.primes A p) (FieldLevel.finite X) H (w.atSystem E f hc).t
            (w.atSystem E f hc).S₀ (w.central_weights E r f hc)
            (w.all_scalars E r f hc L₀ ho.toSpecification) b₁.ring χ u V'
            (Selected.linearAt r Z) T'

def Centered.WithForms {b₁ : PotentialCMData s I Q W₀}
    (r : Centered A₀ b₁) (E : Arithmetic.{u}) (L₀ : LocalLaws.{u}) (Φ : WeilSpectrum A₀) : Prop :=
  ∀ (C : s.Control) (a : s.Prescriptions I Q W₀ C) (H : OpenNormalSubgroup (GK N)),
    ∃ V : OpenNormalSubgroup (GK N), V.toSubgroup ≤ H.toSubgroup ∧ r.AtForms E L₀ Φ a V

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FormsToMatrices
section


/-! # One simultaneous choice of auxiliary field and all matrix levels -/
set_option autoImplicit false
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

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

open DescentPrime Primes.Marking.Ambient.Projection
set_option maxHeartbeats 10200000
set_option synthInstance.maxHeartbeats 800000

omit [NumberField M] in
theorem Centered.WithForms.matrices {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {L₀ : LocalLaws.{u}} (hy : Y.Standard) (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (h : r.WithForms E L₀ Φ) : r.Matrices E L₀ := by
  intro C a H
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  have hcm : CyclicTower.CM Q := ⟨b₁.real,b₁.first.nonreal,b₁.first.degree⟩
  obtain ⟨T₀,hT⟩ := h₁ Q b₁.ring _ hcm r.auto
  obtain ⟨W,hW,hw⟩ := T₀.uniform (E.fields.conjugate N) H
  obtain ⟨V,hV,hp⟩ := h C a W
  refine ⟨V,hV.trans hW,?_⟩
  intro A _ _ _ _ _ R K _ _ _ _ _ _ _ _ V' Z T _ X e b j U₀ hu hd hs hc H₁ w f
  obtain ⟨u,ha⟩ := w.admissible E
  haveI : Nonempty (Rows (D.JAny × Fin n) O) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by have := U.pos; omega) (D.lowerAny O))
  obtain ⟨T',hπ,hq⟩ := Φ.soluble E h₂ s.steinberg (θ := r.ξ⁻¹) hcm
    ⟨ha.real,ha.complex,ha.degree⟩ hd.steps e.commutes hT
  have ht := fun v hv ↦ WeilSpectrum.trivial_at (ι := Rows (D.JAny × Fin n) O) hw
    (fun x hx ↦ hV (hu x hx)) e.commutes hd.small hq (v := v) hv
  obtain ⟨χ,hn,he⟩ := e.compatible hy r
  obtain ⟨dc,hl⟩ := hp A R K V' Z X e hu hd hs hc H₁ w f χ hn he u ha T' hπ
  obtain ⟨B,hB,hL⟩ := hl.matrices (Y.positive_field e.base) ha (e.outside hn he) ht
    (w.beforeTwist E f hc he) hn
  exact ⟨B,dc,hB,hL⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FormsObligation
section



/-! # Reduction of the matrix hypothesis to the definite group -/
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

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

variable (A₀ : Spectra.{u}) (Φ : WeilSpectrum A₀) (E₀ : Arithmetic.{u}) (L₀ : LocalLaws.{u})
def FormsObligation (Y : D.LaunchAny P J c η O) : Prop :=
  ∀ {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] [Algebra M N] {s : AuxiliaryCM Y N}
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    (b : PotentialCMData s I Q W₀)
    (r : Centered A₀ b), r.WithForms E₀ L₀ Φ


omit [NumberField M] in
theorem FormsObligation.matrices (hy : Y.Standard) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (h : FormsObligation A₀ Φ E₀ L₀ Y) : MatrixObligation A₀ E₀ L₀ Y := by
  intro L N _ _ _ _ _ _ _ s I Q W₀ b r
  exact Centered.WithForms.matrices E₀ hy Φ h₁ h₂ (h b r)

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.WeightSeparation
section


/-! # Distinguishing two exponents on a commutator of a transitive orbit -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

variable (s : Section σ c o) (a : ι ≃ Fin (Fintype.card ι))

omit [LinearOrder ι]
include s

theorem separate_sums {i j : ι} (hij : (a i).val < (a j).val) :
    ∃ g : G, (a (σ g i)).val + (a j).val ≠ (a (σ g j)).val + (a i).val := by
  let z : Fin (Fintype.card ι) := ⟨0,Nat.zero_lt_of_lt (a i).isLt⟩
  obtain ⟨x,hx⟩ := s.orbit.transitive (a.symm z)
  refine ⟨x*(s.rep j)⁻¹,?_⟩
  have h : σ (x*(s.rep j)⁻¹) j = a.symm z := by
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,
      show (σ (s.rep j))⁻¹ j = o from (σ _).symm_apply_eq.mpr (s.above j).symm,hx]
  rw [h,a.apply_symm_apply]
  exact (show _ < _ from (by simpa [z] using hij : z.val + (a i).val < (a j).val)).trans_le
    (Nat.le_add_left _ _) |>.ne'

theorem shifted_powers {z : kˣ} (hz : 2 * Fintype.card ι ≤ orderOf z)
    (i j : ι) (h : i ≠ j) :
    ∃ g : G, z^(a (σ g i)).val / z^(a i).val ≠ z^(a (σ g j)).val / z^(a j).val := by
  have hn : (a i).val ≠ (a j).val := fun he ↦ h (a.injective (Fin.ext he))
  obtain ⟨g,hg⟩ : ∃ g : G,
      (a (σ g i)).val + (a j).val ≠ (a (σ g j)).val + (a i).val := by
    rcases lt_or_gt_of_ne hn with hi|hi
    · exact separate_sums s a hi
    obtain ⟨g,hg⟩ := separate_sums s a hi
    exact ⟨g,Ne.symm hg⟩
  refine ⟨g,fun he ↦ hg ?_⟩
  rw [div_eq_div_iff_mul_eq_mul,← pow_add,← pow_add,pow_eq_pow_iff_modEq] at he
  exact he.eq_of_lt_of_lt (by have := (a (σ g i)).isLt; have := (a j).isLt; omega)
    (by have := (a (σ g j)).isLt; have := (a i).isLt; omega)

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.WeightCommutator
section


/-! # Diagonal ratios at a single inertia generator -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

namespace Section
variable (s : Section σ c o)

variable {z : kˣ} {a : ι ≃ Fin (Fintype.card ι)} {x : σ.ker}
    {A : Type v} [CommGroup A]

def comm (g : G) (x : σ.ker) : σ.ker :=
  ⟨g⁻¹*x.val*g*x.val⁻¹,MonoidHom.mem_ker.mpr (by
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,MonoidHom.mem_ker.mp x.property,
      inv_one,mul_one,mul_one,inv_mul_cancel])⟩

omit [Fintype ι] [LinearOrder ι] in
theorem in_kernel (e : G →* A) (g : G) (x : σ.ker) : (comm g x).val ∈ e.ker := by
  rw [MonoidHom.mem_ker]
  simp only [comm,map_mul,map_inv]
  rw [mul_comm (e g)⁻¹,mul_assoc (e x.val),inv_mul_cancel,mul_one,mul_inv_cancel]

omit [LinearOrder ι] in
theorem ratio (h : ∀ (g : G) (y : σ.ker), y.val = g⁻¹ * x.val * g →
    η y = z^(a (σ g o)).val) (g : G) (i : ι) :
    η (s.shift (comm g x).val i) = z^(a (σ g i)).val / z^(a i).val := by
  have he : η (s.shift x.val i) = z^(a i).val := by
    conv => rhs; rw [← s.above i]
    apply h (s.rep i)
    simp only [shift,MonoidHom.mem_ker.mp x.property,Equiv.Perm.one_apply]
  rw [← he,eq_div_iff_mul_eq',← map_mul]
  conv => rhs; rw [← s.above i,← Equiv.Perm.mul_apply,← map_mul]
  apply h (g*s.rep i)
  rw [Subgroup.coe_mul]
  simp only [shift,MonoidHom.mem_ker.mp (comm g x).property,
    MonoidHom.mem_ker.mp x.property,Equiv.Perm.one_apply]
  simp only [comm]
  group

theorem detects_all (h : ∀ (g : G) (y : σ.ker), y.val = g⁻¹ * x.val * g →
    η y = z^(a (σ g o)).val) (hz : 2*Fintype.card ι ≤ orderOf z) (e : G →* A) :
    DiagonalOrbit.Separates (s.induce η ∘ e.ker.subtype) := by
  intro i j hne
  obtain ⟨g,hg⟩ := shifted_powers s a hz i j hne
  refine ⟨⟨_,in_kernel e g x⟩,_,s.diagonal_at η (comm g x),fun hi ↦ hg ?_⟩
  rw [← s.ratio h,← s.ratio h]
  exact Units.ext hi

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.DiagonalFixedPointSchemes
section



/-! # Fixed points for a diagonal correspondence on either kind of fibre -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}

open Dwork.Fermat Dwork.DualPair.Integral.Diagonal GoodPencil
open scoped Classical
variable {F I : Type u} [Field F] [Fintype I] {m : ℕ} [NeZero m] {s : I → ZMod m}

theorem moving_points (z : symmetry s F) (t : F) (q : ℕ) :
    (diagonal z.val).Points m t q = Lines t q z := by
  simp only [Twist.Points,diagonal_transform]

omit [NeZero m] in
theorem origin_points (z : I → rootsOfUnity m F) (q : ℕ) :
    (diagonal z).Points m 0 q = FixedLine q z := by
  simp only [Twist.Points,diagonal_transform,mul_zero,zero_mul]

theorem slot_dimension (D : Dwork.Numbers) : 2 < D.m := by
  have h := D.size
  unfold Dwork.Numbers.m
  omega
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.CharacterPencilInAllDegrees
section


/-! # All cohomological degrees at a moving section of the character pencil -/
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

open Fermat Coefficient OrderedFlag Integral
open scoped Classical
variable {e : ι ≃ Index D.r}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000

namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)

open GoodPencil
variable {ζ t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] movingResidue
open Hypersurface

def fibreAt (hz : IsPrimitiveRoot ζ D.m) (r : ReductionAt v t D.m) (q : ℕ) (g : GK K) : Prop := by
  haveI := res_max v
  let b := Diagonal.matchGroup (labels D e) (PositiveBG.Orientation.tag_primitive hz r.good) T.primitive
  exact Nonempty (Hypersurface.Fibre D.m q r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val)
    (T.scalars.mapMatrix (T.s (J.inside g))) (scalarAction b T.scalars T.integralAction))

def allAtSection (hz : IsPrimitiveRoot ζ D.m) (t : K) : Prop :=
  AtGood fun z : Frobenius K ↦
    (∀ w, Above w z.v → ∀ g, InertiaAt w g → T.s (J.inside g) = 1) ∧
      ∀ r : ReductionAt z.v t D.m, T.fibreAt J hz r (Primes.norm z.v) z.φ⁻¹

omit [NumberField H] [NumberField L] [Algebra L H] in
theorem allAtSection.moving {hz : IsPrimitiveRoot ζ D.m} (h : T.allAtSection J hz t) :
    T.moving J hz t := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun f hf ↦ ⟨(hs f hf).1,?_⟩⟩
  intro r d hd
  haveI := res_max f.v
  obtain ⟨C⟩ := (hs f hf).2 r
  intro z
  have hn := degree_nonzero (algebraMap (residueAt f.v) (AlgebraicClosure (residueAt f.v))) r.good
  have hfinite : Finite ((Hypersurface.diagonal z.val).Points D.m r.geometric
      (Primes.norm f.v ^ d)) := by
    rw [moving_points z]
    exact lines_finite _ (norm_power _ hd) _
  have hh := C.middle_trace (slot_count (admissible D e).injective) hn (slot_dimension D) D.odd
    r.smooth_geometric (cast_zero (algebraMap (residueAt f.v) (AlgebraicClosure (residueAt f.v)))) hd z hfinite
  rw [moving_points z] at hh
  rw [map_pow,map_pow,map_pow,Nat.cast_pow]
  exact hh

end Middle
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FermatFibreInAllDegrees
section


/-! # The full diagonal action in the cohomology of the Fermat fibre -/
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

open Fermat Coefficient OrderedFlag Integral
open scoped Classical
variable {e : ι ≃ Index D.r}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000

namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)

variable {ζ : N} {v : Place N}
attribute [local instance] fullResidue
open Hypersurface

def originFibre (g : Γ) (hz : IsPrimitiveRoot ζ D.m) (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact Nonempty (Hypersurface.Fibre D.m (Primes.norm v) (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e))) (T.scalars.mapMatrix (T.s g))
    (Diagonal.diagonalAt (PositiveBG.Orientation.tag_primitive hz hv) T.primitive
      (base T.V) (inc T.V) T.a))

def allAtOrigin (Q : FieldView L N) (P : LinePaths pr D.m) (hz : IsPrimitiveRoot ζ D.m) : Prop :=
  (∀ y : GK N, ∀ z, T.a z * T.s (P.zero (Q.emb y)) = T.s (P.zero (Q.emb y)) * T.a z) ∧
  AtGood fun z : Frobenius N ↦
    ∀ hv : z.v ∉ atPrime N D.m, T.originFibre (P.zero (Q.emb z.φ⁻¹)) hz hv

omit [NumberField L] [Algebra L N] in
theorem originFibre.formula (g : Γ) (hz : IsPrimitiveRoot ζ D.m) (hv : v ∉ atPrime N D.m)
    (h : T.originFibre g hz hv) : T.fullFormula g hz hv := by
  haveI := res_max v
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  let f := algebraMap (residueAt v) (AlgebraicClosure (residueAt v))
  have hc : Primes.norm v = Fintype.card (residueAt v) :=
    Nat.card_eq_fintype_card
  have hdiv : D.m ∣ Fintype.card (residueAt v) - 1 := by
    rw [← hc]
    exact PositiveBG.congruent hz v hv
  obtain ⟨C⟩ := h
  intro z
  haveI : Finite (cone (Fintype.card (residueAt v)) z) := (count_cone f hdiv z).1
  have hfinite : Finite ((Hypersurface.diagonal z).Points D.m 0 (Primes.norm v ^ 1)) := by
    rw [pow_one,hc,origin_points]
    exact Finite.of_surjective _ (fixed_representative (z:=z) Fintype.one_lt_card)
  have hm := slot_dimension D
  have hh := C.middle_trace (slot_count (admissible D e).injective) (degree_nonzero f hv)
    hm D.odd (by rw [zero_pow D.positive.ne'];exact zero_ne_one)
    (cast_zero f) (by decide : 0 < 1) z hfinite
  rw [origin_points,pow_one,hc,pow_one,pow_one,show D.m-2+1 = D.m-1 by omega] at hh
  exact hh

omit [NumberField L] in
theorem allAtOrigin.restrict (Q : FieldView L N) (P : LinePaths pr D.m)
    (hz : IsPrimitiveRoot ζ D.m) (h : T.allAtOrigin Q P hz) : T.atOrigin Q P hz := by
  obtain ⟨hu,S,hS,hs⟩ := h
  exact ⟨hu,S,hS,fun z hz' hv ↦ originFibre.formula T _ hz hv (hs z hz' hv)⟩

end Middle
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.InertiaOnto
section


/-! # A place over each large prime with surjective cyclotomic inertia -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

variable {q n b : ℕ} [Fact q.Prime]

def FullPlace (K : Type u) [Field K] (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ v : Place K, Primes.below v = q ∧ ∃ w, Above w v ∧
    ∀ a : (ZMod (q^1))ˣ, ∃ x : GK K, InertiaAt w x ∧ epsBar K q x = a

theorem place_bound (a : RationalInertia.{u}) (K : Type u) [Field K] [NumberField K] :
    ∃ B : ℕ, ∀ q : ℕ, ∀ [Fact q.Prime], B < q → FullPlace K q := by
  let F : IntermediateField ℚ K := ⊥
  haveI := NumberField.of_module_finite ℚ F
  have hF : finrank ℚ F = 1 := IntermediateField.finrank_bot
  let W := FieldView.choose F K
  obtain ⟨B,hB⟩ := W.quiet_bound (C := ⊥) (by infer_instance)
  refine ⟨B,?_⟩
  intro q _ hq
  obtain ⟨v,hv,he⟩ := FieldView.place_over F q
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨y,hy⟩ := W.transfer_above hw
  refine ⟨y,?_,W.transfer w,hy,?_⟩
  · rw [← RationalSet.same F,W.below_eq hw hy,he]
  intro z
  have hh : Function.Surjective (epsilon K q) := by
    intro t
    obtain ⟨g,hg,hu⟩ := a F hF q v hv w hw t
    obtain ⟨x,_,rfl⟩ := hB _ (he.symm ▸ hq) _ hw _ hg
    exact ⟨x,(W.cyclotomic q x).symm.trans hu⟩
  obtain ⟨k,hk⟩ := onto_bar hh z
  obtain ⟨g,hg,hu⟩ := a F hF q v hv w hw (epsilon K q k)
  obtain ⟨x,_,rfl⟩ := hB _ (he.symm ▸ hq) _ hw _ hg
  rw [W.cyclotomic] at hu
  exact ⟨x,W.inert.mp hg,(congrArg (Units.map (toZModPow 1).toMonoidHom) hu).trans hk⟩

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InertialGenerator
section




/-! # Using only the inertia exponents at the auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

open DiagonalOrbit
variable (a : Algebraic σ c o θ)

omit [NumberField K] [Finite k] [LinearOrder ι] in
theorem generator (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ u : (ZMod (ℓ^1))ˣ, orderOf u = ℓ-1 := by
  haveI : Fact (ℓ^1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (ℓ^1))ˣ)
  exact ⟨u,by rw [hu,Nat.card_eq_fintype_card,ZMod.card_units,pow_one]⟩

omit [NumberField K] [Finite k] [LinearOrder ι] in
theorem first_order {x : GK K} (h : orderOf (epsBar K ℓ x) = ℓ-1) :
    orderOf (red ℓ k ((epsilon K ℓ x)⁻¹)) = ℓ-1 := by
  haveI : Fact (ℓ^1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  let f := ZMod.castHom (show ℓ ∣ ℓ^1 by simp) k
  rw [map_inv, orderOf_inv]
  change orderOf (Units.map f.toMonoidHom (epsBar K ℓ x)) = ℓ-1
  rw [orderOf_injective _ (Units.map_injective (f := f.toMonoidHom) f.injective),h]

include a
omit [NumberField K] [Finite k] in
theorem Algebraic.separation (s : Section σ c o) (hl : 2*(Fintype.card ι + 1) ≤ ℓ)
    (h : FullPlace K ℓ) :
    Separates (s.induce (reduceChar k θ) ∘ (epsBar K ℓ).ker.subtype) := by
  obtain ⟨v,hv,l,hv',hx⟩ := h
  obtain ⟨u,hu⟩ := generator ℓ
  obtain ⟨x,hx,hbar⟩ := hx u
  have hk : x ∈ σ.ker := MonoidHom.mem_ker.mpr
    (a.split v hv l hv' x (inertia_le l hx))
  have ht := first_order (k := k) (x := x) (hbar.symm ▸ hu)
  obtain ⟨b,hb⟩ := a.powers v hv l hv'
  refine s.detects_all (a := b) (x := ⟨x,hk⟩)
    (z := red ℓ k ((epsilon K ℓ x)⁻¹)) ?_ (by omega) _
  intro g y hy
  change red ℓ k (θ y) = _
  rw [hb g ⟨x,hk⟩ hx y hy,map_pow]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ReciprocityModels
section


/-! # Borel models at old primes and at auxiliary primes with adjusted uniformizers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Primes.Marking.Ambient.Projection Topology
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

open Primes Control.Panel Iwahori.Alcove
namespace ReciprocitySystem
variable (A : ReciprocitySystem.{u}) {z : Frobenius K} (b : Primes.Pair z)

variable {J R₀ : Type u} [CommRing R₀] {p m : ℕ}
    (Z : MarkedSet p J) [NumberField Z.K] (S : Parameters J R₀ p m)
    (hq : ∀ k, S.q k = Primes.norm (Z.z k).v)
    (h : BZ.{u}) (j : ℂ ≃+* F)

def original (k : J) : AtResidue (A.finiteMaps Z S hq) k F where
  t := placeTopology (Z.z k).v
  d := panelVal (Z.z k).v
  factors := panel_factors (Z.z k).v
  x := A.liftUnit (Z.b k)
  value := A.at_old Z S hq k
  w := ComplexRoots.root j.toRingHom (Z.z k).v
  sq := by rw [hq]; exact ComplexRoots.square _ _
  bz := (h j (Z.z k).v).1

def adjusted (u : ∀ k, (panels Z k).Oˣ) (k : J) :
    AtResidue (scaleMaps (A.finiteMaps Z S hq) u) k F where
  t := (placeTopology (Z.z k).v).scale (u k)
  d := scaleVal (panelVal (Z.z k).v) (u k)
  factors := scaleFactors (panel_factors (Z.z k).v) (u k)
  x := A.liftUnit (Z.b k)
  value := A.at_marked Z S hq u k
  w := ComplexRoots.root j.toRingHom (Z.z k).v
  sq := by rw [hq]; exact ComplexRoots.square _ _
  bz := (h j (Z.z k).v).2 (u k)

end ReciprocitySystem

end PlaceRing
end BUFM.PositiveBG

end
end
