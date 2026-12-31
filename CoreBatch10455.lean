import CoreBatch10452
import CoreBatch10338
import CoreBatch10250
import CoreBatch10261
import CoreBatch10270
import CoreBatch10276
import CoreBatch10284
import CoreBatch00555
import CoreBatch10375
import CoreBatch10394


-- Positive.TheAuxiliaryBlocksThroughTheLastFiniteCharacterAndBasisChange
section





/-! # The regular inertia blocks through every finite character change and every choice of centering -/
set_option autoImplicit false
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

open Completions
variable {T : GK L →* GL ι E} {W : GK L →* GL ι V.D}
    {v : GK K →* GL ι V.D} {P : GL ι V.D} {σ : GK K →* GK K}


open Specialization
variable [CharZero E] {q : ℕ}

omit [Fact p.Prime] in
theorem FiniteChange.blocks (h : FiniteChange r₁ v)
    (hr : BlocksOver q (scalarExtension j r₁)) :
    BlocksOver q (scalarExtension j v) := by
  obtain ⟨B,χ,hχ,rfl⟩ := h
  intro x hx w hw
  obtain ⟨g,hg,hh⟩ := hr x hx w hw
  obtain ⟨m,hm,h₀⟩ := torsion_at hχ g
  have h₁ := hh.power hm
  rw [← map_pow] at h₁
  refine ⟨g^m,(inertia w).pow_mem hg m,?_⟩
  let f := GeneralLinearGroup.map (n := ι) (j.comp (inc V))
  change Block (f (B⁻¹ * twist r₁ χ (g^m) * B))
  have he : twist r₁ χ (g^m) = r₁ (g^m) := by
    apply Units.ext
    change (χ (g^m)).val • (r₁ (g^m)).val = _
    rw [h₀,Units.val_one,one_smul]
  apply block_transfer (P₀ := f B) h₁
  change f B * f (B⁻¹ * twist r₁ χ (g^m) * B) * (f B)⁻¹ = f (r₁ (g^m))
  rw [he,map_mul,map_mul,map_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]
end SinglePlace
end BUFM.PositiveBG
end

set_option autoImplicit false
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

open Completions
variable {T : GK L →* GL ι E} {W : GK L →* GL ι V.D}
    {v : GK K →* GL ι V.D} {P : GL ι V.D} {σ : GK K →* GK K}


open Specialization
variable [CharZero E] {q : ℕ}

open Isobaric
omit [NumberField K] in
theorem Centering.unique_character {n : ℕ} {δ χ ψ : GK K →* V.Dˣ}
    (h : Centering κ σ n δ χ) (h' : Centering κ σ n δ ψ) : χ = ψ := by
  by_cases hp : p = 2
  · obtain ⟨m,hm,rfl⟩ := h.dyadic hp
    obtain ⟨m',hm',rfl⟩ := h'.dyadic hp
    rw [show m = m' by omega]
  apply MonoidHom.ext
  intro g
  exact square_eq (odd_residue_two _ hp) (h.odd hp g) (h'.odd hp g)
    ((h.square g).trans (h'.square g).symm)
end SinglePlace
end BUFM.PositiveBG
end

set_option autoImplicit false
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

open Completions
variable {T : GK L →* GL ι E} {W : GK L →* GL ι V.D}
    {v : GK K →* GL ι V.D} {P : GL ι V.D} {σ : GK K →* GK K}


open Specialization
variable [CharZero E] {q : ℕ}

open Isobaric
variable {A₀ : InitialSource.{u}} {δ ξ : GK K →* V.Dˣ}

def InitialSource.withBlocks (A₀ : InitialSource.{u}) (Q : FieldView L K)
    (κ : ℤ_[p] →+* V.D) (σ : GK K →* GK K) (δ : GK K →* V.Dˣ)
    (v : GK K →* GL ι V.D) (P : GL ι V.D) (q : ℕ) : Prop :=
  A₀.related Q κ σ δ v P ∧
    ∃ (E : Type u) (_ : Field E) (_ : CharZero E) (j : FractionRing V.D →+* E),
      ∀ ξ : GK K →* V.Dˣ, Centering κ σ (Fintype.card ι) δ ξ →
        BlocksOver q (scalarExtension j (twist v ξ⁻¹))

theorem InitialSource.with_blocks (hw : A₀.realizes Q κ r₁)
    (ht : Centering κ σ (Fintype.card ι) δ ξ)
    (hf : FiniteChange (twist r₁ ξ) v) (he : Equation σ v P δ)
    (hb : BlocksOver q (scalarExtension j r₁)) :
    A₀.withBlocks Q κ σ δ v P q := by
  refine ⟨A₀.of_twist hw ht hf he,E,inferInstance,inferInstance,j,?_⟩
  intro χ hχ
  rw [hχ.unique_character ht]
  exact (uncenter hf).blocks hb
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AnInitialPointRecordingTheWholeSetOfAuxiliaryPlaces
section



/-! # Recording the extra prime before passing to the centered representation -/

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

def PointAt (q : ℕ) (A₀ : InitialSource.{u}) (Y : D.LaunchAny P J c η O) : Prop :=
  ∃ (N L : Type u) (_ : Field N) (_ : NumberField N) (_ : Field L) (_ : NumberField L)
    (_ : Algebra F L) (_ : Algebra L N) (_ : Algebra M N)
    (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L)
    (b : PotentialCMData s I Q W₀),
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    A₀.withBlocks Q b.ring s.σ (seedFactor s.f η s.j) s.r s.q q

variable {j : GK N →* D.A} {σ : GK N →* GK N}
variable (A₀ : InitialSource.{u})
variable {R : Curves.Valuation.{u} p} [CharZero R.D]
    (a : Fields Y I Q W₀ j σ) (b : CoefficientsAt Y R)
    {r₀ : GK N →* GL (Rows (D.JAny × Fin n) O) R.D}
    {B : GL (Rows (D.JAny × Fin n) O) R.D}
    (hr : OriginLattice (D.modelAny P) (D.conjugate c) η b.f j σ r₀ B)
    (ht : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SeedConditions b.κ r₀)

include a hr ht in
omit [NumberField M] in
theorem Fields.pointAt {q : ℕ}
    (h : letI := matrixOrder (Rows (D.JAny × Fin n) O)
         A₀.withBlocks Q b.κ σ (seedFactor b.f η j) r₀ B q) : PointAt q A₀ Y :=
  ⟨N,L,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,a.auxiliary b hr ht,I,Q,W₀,a.input b hr ht,h⟩
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TheTwoSetsOfPlacesAtTheDyadicCompanionStep
section




/-! # Both full sets of places on the dyadic companion and the identified lattice -/
set_option autoImplicit false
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


variable {q : ℕ}
theorem FermatComparison.both_places (h : FermatComparison C b W μ R ℓ T)
    (A : Arithmetic.{u}) (hp : BlocksOver p T) (hq : BlocksOver q T)
    (hl : p ≠ ℓ) (hr : q.Prime) (h₁ : q ≠ p) (h₂ : q ≠ ℓ) :
    RegularAt (h.π.twisted (IdealValues C.ψ)) p ∧
    RegularAt (h.π.twisted (IdealValues C.ψ)) q ∧ BlocksOver q R ∧
    BlocksOver q (scalarExtension b (twist W μ)) ∧
    (∀ z : Frobenius K, Primes.below z.v = q →
      ∃ P : Parameter R (epsilon K p).ker,
        InertiaAt z.w P.u ∧ P.φ = z.φ⁻¹ ∧ P.q = Primes.norm z.v) ∧
    Nonempty (FermatCompanion C b W μ R) := by
  letI : Nonempty ι := ⟨e.symm (Sum.inl 0)⟩
  obtain ⟨hrp,⟨a⟩⟩ := h.companion A hp hq hl hr h₁ h₂
  have hrq := (regular_at A hq h₂ h.aux).twist (IdealValues C.ψ)
  have hb := hrq.blocks A h₁ h.auto.toCompatibleAt
  obtain ⟨S,hS,hs⟩ := a.good
  obtain ⟨hg,hsemi,⟨Z⟩⟩ := a.aux.identify A a.auto a.adic a.levels a.integral (char_values hS hs)
  exact ⟨hrp,hrq,hb,hg.every_block A hsemi Z hb,
    fun _ hz ↦ hrq.precise h₁ h.auto.toCompatibleAt hz,⟨a⟩⟩
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TheActualSymplecticPointWithEveryAuxiliaryInertiaBlock
section





/-! # A single symplectic point with each specified auxiliary block on the same integral representation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

open Specialization
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F L] {W : FieldView F L} {m ℓ r : ℕ} {t : L} {bad : Set ℕ}
    {C : AlgebraicField F}

inductive AllPlacePoint (p r : ℕ) [Fact p.Prime] (A₀ : Spectra.{u})
    (s : GK F →* GL ι k) (P : GL ι k) (C : AlgebraicField F) : Prop
  | point {L : Type u} [Field L] [NumberField L] [Algebra F L] (W : FieldView F L)
      (hr : RealBase L) (hd : W.subfield.fieldRange ⊓ C = ⊥)
      {R : Curves.Valuation.{u} p} [CharZero R.D] (κ : ℤ_[p] →+* R.D)
      (f : k →+* ResidueField R.D) (h : ℕ) (roots : RootList p h ι R.D)
      (large : 2 * Fintype.card ι + 1 < Nat.card (ResidueField R.D))
      (w : GK L →* GL ι R.D) (J : GL ι R.D) (u : GL ι (ResidueField R.D))
      (hw : Equation id w J (cyclicPower L κ ((Fintype.card ι:ℤ)-1)))
      (ha : J.valᵀ = -J.val)
      (hrep : ∀ g, (u⁻¹ * GeneralLinearGroup.map (residue R.D) (w g) * u).val =
        f.mapMatrix (s (W.emb g)).val)
      (hform : u.inv * (residue R.D).mapMatrix J.val * u.invᵀ = f.mapMatrix P.val)
      {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
      (j : FractionRing R.D →+* E) (T : GK L →* GL ι E)
      (ht : GoodTraces j w T) (hs : Semisimple T.range)
      (hq : BlocksOver r T) (hwq : BlocksOver r (scalarExtension j w))
      (Z : Parameter T (epsilon L p).ker) (hT : A₀.real (j.comp ((inc R).comp κ)) T)
end SinglePlace
end BUFM.PositiveBG
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

open Specialization
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F L] {W : FieldView F L} {m ℓ r : ℕ} {t : L} {bad : Set ℕ}
    {C : AlgebraicField F}


omit [NumberField F] [Finite k] [CharP k p] in
theorem OrdinaryFibre.at_every_place (A : Arithmetic.{u}) (h : OrdinaryFibre p ℓ m A₀ s P W t)
    (hn : 0 < Fintype.card ι) (hL : RealBase L) (hd : W.subfield.fieldRange ⊓ C = ⊥)
    (hr : Further p ℓ m bad r) (ht : Signs p ℓ r t) :
    AllPlacePoint p r A₀ s P C := by
  letI := Fintype.card_pos_iff.mp hn
  cases h with
  | @point R _ κ f w B u hw ha hu E _ _ _ _ _ j T Ω _ i π hj hrd k₁ _ _ i₁ T₁ hio hπ hcounts aut hT =>
    obtain ⟨z,hz⟩ := at_prime A L hr.prime
    have aux : Auxiliary π j i w :=
      .atPrime ℓ i₁ T₁ z (hz ▸ hr.away) (hz ▸ hr.aux) (hio.block hr ht hz) hπ hcounts
    have hq := (regular_at A (hio.blocks A hr ht) hr.aux hπ).blocks A hr.away aut.toCompatibleAt
    obtain ⟨ht,hs,⟨Z⟩⟩ := aux.untwisted A aut hj hrd
    obtain ⟨D,g,j',hg,hl,he,⟨h,⟨roots⟩⟩,large⟩ :=
      tame_enlargement (A.fields.extensions p Fact.out) j ι
    haveI : CharZero D.D := charZero_of_injective_ringHom hg
    have hi := hu.extend g
    refine .point W hL hd (g.comp κ) ((ResidueField.map g).comp f) h roots large
      _ _ _ (hw.dual_over g) ?_ hi.representation hi.inverse_form j' T
      (ht.extend he) hs hq ((ht.extend he).every_block A hs Z hq) Z ?_
    · exact inverse_alternating (B := GeneralLinearGroup.map g B) (skew_extend ha g)
    have h : j'.comp ((inc D).comp (g.comp κ)) = j.comp ((inc R).comp κ) :=
      RingHom.ext fun x ↦ he (κ x)
    rw [h]
    exact hT
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TheFurtherPrimeInTheSymplecticConstructionWithAllItsProlongations
section



/-! # Choosing a fresh auxiliary rational prime and retaining all its prolongations -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

open Specialization
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F L] {W : FieldView F L} {m ℓ r : ℕ} {t : L} {bad : Set ℕ}
    {C : AlgebraicField F}

omit [Finite k] in
theorem SymplecticCover.choose_blocks (A : Arithmetic.{u}) (M : Approximation.{u})
    (h : SymplecticCover p A₀ s P C) (hs : SymplecticInput p s P)
    (hn : 0 < Fintype.card ι) (hC : FiniteDimensional F C) {bad : Set ℕ} (hb : bad.Finite) :
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ r ≠ p ∧ r ∉ bad ∧ AllPlacePoint p r A₀ s P C := by
  cases h with
  | @cover K _ _ _ W hK hW B hB ℓ hl hne X hf fibres =>
    have hX := real_isomorphisms (W := W) (X := X) hK hs hf
    obtain ⟨r,hr⟩ := further p ℓ X.degree hb
    obtain ⟨L,_,_,_,_,_,_,V,x,hL,ha,hd,ht⟩ :=
      specialize_above (X := X) M W hK hX Fact.out hl hne hr hC hW hB
    have hy := fibres L V x hL ha ht.target ht.auxiliary
    exact ⟨r,hr.prime,hr.odd,hr.away,hr.fresh,hy.at_every_place A hn hL hd hr ht⟩

theorem SymplecticConstruction.specialize_blocks
    (A : Arithmetic.{u}) (M : Approximation.{u}) (D : SymplecticConstruction A₀)
    (hp : p ≠ 2) (hF : finrank ℚ F = 1) (hn : 0 < Fintype.card ι)
    (he : Even (Fintype.card ι)) (hl : IsLocallyConstant s)
    (hs : Equation id s P (oddChar p (Fintype.card ι) k (MonoidHom.id (GK F))))
    (ha : P.valᵀ = -P.val) (hf : FiniteDimensional F C) (hg : IsGalois F C)
    (hb : bad.Finite) :
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ r ≠ p ∧ r ∉ bad ∧ AllPlacePoint p r A₀ s P C := by
  have hi := symplectic_input hp he hl hs ha
  exact (D p hp F hF ι k hn he s P hi C hf hg).choose_blocks A M hi hn hf hb
end SinglePlace
end BUFM.PositiveBG

end
end


-- Extended755.E199
section




/-! # The product of the local fraction fields and the diagonal embedding. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

abbrev F (w : Place L) := FractionRing (O w)

abbrev integers (w : Place L) : Subring (F w) := (into (O w)).range

abbrev Product (L : Type u) [Field L] [NumberField L] := ∀ w : Place L, F w

def integral (L : Type u) [Field L] [NumberField L] : Subring (Product L) where
  carrier := {x | ∀ w, x w ∈ integers w}
  add_mem' ha hb w := (integers w).add_mem (ha w) (hb w)
  mul_mem' ha hb w := (integers w).mul_mem (ha w) (hb w)
  neg_mem' ha w := (integers w).neg_mem (ha w)
  zero_mem' w := (integers w).zero_mem
  one_mem' w := (integers w).one_mem

def principal (L : Type u) [Field L] [NumberField L] : L →+* Product L where
  toFun a w := atField w a
  map_zero' := funext fun w ↦ map_zero (atField w)
  map_one' := funext fun w ↦ map_one (atField w)
  map_add' x y := funext fun w ↦ map_add (atField w) x y
  map_mul' x y := funext fun w ↦ map_mul (atField w) x y

theorem integer (a : 𝓞 L) : principal L a ∈ integral L :=
  fun w ↦ ⟨incl w.val a, (atField_int w a).symm⟩

theorem descend (x : L) (h : principal L x ∈ integral L) : IsIntegral ℤ x :=
  integral_of_test fun w _ _ he ↦ in_ring_test (h w) he

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E200
section


/-! # Approximation in the product of the integral local rings at every positive integer modulus. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

theorem simultaneous {x : ∀ w : Place L, O w} (n : ℕ) :
    ∃ a : 𝓞 L, ∀ w : Place L, ((n:F w)⁻¹ * (into (O w) (x w) - atField w a)) ∈
      integers w := by
  let S := {w : Place L | atField w ((n:L)⁻¹) ∉ integers w}
  have hs : S.Finite := eventually_cofinite.mp (eventually_integral ((n:L)⁻¹))
  let U (w : Place L) : Set (∀ w : Place L, O w) :=
    {y | (n:F w)⁻¹ * (into (O w) (x w) - into (O w) (y w)) ∈ integers w}
  have ho : IsOpen (⋂ w ∈ S, U w) := by
    apply hs.isOpen_biInter
    intro w _
    apply (image_open w).preimage
    exact continuous_const.mul (continuous_const.sub ((into_continuous w).comp (continuous_apply w)))
  have hx : x ∈ ⋂ w ∈ S, U w := by
    refine Set.mem_iInter₂.mpr fun w _ ↦ ?_
    change (n:F w)⁻¹ * (into (O w) (x w) - into (O w) (x w)) ∈ integers w
    rw [sub_self,mul_zero]
    exact (integers w).zero_mem
  obtain ⟨a,ha⟩ := (SinglePlace.Induction.CMNorm.dense_principal L).mem_nhds (ho.mem_nhds hx)
  refine ⟨a,?_⟩
  intro w
  by_cases hw : w ∈ S
  · change _ * (_ - atField w (algebraMap (OK L) L a)) ∈ _
    rw [atField_int]
    exact Set.mem_iInter₂.mp ha w hw
  have hi : atField w ((n:L)⁻¹) ∈ integers w := not_not.mp hw
  rw [map_inv₀,map_natCast] at hi
  exact (integers w).mul_mem hi
    ((integers w).sub_mem ⟨_,rfl⟩ (integer a w))

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

theorem approximate (n : ℕ) (hn : 0 < n) (y : Product L) (hy : y ∈ integral L) :
    ∃ a : 𝓞 L, ∃ u ∈ integral L, y = principal L a + (n:Product L) * u := by
  choose x hx using (show ∀ w : Place L, ∃ z : ↥(O w), into (O w) z = y w from hy)
  obtain ⟨a,ha⟩ := simultaneous (x:=x) n
  refine ⟨a,fun w ↦ (n:F w)⁻¹ * (into (O w) (x w) - atField w a),ha,?_⟩
  funext w
  have h : (n:F w) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
  rw [mul_inv_cancel_left₀ h,hx]
  change y w = atField w a + (y w - atField w a)
  rw [add_comm,sub_add_cancel]

def model (L : Type u) [Field L] [NumberField L] : LatticeCount.IntegralModel L (Product L) where
  embed := principal L
  O := integral L
  integer := integer
  descend := descend
  approximate := approximate

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E201
section


/-! # Clearing denominators of the entries of a matrix and its inverse. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

theorem local_multiple (w : Place L) (x : F w) :
    ∃ z : L, z ≠ 0 ∧ atField w z * x ∈ integers w := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=O w) x
  have h : into (O w) b ≠ 0 :=
    (map_ne_zero_iff _ into_inj).mpr (nonZeroDivisors.ne_zero hb)
  have ha : into (O w) b * x ∈ integers w := by
    refine ⟨a,?_⟩
    rw [mul_comm]
    exact (div_eq_iff h).mp he
  have ho := (isOpen_ne_fun (into_continuous w) (continuous_const (y:=(0 : F w)))).inter
    ((image_open w).preimage ((into_continuous w).mul (continuous_const (y:=x))))
  obtain ⟨z,hz,hx⟩ := (dense w.val).mem_nhds (ho.mem_nhds (x:=b) ⟨h,ha⟩)
  have hz' : atField w (algebraMap (OK L) L z) ≠ 0 := by rw [atField_int]; exact hz
  refine ⟨algebraMap (OK L) L z,fun e ↦ hz' (by rw [e,map_zero]),?_⟩
  rw [atField_int]
  exact hx

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

theorem denominators {J : Type u} [Finite J] (x : J → Product L)
    (hx : ∀ᶠ w : Place L in cofinite, ∀ j, x j w ∈ integers w) :
    ∃ n : ℕ, 0 < n ∧ ∀ j, (n:Product L) * x j ∈ integral L := by
  let S := {w : Place L | ¬∀ j, x j w ∈ integers w}
  have hs : S.Finite := eventually_cofinite.mp hx
  letI := hs.fintype
  choose a hn ha using fun t : S × J ↦ local_multiple t.1.val (x t.2 t.1.val)
  obtain ⟨n,hp,he⟩ := common_denominator (fun t ↦ (a t)⁻¹)
  refine ⟨n,hp,?_⟩
  intro j w
  simp only [Pi.mul_apply,Pi.natCast_apply]
  by_cases hw : w ∈ S
  · let t : S × J := (⟨w,hw⟩,j)
    have h : atField w ((n:L) * (a t)⁻¹) ∈ integers w := integer ⟨_,he t⟩ w
    have q : atField w (a t) * x j w ∈ integers w := ha t
    have eq := (integers w).mul_mem h q
    rw [← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ (hn t), mul_one, map_natCast] at eq
    exact eq
  exact (integers w).mul_mem (natCast_mem _ n) ((not_not.mp hw) j)

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

theorem bounded {ι : Type u} [Fintype ι] [DecidableEq ι] (M : GL ι (Product L))
    (hm : ∀ᶠ w : Place L in cofinite, (∀ i j, M.val i j w ∈ integers w) ∧
      (∀ i j, (M⁻¹).val i j w ∈ integers w)) :
    (model L).bounded M := by
  let x : (ι × ι) ⊕ (ι × ι) → Product L :=
    Sum.elim (fun t ↦ M.val t.1 t.2) (fun t ↦ (M⁻¹).val t.1 t.2)
  have hx : ∀ᶠ w : Place L in cofinite, ∀ t, x t w ∈ integers w := by
    filter_upwards [hm] with w hw t
    rcases t with ⟨i,j⟩ | ⟨i,j⟩
    · exact hw.1 i j
    · exact hw.2 i j
  obtain ⟨n,hn,he⟩ := denominators x hx
  exact ⟨n,hn,fun i j ↦ he (.inl (i,j)),fun i j ↦ he (.inr (i,j))⟩

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E202
section


/-! # Local coordinates and uniqueness of the place above a nonsplit prime. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

def throughout (x : GL ι (F w)) : Prop :=
  (∀ i j, x.val i j ∈ integers w) ∧ (∀ i j, (x⁻¹).val i j ∈ integers w)

theorem in_panel (x : GL ι (F w)) :
    x ∈ (panel w).hyp ι ↔ throughout x := by
  refine ⟨fun h ↦ ⟨Panel.Place.hyp_entry h,
    Panel.Place.hyp_entry (((panel w).hyp ι).inv_mem h)⟩,fun h ↦ ?_⟩
  exact lift_matrix (f:=(panel w).O.subtype) Subtype.val_injective
    (fun i j ↦ ⟨⟨_,h.1 i j⟩,rfl⟩) (fun i j ↦ ⟨⟨_,h.2 i j⟩,rfl⟩)

structure Coordinates (v : Place K) (c : L ≃ₐ[K] L) (M : Factor c.toRingEquiv ι) where
  matrix : ∀ w : Fibre L v, M.G →* GL ι (F w.val)
  reflect : ∀ w : Fibre L v, Product L →+* F w.val
  rational : ∀ w g, matrix w (M.δ g) = GeneralLinearGroup.map (atField w.val) g.val
  level : ∀ w g, g ∈ M.U ↔ throughout (matrix w g)
  onScalar : ∀ w a, reflect w (principal L a) = atField w.val (c a)
  preserves : ∀ w, ∀ a ∈ integral L, reflect w a ∈ integers w.val
  unitary : ∀ (w : Fibre L v) (g : M.G) (i j : ι) (a : Product L),
    (∀ r : Fibre L v, a r.val = (matrix r g).val j i) → reflect w a = ((matrix w g)⁻¹).val i j

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

omit [NumberField L] in
theorem branch_stable (b : Nonsplit.Branch J v) (a : OK L) :
    Nonsplit.action b.c a ∈ b.place.val ↔ a ∈ b.place.val := by
  constructor
  · intro h
    rw [← b.stable] at h
    obtain ⟨x,hx,he⟩ := (Ideal.mem_map_iff_of_surjective _
      (Nonsplit.action b.c).surjective).mp h
    exact (Nonsplit.action b.c).injective he ▸ hx
  intro h
  rw [← b.stable]
  exact Ideal.mem_map_of_mem _ h

theorem only_place [IsGalois K L] (hd : finrank K L = 2)
    (b : Nonsplit.Branch J v) (t : Fibre L v) : t = ⟨b.place,b.above⟩ := by
  obtain ⟨g,hg⟩ := relate (t.property.trans b.above.symm)
  apply Subtype.ext
  apply Subtype.ext
  ext a
  have h := hg a 1
  rw [pow_one,pow_one] at h
  by_cases he : g = 1
  · rw [he] at h
    exact h
  rw [← b.agrees hd g he] at h
  exact h.trans (branch_stable b a)

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end


-- Extended755.E203
section


/-! # Coordinates of the standard unitary group at a nonsplit place. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

def SingleAt (w : Place L) (c : L ≃ₐ[K] L) (M : Factor c.toRingEquiv ι) : Prop :=
  ∃ (r : M.G →* GL ι (F w)) (t : F w →+* F w),
    (∀ g, r (M.δ g) = GeneralLinearGroup.map (atField w) g.val) ∧
    (∀ g, g ∈ M.U ↔ throughout (r g)) ∧
    (∀ a, t (atField w a) = atField w (c a)) ∧
    (∀ a ∈ integers w, t a ∈ integers w) ∧
    (∀ g, orthogonal t (r g))

theorem of_single {M : Factor c.toRingEquiv ι}
    (h : ∀ w : Fibre L v, SingleAt w.val c M) : Nonempty (Coordinates v c M) := by
  unfold SingleAt at h
  choose r t he hu hc hi ho using h
  refine ⟨⟨r,fun w ↦ (t w).comp (Pi.evalRingHom F w.val),he,hu,hc,
    fun w a ha ↦ hi w _ (ha w.val),?_⟩⟩
  intro w g i j a ha
  change t w (a w.val) = _
  rw [ha w]
  exact congrArg (fun A ↦ A i j) (ho w g)

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

theorem at_branch (b : Nonsplit.Branch J v)
    (ha : ∀ x, atField b.place (c.toRingEquiv x) = b.conjugation (atField b.place x)) :
    SingleAt b.place c (inertFactor (σ:=c.toRingEquiv) (τ:=b.conjugation)
      (placeTopology b.place) b.continuous_fraction_star (atField b.place) ha ι) := by
  let M := subgroup b.conjugation ι
  refine ⟨M.subtype,b.conjugation.toRingHom,fun _ ↦ rfl,
    fun g ↦ in_panel g.val,fun x ↦ (ha x).symm,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨b.star a,(b.conjugation_int a).symm⟩
  intro g
  exact (Hermitian.membership.mp g.prop).symm

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.Definite.Adelic
open Matrix Module NumberField Primes Reduction Completions Hermitian
open LatticeCount IsDedekindDomain Topology Filter
open scoped NumberField BigOperators Matrix Classical
universe u
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {w : Place L}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

open Control
variable [Algebra K L] {c : L ≃ₐ[K] L} {v : Place K}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    {J : FieldView K L}

open DescentPrime
variable {T : Type u} {S : Set (Place K)} {ℓ : ℕ}
    [IsGalois K L] (E : Arithmetic.{u}) (C : Catalogue S T)
    (A : Admissible J S ℓ) (hn : c ≠ 1)

theorem inert_coordinates (hs : ¬SplitAt J v) :
    Nonempty (Coordinates v c (atInert c C E A ι hn hs).M) := by
  let b := (Nonsplit.branch E A.degree (A.clean v) hs).some
  apply of_single
  intro w
  rw [only_place A.degree b w]
  have he : ∀ x, atField b.place (c.toRingEquiv x) = b.conjugation (atField b.place x) := by
    intro x
    exact (congrArg (atField b.place) (DFunLike.congr_fun (b.agrees A.degree c hn).symm x)).trans
      (b.equivariant x)
  exact at_branch b he

end BUFM.PositiveBG.PlaceRing.Definite.Adelic

end
end
