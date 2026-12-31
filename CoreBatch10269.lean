import CoreBatch10261
import CoreBatch10259


-- Positive.BeforeOrdinarity
section


/-! # The auxiliary Steinberg condition prior to local comparison at p -/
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
structure SteinbergLattice (κ : ℤ_[p] →+* V.D) (r₁ : GK K →* GL ι V.D) : Prop where
  model : SteinbergModel p r₁
  finite : CutAt.FiniteRamification r₁

omit [NumberField K] in
theorem SteinbergLattice.twist_by (h : SteinbergLattice κ r₁) (ht : Suitable κ τ) :
    SteinbergLattice κ (twist r₁ τ) := by
  refine ⟨steinberg_twist h.model ht.adic ht.torsion,?_⟩
  obtain ⟨S,hS,hs⟩ := h.finite
  obtain ⟨B,hB,hb⟩ := ht.ramified
  refine ⟨S ∪ B,hS.union hB,?_⟩
  intro v hv w hw x hx
  have he := hs v (fun a ↦ hv (.inl a)) w hw x hx
  have hu := hb v (fun a ↦ hv (.inr a)) w hw x hx
  apply Units.ext
  change (τ x).val • (r₁ x).val = _
  rw [he,hu,Units.val_one,one_smul]

omit [NumberField K] in
theorem SteinbergLattice.frame (h : SteinbergLattice κ r₁) (P : GL ι V.D) :
    SteinbergLattice κ (rebasis P r₁) := by
  refine ⟨steinberg_basis h.model P,?_⟩
  obtain ⟨S,hS,hs⟩ := h.finite
  refine ⟨S,hS,?_⟩
  intro v hv w hw x hx
  change P⁻¹ * r₁ x * P = _
  rw [hs _ hv _ hw _ hx,mul_one,inv_mul_cancel]


variable [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
    {T : GK L →* GL ι E} {W : GK L →* GL ι V.D}

theorem GoodTraces.before (h : GoodTraces j r₁ ρ) (A : Arithmetic.{u})
    (hs : Semisimple ρ.range) (Z : Parameter ρ (epsilon K p).ker) :
    SteinbergLattice κ r₁ := by
  obtain ⟨S,hS,ht⟩ := h.match_at_good
  exact ⟨⟨h.reduction,E,inferInstance,inferInstance,inferInstance,j.comp (inc V),ρ,hs,⟨Z⟩,
    dense_equality (A.fields.split K) h.integral h.associated hS ht⟩,h.finite⟩

theorem GoodTraces.extension (h : GoodTraces j W T) (A : Arithmetic.{u}) (Q : FieldView L K)
    (hs : Semisimple T.range) (Z : Parameter T (epsilon L p).ker) :
    SteinbergLattice κ (W.comp Q.emb) := by
  obtain ⟨S,hS,ht⟩ := h.match_at_good
  have he := dense_equality (A.fields.split L) h.integral h.associated hS ht
  exact ⟨⟨fun n ↦ (h.reduction n).comp_continuous Q.continuous,
    E,inferInstance,inferInstance,inferInstance,j.comp (inc V),T.comp Q.emb,
    semisimple_simple (simple_extension Q Z hs),parameter_extension Q Z,
    fun g ↦ he (Q.emb g)⟩,restrict_finite Q h.finite⟩


end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CuspidalSources
section


/-! # Parameters for the totally real and CM cuspidal spectra -/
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

/-- The totally real spectrum is restricted to weight-zero
self-dual cuspidal representations with Steinberg twists above p.
The CM spectrum is polarized, and its subcollection is conjugate
self-dual. These are parameters, with the required results stated
separately below. -/
structure Spectra.{a} where
  polarized : Collection.{a}
  selfDual : Collection.{a}
  real : ∀ {p : ℕ} [Fact p.Prime] {L E : Type a} [Field L] [NumberField L]
      [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
      {ι : Type a} [Fintype ι] [LinearOrder ι],
    (ℤ_[p] →+* E) → (GK L →* GL ι E) → Prop

variable (A₀ : Spectra.{u})

def Spectra.inclusion : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L K E : Type u} [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra L K] [Field E] [CharZero E] [IsAlgClosed E]
    [TopologicalSpace E] [T2Space E] {ι : Type u} [Fintype ι] [LinearOrder ι]
    (Q : FieldView L K) (i : ℤ_[p] →+* E) (ρ : GK K →* GL ι E),
      A₀.selfDual.attached Q i ρ → A₀.polarized.attached Q i ρ

def Spectra.cyclic : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L K E : Type u} [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra L K] [Field E] [CharZero E] [IsAlgClosed E]
    [TopologicalSpace E] [T2Space E] {ι : Type u} [Fintype ι] [LinearOrder ι]
    (Q : FieldView L K) (i : ℤ_[p] →+* E) (T : GK L →* GL ι E),
      RealBase L → Nonreal K → finrank L K = 2 → A₀.real i T →
      Simple (T.comp Q.emb).range → A₀.selfDual.attached Q i (T.comp Q.emb)

theorem Spectra.weaken (a : A₀.inclusion) (h : A₀.selfDual.models.realizes Q κ v) :
    A₀.polarized.models.realizes Q κ v := by
  obtain ⟨E,i₁,i₂,i₃,i₄,i₅,j,ρ,ha,b,hb⟩ := h
  exact ⟨E,i₁,i₂,i₃,i₄,i₅,j,ρ,a _ _ _ ha,b,hb⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SelfDualComparison
section


/-! # The exact conjugate self-dual hypothesis in the local comparison -/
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

variable (A₀ : Spectra.{u})

def Spectra.finiteTwist : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L K : Type u} [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra L K] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} [CharZero V.D] (Q : FieldView L K)
    (κ : ℤ_[p] →+* V.D) (s : GK K →* GL ι V.D) (t : GK K →* GL ι V.D),
    A₀.polarized.models.realizes Q κ s → FiniteChange s t →
    A₀.polarized.models.realizes Q κ t

def Spectra.multiplicityOne : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L K : Type u} [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra L K] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} [CharZero V.D] (Q : FieldView L K)
    (κ : ℤ_[p] →+* V.D) (s : GK K →* GL ι V.D)
    (σ : GK K →* GK K) (x : GK L) (ψ : L →+* ℂ) (J : GL ι V.D),
    RealBase L → Nonreal K → finrank L K = 2 → RealLift ψ x →
    (∀ g, Q.emb (σ g) * x = x * Q.emb g) →
    A₀.polarized.models.realizes Q κ s →
    Equation σ s J (cyclicPower K κ ((Fintype.card ι : ℤ)-1)) →
    A₀.selfDual.models.realizes Q κ s

def Spectra.periodComparison : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L K : Type u} [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra L K] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} [CharZero V.D] (Q : FieldView L K)
    (κ : ℤ_[p] →+* V.D) (s : GK K →* GL ι V.D),
    2 ≤ Fintype.card ι → A₀.selfDual.models.realizes Q κ s →
    ∃ (E : Type u) (_ : Field E) (j : FractionRing V.D →+* E),
      ∀ v : atPrime K p, ∀ w, Above w v.val → Nonempty (SteinbergInput j κ s w 1)

structure Correspondence (A₀ : Spectra.{u}) : Prop where
  includes : A₀.inclusion
  quadratic : A₀.cyclic
  twist : A₀.finiteTwist
  descent : A₀.multiplicityOne
  comparison : A₀.periodComparison

variable {A₀} [CharZero V.D]

theorem Correspondence.ordinary (a : Correspondence A₀) (hn : 2 ≤ Fintype.card ι)
    (h : A₀.selfDual.models.realizes Q κ v) (hs : SteinbergLattice κ v) :
    ∃ (E : Type u) (_ : Field E) (j : FractionRing V.D →+* E), InitialPeriods j κ v := by
  obtain ⟨E,i,j,he⟩ := a.comparison Q κ v hn h
  exact ⟨E,i,j,hs.model,hs.finite,he⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CyclicInitialPeriods
section


/-! # Cyclic base change of the odd cohomological point -/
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

variable (A₀ : Spectra.{u})

variable {A₀} [CharZero V.D]

variable [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]

omit [CharZero V.D] in
theorem GoodTraces.attach [Nonempty ι]
    (a : A₀.polarized.attached Q (j.comp ((inc V).comp κ)) ρ) (h : GoodTraces j r₁ ρ)
    (A : Arithmetic.{u}) (hs : Semisimple ρ.range) (Z : Parameter ρ (epsilon K p).ker) :
    A₀.polarized.models.realizes Q κ r₁ := by
  obtain ⟨S,hS,ht⟩ := h.match_at_good
  have he := dense_equality (A.fields.split K) h.integral h.associated hS ht
  obtain ⟨_,B,hB⟩ := Z.realize A.fields.endDensity hs (s := scalarExtension j r₁) he
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,j,ρ,a,B,hB⟩

theorem GoodTraces.over_CM (h : GoodTraces j W T) (A : Arithmetic.{u}) (G : Correspondence A₀)
    (a : A₀.real (j.comp ((inc V).comp κ)) T) (hs : Semisimple T.range)
    (Z : Parameter T (epsilon L p).ker) (hn : 2 ≤ Fintype.card ι)
    (Q : FieldView L K) (hr : RealBase L) (hi : Nonreal K) (hd : finrank L K = 2) :
    A₀.polarized.models.realizes Q κ (W.comp Q.emb) ∧
    ∃ (E' : Type u) (_ : Field E') (e : FractionRing V.D →+* E'),
      InitialPeriods e κ (W.comp Q.emb) := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hac := G.quadratic Q _ T hr hi hd a (simple_extension Q Z hs)
  obtain ⟨S,hS,ht⟩ := h.match_at_good
  have he := dense_equality (A.fields.split L) h.integral h.associated hS ht
  obtain ⟨_,B,hB⟩ := Z.realize A.fields.endDensity hs (s := scalarExtension j W) he
  have hcm : A₀.selfDual.models.realizes Q κ (W.comp Q.emb) :=
    ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,j,
      T.comp Q.emb,hac,B,fun g ↦ hB (Q.emb g)⟩
  exact ⟨A₀.weaken G.includes hcm,G.ordinary hn hcm (h.extension A Q hs Z)⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.UnorderedCorrection
section


/-! # Finite corrections independent of the local parameter at the coefficient prime -/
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
theorem normalized_lattice {a : GK K →* (ResidueField V.D)ˣ} (ha : IsLocallyConstant a)
    (hμ : IntegralChar τ) (h : SteinbergLattice κ (twist r₁ τ))
    {χ : GK K →* V.Dˣ} (hb : ∃ b, χ = repair (twist r₁ (τ / corrector a τ)) b)
    (hf : (Set.range χ).Finite) (P : GL ι V.D) :
    SteinbergLattice κ (rebasis P (twist (twist r₁ (τ / corrector a τ)) χ)) ∧
    IsLocallyConstant (corrector a τ) ∧ IsLocallyConstant χ := by
  have hc := corrector_lc ha hμ.residue_lc
  have hi : IsLocallyConstant (corrector a τ)⁻¹ := hc.comp (fun x ↦ x⁻¹)
  have h₀ : SteinbergLattice κ (twist r₁ (τ / corrector a τ)) := by
    rw [quotient_twist]
    exact h.twist_by (finite_suitable _ hi)
  obtain ⟨b,rfl⟩ := hb
  have hf' := (correction_precision h₀.model.reductions b).finite_lc hf
  exact ⟨(h₀.twist_by (finite_suitable κ hf')).frame P,hc,hf'⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.LatticeBeforeComparison
section



/-! # The polarized dyadic lattice before any appeal to local compatibility above two -/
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
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
omit [NumberField M] [NumberField N] [NumberField H] in
theorem signed_lattice [Unique O] (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hb : b.f = i.comp f)
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (D₀.mat (d (Q'.emb g))))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i (D₀.mat (d x')))
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    (hw : ∀ g, μ (σ' g) * μ g * ν g = θ g)
    (hf : (Set.range θ).Finite)
    (hdet : (Set.range (GeneralLinearGroup.det.comp (Dwork.Correction.twist r₀ μ))).Finite)
    (hm : IntegralChar μ)
    (h₀ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SteinbergLattice b.κ (Dwork.Correction.twist r₀ μ)) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    Fields Y I' Q' W' a'.enter σ' ∧
      ∃ (v : GK K →* GL (Rows (D.JAny × Fin n) O) R.D)
      (B : GL (Rows (D.JAny × Fin n) O) R.D),
      OriginLattice (D.modelAny P) (D.conjugate c) 1 b.f a'.enter σ' v B ∧
      SteinbergLattice b.κ v ∧ FiniteChange (Dwork.Correction.twist r₀ μ) v := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := a.section_signs a' hx he hx' hi hq hs hd
  have hx₀ : W'.emb x' = c := by
    rw [hw',hx',he]
  refine ⟨a'.fields hx₀ hs,?_⟩
  rw [hb]
  let m' := Y.extendDyadic _ f pr m i
  obtain ⟨L₀,χ,B,hb',hχ,ho⟩ := Y.dyadic_origin_with_det _ _ m' h₁ h₂ h₃ h₄ h₅
    hW hJ hJ' h hw hf hdet
  obtain ⟨hr,hl,hu⟩ := normalized_lattice m'.cont hm h₀ hb' hχ L₀
  exact ⟨_,B,ho,hr,finite_change hl hu _ _ L₀⟩


end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicSelfDual
section



/-! # Self-duality precedes the local comparison at two -/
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

variable (A₀ : Spectra.{u})

variable {A₀} [CharZero V.D]

variable {m : ℕ} {x : GK L} {ψ : L →+* ℂ}

omit [NumberField K] [Fact p.Prime] [CharZero V.D] in
theorem retwist (s : GK K →* GL ι V.D) (χ : GK K →* V.Dˣ) :
    twist (Dwork.Correction.twist s χ⁻¹) χ = s := by
  rw [twist_pair]
  ext g : 1
  apply Units.ext
  change ((χ⁻¹ * χ) g).val • (s g).val = (s g).val
  simp

theorem Correspondence.dyadic (a : Correspondence A₀) (hp : p = 2) (hr : RealBase L)
    (hi : Nonreal K) (hd : finrank L K = 2) (hx : RealLift ψ x)
    (hs : ∀ g, Q.emb (σ g) * x = x * Q.emb g)
    (h₂ : 2 ≤ Fintype.card ι) (hc : Fintype.card ι = 2*m+1)
    (hw : A₀.polarized.models.realizes Q κ r₁)
    (hv : SteinbergLattice κ v) (he : Equation σ v P 1)
    (hf : FiniteChange (Dwork.Correction.twist r₁ (cyclicPower K κ (-(m:ℤ)))) v) :
    A₀.polarized.models.related Q κ σ 1 v P ∧
    ∃ (E' : Type u) (_ : Field E') (e : FractionRing V.D →+* E'),
      InitialPeriods e κ (Dwork.Correction.twist v (cyclicPower K κ (-(m:ℤ)))⁻¹) := by
  have hξ := dyadic_centering (κ := κ) hp hs hc
  have h₀ := hξ.csd he
  have h₁ := a.twist Q κ _ _ hw (uncenter hf)
  have h₂' := a.descent Q κ _ σ x ψ P hr hi hd hx hs h₁ h₀
  have hz : (cyclicPower K κ (-(m:ℤ)))⁻¹ = cyclicPower K κ m := by
    ext g : 1
    change (weight κ g ^ (-(m:ℤ)))⁻¹ = weight κ g ^ (m:ℤ)
    rw [zpow_neg,inv_inv]
  refine ⟨A₀.polarized.models.of_twist hw hξ hf he,a.ordinary h₂ h₂' ?_⟩
  rw [hz]
  exact hv.twist_by (dyadic_suitable hp κ m)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.DyadicPeriodsLast
section


/-! # Ordinarity at two after the self-dual correction -/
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

variable (A₀ : Spectra.{u})

variable {A₀} [CharZero V.D]

variable {m : ℕ} {x : GK L} {ψ : L →+* ℂ}
    {F : Type u} [Field F] [NumberField F] [Algebra F K]

theorem ord_after_correction (a : Correspondence A₀) (hp : p = 2) (hr : RealBase L)
    (hi : Nonreal K) (hd : finrank L K = 2) (hx : RealLift ψ x)
    (hs : ∀ g, Q.emb (σ g) * x = x * Q.emb g)
    (h₂ : 2 ≤ Fintype.card ι) (hc : Fintype.card ι = 2*m+1)
    (hw : A₀.polarized.models.realizes Q κ r₁)
    (hv : SteinbergLattice κ v) (he : Equation σ v P 1)
    (hf : FiniteChange (twist r₁ (cyclicPower K κ (-(m:ℤ)))) v)
    (W₀ : FieldView F K) (hin : SinglePrime.FullInertia F p) :
    A₀.polarized.models.related Q κ σ 1 v P ∧ SeedConditions κ v := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ha,_,_,_,hd⟩ := a.dyadic hp hr hi hd hx hs h₂ hc hw hv he hf
  have h := (hd.seed W₀ hin).twist_by (dyadic_suitable hp κ (-(m:ℤ)))
  rw [retwist] at h
  exact ⟨ha,h⟩

omit [CharZero V.D] in
theorem shift_lattice {μ : GK K →* V.Dˣ}
    (h : SteinbergLattice κ (twist v μ)) (hp : p = 2) (m : ℕ) :
    SteinbergLattice κ (twist v (μ * cyclicPower K κ (-(m:ℤ)))) := by
  rw [← twist_pair]
  exact h.twist_by (dyadic_suitable hp κ _)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.DyadicFromTraces
section


/-! # The dyadic construction from the good Frobenius traces before application at p -/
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
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}
omit [NumberField M] [NumberField N] in
theorem dyadic_from_traces [Unique O] (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hb : b.f = i.comp f)
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (D₀.mat (d (Q'.emb g))))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i (D₀.mat (d x')))
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    {Ω : Type u} [Field Ω] [CharZero Ω] {n₀ m₀ : ℕ} [NeZero n₀]
    {S : Rows (D.JAny × Fin n) O → ZMod n₀}
    {u : (K →ₐ[ℚ] Ω) → (ZMod n₀)ˣ}
    {X : Dwork.Hecke.Frobenius K (GK K) R.D Ω}
    (hz : ∑ i, S i = 0) (hin : Function.Injective S) (ho : Odd n₀)
    (hc : Fintype.card (Rows (D.JAny × Fin n) O) = 2*m₀+1)
    (ht : Dwork.Hecke.Label X (GeneralLinearGroup.det.comp r₀)
      (fun φ ↦ ∑ a, Dwork.Fermat.hodgeAt (u φ) S a))
    (hu : Dwork.Hecke.Label X μ (fun φ ↦ Dwork.Fermat.shift (u φ) S))
    (hε : Dwork.Hecke.Label X (cyclicPower K b.κ (-1)) (fun _ ↦ -1))
    (hp : p = 2) (hf : SinglePrime.FullInertia F p) (W : FieldView F K)
    (hm : IntegralChar μ)
    (h₂ : 2 ≤ Fintype.card (Rows (D.JAny × Fin n) O))
    (hgood : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      GoodTraces e (twist r₀ μ) T)
    (hsemi : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Semisimple T.range)
    (Z : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Parameter T (epsilon K p).ker)
    (hT : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      A₀.polarized.attached Q' (e.comp ((inc R).comp b.κ)) T)
    (L₀ : Correspondence A₀) (G : LevelObligation A₀.polarized.models E₀ Y) : Supplied E₀ Y := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  letI : Nonempty (Rows (D.JAny × Fin n) O) := Fintype.card_pos_iff.mp (by omega)
  have h₀ := shift_lattice (hgood.before (κ := b.κ) E₀ hsemi Z) hp m₀
  let τ := μ * cyclicPower K b.κ (-(m₀:ℤ))
  let δ := τ.comp σ' * τ * ν
  have hδ (g : GK K) : τ (σ' g) * τ g * ν g = δ g := rfl
  have hl := Dwork.Hecke.center_label hu hε m₀
  obtain ⟨hu',hd'⟩ := Dwork.Hecke.centered_finiteness hz hin ho hc ht hl
    (det_precision h₀.model.reductions) h hδ
  obtain ⟨a₀,v,B,h₁,h₂',h₃⟩ := a.signed_lattice a' hx he hx' hw' hi hq hs hd m
    hb hW hJ hJ' h hδ hu' hd' (Dwork.Hecke.corrected_precision hm m₀) h₀
  obtain ⟨ψ',hψ⟩ := w.lifts_real (x := x') (show RealLift ψ (w.emb x') from hx'.symm ▸ hx)
  have hq' := h₁.pairing
  rw [seedFactor.trivial] at hq'
  have ht' := hgood.attach hT E₀ hsemi Z
  obtain ⟨hr,h₄⟩ := ord_after_correction L₀ hp a'.real a'.nonreal a'.degree hψ hs h₂ hc
    ht' h₂' hq' (by rw [twist_pair]; exact h₃) W hf
  apply a₀.from_source A₀.polarized.models E₀ b h₁ h₄ G
  rw [seedFactor.trivial]
  exact hr


end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicTraceFibre
section


/-! # The input over the final CM field, with no ordinarity premise -/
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
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}
inductive DyadicTraceFibre (A₀ : Spectra.{u}) (Y : D.LaunchAny P J c 1 O) : Prop
  | point {N : Type u} [Field N] [NumberField N]
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    {x : GK L} {ψ : L →+* ℂ}
    (a : Realization Y I Q W₀)
    {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

{k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ : GK K →* R.Dˣ}
    [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}
    [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}
    (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hb : b.f = i.comp f)
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (D₀.mat (d (Q'.emb g))))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i (D₀.mat (d x')))
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    {Ω : Type u} [Field Ω] [CharZero Ω] {n₀ m₀ : ℕ} [NeZero n₀]
    {S : Rows (D.JAny × Fin n) O → ZMod n₀}
    {u : (K →ₐ[ℚ] Ω) → (ZMod n₀)ˣ}
    {X : Dwork.Hecke.Frobenius K (GK K) R.D Ω}
    (hz : ∑ i, S i = 0) (hin : Function.Injective S) (ho : Odd n₀)
    (hc : Fintype.card (Rows (D.JAny × Fin n) O) = 2*m₀+1)
    (ht : Dwork.Hecke.Label X (GeneralLinearGroup.det.comp r₀)
      (fun φ ↦ ∑ a, Dwork.Fermat.hodgeAt (u φ) S a))
    (hu : Dwork.Hecke.Label X μ (fun φ ↦ Dwork.Fermat.shift (u φ) S))
    (hε : Dwork.Hecke.Label X (cyclicPower K b.κ (-1)) (fun _ ↦ -1))
    (W : FieldView F K)
    (hm : IntegralChar μ)
    (h₂ : 2 ≤ Fintype.card (Rows (D.JAny × Fin n) O))
    (hgood : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      GoodTraces e (twist r₀ μ) T)
    (hsemi : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Semisimple T.range)
    (Z : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Parameter T (epsilon K p).ker)
    (hT : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      A₀.polarized.attached Q' (e.comp ((inc R).comp b.κ)) T)

omit [NumberField M] in
theorem DyadicTraceFibre.supply [Unique O] (hp : p = 2) (hf : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (G : LevelObligation A₀.polarized.models E₀ Y) (H₀ : DyadicTraceFibre A₀ Y) : Supplied E₀ Y := by
  cases H₀ with
  | point a a' hx he hx' hw' hi hq hs hd m hb hW hJ hJ' h hz hin ho hc ht hu hε W hm h₂ hgood hsemi Z hT =>
    exact a.dyadic_from_traces A₀ E₀ a' hx he hx' hw' hi hq hs hd m hb hW hJ hJ' h hz hin ho hc ht
      hu hε hp hf W hm h₂ hgood hsemi Z hT L₀ G


end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
