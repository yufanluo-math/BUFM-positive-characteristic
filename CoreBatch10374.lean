import CoreBatch00369
import CoreBatch10355
import CoreBatch00345
import CoreBatch10277
import CoreBatch00381
import CoreBatch00756
import CoreBatch10293
import CoreBatch10351
import CoreBatch10327
import CoreBatch10349
import CoreBatch10371
import CoreBatch10321
import CoreBatch10365
import CoreBatch10357
import CoreBatch10308
import CoreBatch10302
import CoreBatch10369
import CoreBatch10360


-- Positive.ComponentsAtBase
section



/-! # A spherical component at the base level -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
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
variable {A₀ : Spectra.{u}} {Φ : WeilSpectrum A₀}

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι D₀.D)
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K'] [DecidableEq N.J]


open Jacquet Jacquet.UnitaryForm
variable {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y} {σ : D'.G}
    {hx : ExactSupport X}

def ComponentsAtBase (κ : ℤ_[p] →+* D₀.D) (hs : ContainsP S p) (j : ℂ ≃+* F) :=
  ∀ Y : Submodule F (D.A → F), ∀ a : D.model.AutomorphicPart Y,
    FixSpace (F:=F) (V:=↥Y) (a.whole.comp D.B.base.subtype) ≠ ⊥ →
      ∃ V : Transfer L ρ κ hs j, ∀ z : FixedPlace N,
        (D.site X sp z).component a (ComplexRoots.root j.toRingHom z.z.v) (V.complex.strings j z.z)

variable {D X sp}

theorem ComponentsAtBase.shapes (h : D.ComponentsAtBase X sp κ hs j) :
    D.Shapes X sp κ hs j := by
  intro Y a ha
  obtain ⟨V,hV⟩ := h Y a ha
  exact ⟨V,fun z ↦ (hV z).realizes⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.RecoverProjectorCoordinates
section



/-! # Coordinates of an injection into a character subspace -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Frame
open Matrix Module
universe u
variable {N E W ι H : Type u} [Field N] [Field E] [Fintype W] [DecidableEq W]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {a : H →* Matrix W W N} {χ : H →* Nˣ} {c : N}
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

/-- A full set of independent vectors transforming by the selected character
gives an invertible coordinate matrix in any frame of the Fourier projector. -/
theorem coordinates [CharZero N] (F : Frame (part a χ c) ι) (hc : c * (Fintype.card H : N) = 1)
    (j : N →+* E) (X : Matrix W ι E) (hx : Function.Injective X.mulVec)
    (hw : ∀ g v, j.mapMatrix (a g) *ᵥ (X *ᵥ v) = j (χ g).val • (X *ᵥ v)) :
    ∃ C : GL ι E, C.val = F.L.map j * X ∧ F.U.map j * C.val = X := by
  haveI : CharZero E := by
    exact charZero_of_injective_ringHom (f := j) j.injective
  have he : F.U.map j * (F.L.map j * X) = X := by
    apply Matrix.ext_of_mulVec_single
    intro i
    let v : ι → E := Pi.single i (1 : E)
    obtain ⟨y,hy⟩ := (image_after_scalars (MulEquiv.refl H) j F hc (X *ᵥ v)).mp (by
      intro g
      exact hw g v)
    change _ *ᵥ v = X *ᵥ v
    rw [← mulVec_mulVec,← mulVec_mulVec,← hy,mulVec_mulVec _ (F.L.map j),
      ← Matrix.map_mul,F.lu,Matrix.map_one _ (map_zero j) (map_one j),one_mulVec]
  have hi : Function.Injective (F.L.map j * X).mulVec := by
    intro v w h
    apply hx
    rw [← he,← mulVec_mulVec,← mulVec_mulVec w,h]
  exact ⟨(Matrix.mulVec_injective_iff_isUnit.mp hi).unit,rfl,he⟩

end BUFM.Dwork.DualPair.Integral.Frame

end
end


-- Positive.IntertwiningOnAnEigenspace
section


/-! # Recovering the conjugacy from equivariance in the ambient representation -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Frame
open Matrix Module
universe u
variable {N E W ι H : Type u} [Field N] [Field E] [Fintype W] [DecidableEq W]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {a : H →* Matrix W W N} {χ : H →* Nˣ} {c : N}
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

/-- Only the elements indexed by I have to intertwine. In particular, the
two systems need not already be isomorphic on the base of a covering. -/
theorem conjugate_on [CharZero N] (F : Frame (part a χ c) ι)
    (hc : c * (Fintype.card H : N) = 1) (j : N →+* E)
    (X : Matrix W ι E) (hx : Function.Injective X.mulVec)
    (hw : ∀ g v, j.mapMatrix (a g) *ᵥ (X *ᵥ v) = j (χ g).val • (X *ᵥ v))
    {Δ : Type u} [Group Δ] (r : Δ →* Matrix W W N)
    (hr : ∀ g, r g * part a χ c = part a χ c * r g)
    {I : Type u} (t : I → Δ) (s : I → GL ι E)
    (hs : ∀ i v, j.mapMatrix (r (t i)) *ᵥ (X *ᵥ v) = X *ᵥ ((s i).val *ᵥ v)) :
    ∃ C : GL ι E, ∀ i, C * GeneralLinearGroup.map j (F.cut r hr (t i)) * C⁻¹ = s i := by
  obtain ⟨C,hC,hu⟩ := F.coordinates hc j X hx hw
  refine ⟨C⁻¹,fun i ↦ ?_⟩
  have hi : (r (t i)).map j * X = X * (s i).val := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact hs i _
  rw [inv_inv, _root_.mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Units.ext
  change (F.L * r (t i) * F.U).map j * C.val = C.val * (s i).val
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.mul_assoc,hu,Matrix.mul_assoc,hi,hC,Matrix.mul_assoc]

end BUFM.Dwork.DualPair.Integral.Frame

end
end


-- Positive.TheEulerFormulaOnTheAbsoluteGroupOfTheCompletion
section




/-! # The local Euler characteristic on the absolute group of the completed field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction NumberField
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

namespace Sites
open Primes Primes.Catalogue Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
open scoped Classical
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open PlaceRing Completions Control
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits

def CompletedEuler (K : Type u) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ (v : Place K), ∀ (b : ℕ), 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M]
    (A : Action (AlgebraicUnits.Chart.Loc v) M), IsLocallyConstant A →
    (∀ x, p^b • x = (0 : M)) →
    h₁ A = h₀ A * h₂ A * Nat.card (O v ⧸ modulus (Nat.card M) (O v))

omit [Fact p.Prime] in
theorem CompletedEuler.nonarch (h : CompletedEuler K p) : NonarchEuler K p := by
  intro v w hw b hb M _ _ A ha hm
  let e := (chart_exists hw).some.onto hw
  have ht := h v b hb M (A.comp e.toMonoidHom) (ha.comp_continuous e.continuous) hm
  rwa [CompactSupport.Chart.first_count,CompactSupport.Chart.fixed_count,
    CompactSupport.Chart.second_count] at ht

end Sites
end BUFM.PositiveBG

end
end


-- Positive.AllDegreesAtTheTwoPrimes
section


/-! # The integral pencil with the full graded cohomology at good fibres -/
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

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive WholeFibreActions (B : Rings.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (C : Betti A e hz) (types : C.LocalTypes)
    (T : EtaleStalk C (quadraticSign Q d) k 2)
    (R : EtaleStalk C (quadraticSign Q d) k₁ ℓ)
    (ot : T.middle.allAtOrigin Q P hz) (oh : R.middle.allAtOrigin Q P hz)
    (M : IntegralModel (quadraticSign Q d) pr) (Y : M.Lisse R.middle)
    (ha : A.w (A.a^D.m) = 1)
    (points : GradedSections B hn P e hz T.middle R.middle M ha)

def WholeFibreFamilies (B : Rings.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        WholeFibreActions B Q hn d hz e k ℓ hd k₁

theorem WholeFibreActions.integral (h : WholeFibreActions B Q hn d hz e k ℓ hd k₁) :
    IntegralActions B Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A C types T R ot oh M Y ha points =>
    exact .sheaves pr cont P classify A C types T R
      (Middle.allAtOrigin.restrict T.middle Q P hz ot)
      (Middle.allAtOrigin.restrict R.middle Q P hz oh) M Y ha points.middle

theorem WholeFibreFamilies.integral (h : WholeFibreFamilies B) : IntegralFamilies B := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).integral⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheCyclotomicCharacterInTheChosenCoefficientField
section



/-! # The cyclotomic character in a given realization of the period functor -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}

def rationalCyc (χ : H →* ℤ_[p]ˣ) : H →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp χ

structure WithPeriodMaps (κ : ℤ_[p] →+* F) (s : H →* Matrix (Fin n) (Fin n) F)
    (u₁ : I →* H) (χ : H →* ℤ_[p]ˣ)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (A : I → Matrix (Fin n) (Fin n) F) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  Y : Description κ ν Φ M
  weak : Y.period.forget.WeaklyAdmissible ⊤
  J : Y.Comparisons s u₁ (rationalCyc χ) B c
  inertia : ∀ t z, Y.X.read (Y.X.op (J.restrict t) z) = A t *ᵥ Y.X.read z


def WithPeriodMaps.finite (Z : WithPeriodMaps κ s u₁ χ B c ν Φ A)
    (hf : SameFixed B) (ht : TatePeriod B (fun g ↦ rationalCyc χ (u₁ g)))
    (he : ∀ g, ε g = (κ (χ (u₁ g)).val)⁻¹) : NumberedComparison κ s u₁ ε ν Φ A := by
  letI := Z.scalar
  letI := Z.normal
  have e (g : I) : ε g = (scalarCyc F (rationalCyc χ) (u₁ g))⁻¹ := by
    change ε g = (algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] (χ (u₁ g)).val))⁻¹
    rw [Z.Y.agrees,j,IsFractionRing.lift_algebraMap,he]
  exact {
    M := Z.M
    Y := Z.Y
    weak := Z.weak
    J := Z.J.correspondence hf ht e
    inertia := Z.inertia
  }

end BUFM.Periods.LocalComparison

end
end


-- Positive.SemistableRealizationsInTheFixedRationalRing
section


/-! # Using one period ring for all realizations at the given place -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}

namespace DeRhamData
variable {D : DeRhamData H G S F} {g : G} {j : I →* G}

def fromBases (D : DeRhamData H G S F) (g : G) (j : I →* G)
    (κ : ℤ_[p] →+* F) (u₁ : I →* H) (χ : H →* ℤ_[p]ˣ)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q) : Prop :=
  ∀ {n : ℕ} [NeZero n] (s : H →* Matrix (Fin n) (Fin n) F)
    (ρ : G →* Matrix (Fin n) (Fin n) F),
    D.realizes s (fun _ ↦ counts (fun a : Fin n ↦ (a.val:ℤ))) ρ →
      Nonempty (WithPeriodMaps κ s u₁ χ B c ν (ρ g) (fun x ↦ ρ (j x)))


theorem fromBases.over (h : D.fromBases g j κ u₁ χ B c ν)
    (hf : SameFixed B) (ht : TatePeriod B (fun t ↦ rationalCyc χ (u₁ t)))
    (he : ∀ g, ε g = (κ (χ (u₁ g)).val)⁻¹) :
    D.overFinite g j κ u₁ ε ν := by
  intro n _ s ρ hr
  obtain ⟨Z⟩ := h s ρ hr
  exact ⟨Z.finite hf ht he⟩

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.ARealizationWithTheIndividualCompletedPeriods
section



/-! # Realizations with the individual completed periods at a coefficient place -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

structure WithLabels (κ : ℤ_[p] →+* F) (s : H →* Matrix (Fin n) (Fin n) F)
    (u₁ : I →* H) (χ : H →* ℤ_[p]ˣ)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (A : I → Matrix (Fin n) (Fin n) F)
    (F₀ : IntermediateField ℚ_[p] (TateFixed.A p)) (d : I →* TateFixed.G p) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  Y : Description κ ν Φ M
  weak : Y.period.forget.WeaklyAdmissible ⊤
  J : Y.LabelledComparison s u₁ (rationalCyc χ) B c F₀ d
  inertia : ∀ t z, Y.X.read (Y.X.op (J.restrict t) z) = A t *ᵥ Y.X.read z


def WithLabels.bases (Z : WithLabels κ s u₁ χ B c ν Φ A F₀ d)
    (hc : Covers F₀ d) (he : ∀ g, χ (u₁ g) = TateFixed.χ (d g))
    (hs : senRational) (ht : hyodo) : WithPeriodMaps κ s u₁ χ B c ν Φ A := by
  letI := Z.scalar
  letI := Z.normal
  have e (g : I) : (rationalCyc χ (u₁ g)).val =
      algebraMap ℤ_[p] ℚ_[p] (TateFixed.χ (d g)).val := by
    rw [← he]
    rfl
  exact {
    M := Z.M
    Y := Z.Y
    weak := Z.weak
    J := Z.J.bases hc e hs ht
    inertia := Z.inertia
  }

namespace DeRhamData
variable {D : DeRhamData H G S F} {g : G} {j : I →* G}

def fromLabels (D : DeRhamData H G S F) (g : G) (j : I →* G)
    (κ : ℤ_[p] →+* F) (u₁ : I →* H) (χ : H →* ℤ_[p]ˣ)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (F₀ : IntermediateField ℚ_[p] (TateFixed.A p)) (d : I →* TateFixed.G p) : Prop :=
  ∀ {n : ℕ} [NeZero n] (s : H →* Matrix (Fin n) (Fin n) F)
    (ρ : G →* Matrix (Fin n) (Fin n) F),
    D.realizes s (fun _ ↦ counts (fun a : Fin n ↦ (a.val:ℤ))) ρ →
      Nonempty (WithLabels κ s u₁ χ B c ν (ρ g) (fun x ↦ ρ (j x)) F₀ d)


omit [Nontrivial R] in
theorem fromLabels.bases (h : D.fromLabels g j κ u₁ χ B c ν F₀ d)
    (hc : Covers F₀ d) (he : ∀ g, χ (u₁ g) = TateFixed.χ (d g))
    (hs : senRational) (ht : hyodo) : D.fromBases g j κ u₁ χ B c ν := by
  intro n _ s ρ hr
  obtain ⟨Z⟩ := h s ρ hr
  exact ⟨Z.bases hc he hs ht⟩

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.OneContinuousRealizationWithItsLinePeriods
section



/-! # The continuous realization with its actual line periods -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F] [T1Space F] [IsTopologicalRing F]

structure WithLines (κ : ℤ_[p] →+* F) (s : H →* Matrix (Fin n) (Fin n) F)
    (u₁ : I →* H)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (A : I → Matrix (Fin n) (Fin n) F)
    (F₀ : IntermediateField ℚ_[p] (TateFixed.A p)) (d : I →* TateFixed.G p) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  Y : Description κ ν Φ M
  weak : Y.period.forget.WeaklyAdmissible ⊤
  J : Y.LineComparison s u₁ B c F₀ d
  inertia : ∀ t z, Y.X.read (Y.X.op (J.restrict t) z) = A t *ᵥ Y.X.read z


variable [IsAlgClosed F] [FiniteDimensional ℚ_[p] F₀]

def WithLines.labelled (Z : WithLines κ s u₁ B c ν Φ A F₀ d)
    (hc : Covers F₀ d) (he : ∀ g, χ (u₁ g) = TateFixed.χ (d g))
    (hκ : Continuous (fun g ↦ κ (χ (u₁ g)).val))
    (hp : TatePeriod B (fun g ↦ rationalCyc χ (u₁ g))) (ht : hyodo) :
    WithLabels κ s u₁ χ B c ν Φ A F₀ d := by
  letI := Z.scalar
  letI := Z.normal
  have e (g : I) : (rationalCyc χ (u₁ g)).val =
      algebraMap ℤ_[p] ℚ_[p] (TateFixed.χ (d g)).val := by
    rw [← he]
    rfl
  have e' : Continuous ((scalarCyc F (rationalCyc χ)).comp u₁) := by
    change Continuous (fun g ↦ algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] (χ (u₁ g)).val))
    simp only [Z.Y.agrees,j,IsFractionRing.lift_algebraMap]
    exact hκ
  exact {
    M := Z.M
    Y := Z.Y
    weak := Z.weak
    J := Z.J.labelled e e' hp ht hc
    inertia := Z.inertia
  }

end BUFM.Periods.LocalComparison

end
end


-- Positive.LocalComparisonWithoutACharacterTable
section


/-! # Local comparison from line periods without a separate character table -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F] [T1Space F] [IsTopologicalRing F]

namespace DeRhamData
variable {D : DeRhamData H G S F} {g : G} {j : I →* G}

def fromLines (D : DeRhamData H G S F) (g : G) (j : I →* G)
    (κ : ℤ_[p] →+* F) (u₁ : I →* H)
    (B : I → R →ₐ[ℚ_[p]] R) (c : I → R) (ν : Slope F q)
    (F₀ : IntermediateField ℚ_[p] (TateFixed.A p)) (d : I →* TateFixed.G p) : Prop :=
  ∀ {n : ℕ} [NeZero n] (s : H →* Matrix (Fin n) (Fin n) F)
    (ρ : G →* Matrix (Fin n) (Fin n) F),
    D.realizes s (fun _ ↦ counts (fun a : Fin n ↦ (a.val:ℤ))) ρ →
      Nonempty (WithLines κ s u₁ B c ν (ρ g) (fun x ↦ ρ (j x)) F₀ d)


variable [IsAlgClosed F] [FiniteDimensional ℚ_[p] F₀]

theorem fromLines.labelled (h : D.fromLines g j κ u₁ B c ν F₀ d)
    (hc : Covers F₀ d) (he : ∀ g, χ (u₁ g) = TateFixed.χ (d g))
    (hκ : Continuous (fun g ↦ κ (χ (u₁ g)).val))
    (hp : TatePeriod B (fun g ↦ rationalCyc χ (u₁ g))) (ht : hyodo) :
    D.fromLabels g j κ u₁ χ B c ν F₀ d := by
  intro n _ s ρ hr
  obtain ⟨Z⟩ := h s ρ hr
  exact ⟨Z.labelled hc he hκ hp ht⟩

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.TheSpecialFibreWithItsAbsoluteDegrees
section



/-! # The special fibre of the pencil before dividing out the coefficient multiplicity -/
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

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def rationalDegrees (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K), Above w v.val →
    letI := res_max v.val
    r.geometric = 0 → ∃ Y : CommonFibre p e (Closure V.D),
      Y.ξ = Units.map (localMap V).toMonoidHom ξ ∧
      Y.gradedAtFermat (bettiSymmetries X (fraction_root (localMap V) (inject_local V) hx))
        (fun g : decomp w ↦ (intoClosure (V := V) κ.toRingHom).mapMatrix (T.matrixAt (J.inside g.val)))
        ((Units.map ((localMap V).comp κ.toRingHom).toMonoidHom).comp
          ((epsilon K p).comp (decomp w).subtype))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in

theorem rationalDegrees.component {x : K} (h : T.rationalDegrees J κ hx x) :
    T.rationalComponent J κ hx x := by
  intro v r w hw h₀
  obtain ⟨Y,hξ,hY⟩ := h v r w hw h₀
  exact ⟨Y,hξ,hY.component⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.WeakPrimeInduction
section



/-! # A prime induction input with the weak Satake identities -/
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



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

/-- Prime cyclic automorphic induction. The two polynomial tests
record the self-twist and the lifting of the lower class to the
isobaric sum of the upper conjugates. -/
def WeakInduction : Prop :=
  ∀ {K X : Type u} [Field K] [NumberField K] [Group X] [Fintype X] [IsCyclic X]
    {ℓ n : ℕ} [Fact ℓ.Prime] (q : GK K →* X) (t : X → GK K)
    (U W : Subgroup X) {P : Type u} [CommGroup P] (d : U →* P)
    (j : ℤ_[ℓ] →+* Y.forms.C) (a b : Labelling K ℓ n) (A : Values Y.forms (W.comap q)),
    ComparisonAt j →
    RealBase K → 2 < ℓ → IsLocallyConstant q → (∀ x, q (t x) = x) →
    (∀ v : PointAt K ℓ, decomp v.w ≤ q.ker) →
    (Nat.card P).Prime → d ≠ 1 → W = d.ker.map U.subtype →
    Y.tower.cusp j (W.comap q) a A →
    (∀ v g, Nat.card ↥(a v g) = Nat.card W) →
    (∀ v g, Nat.card ↥(b v g) = Nat.card U) →
    (∀ v g (x y : U), x.val⁻¹ * y.val ∉ W →
      Disjoint (a v (g * t x.val)) (a v (g * t y.val))) →
    (∀ v g j, j ∈ b v g → Nat.card {x : U // j ∈ a v (g * t x.val)} = Nat.card W) →
    (∀ v g j, j ∈ b v g ↔ ∃ x : U, j ∈ a v (g * t x.val)) →
    ∃ T : Values Y.forms (U.comap q), Y.tower.cusp j (U.comap q) b T ∧
      Y.WeakLift t d A T


theorem induction (h : Y.WeakInduction) : Y.tower.induction := by
  intro K X _ _ _ _ _ ℓ n _ q t U W P _ d j a b A hj hK hℓ hq hs hd hp hn hW hA ha hb
    hdis hm hu
  obtain ⟨T,hT,hh⟩ := h q t U W d j a b A hj hK hℓ hq hs hd hp hn hW hA ha hb hdis hm hu
  exact ⟨T,hT,Y.weak_transfer (Y.has_matrices hA) (Y.has_matrices hT) hW hh⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ArchimedeanDirectSum
section




/-! # Archimedean parameters of a sum of conjugates -/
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



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

variable {D F : Type u} [Field D] [NumberField D] [Algebra K D]
    [Field F] [NumberField F] [Algebra K F]
    {V₁ : FieldView K D} {V₂ : FieldView K F}
    {ι' : Type u} [Fintype ι'] [LinearOrder ι']
    {b : Labelling K ℓ n}
    {u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ} {u₂ : (F →ₐ[ℚ] Y.C) → ι' → ℤ}


/-- Restriction of the archimedean labels at every embedding. -/
def DirectSum (d : U →* P) (t : X → GK K)
    (V₁ : FieldView K D) (V₂ : FieldView K F)
    (u₁ : (D →ₐ[ℚ] Y.C) → ι → ℤ) (u₂ : (F →ₐ[ℚ] Y.C) → ι' → ℤ) :=
  ∃ s : d.range → U, Function.RightInverse s d.rangeRestrict ∧
    ∀ (f : AlgebraicClosure K →+* Y.C) (g : GK K), ∃ r : ι' ≃ d.range × ι, ∀ i,
      u₂ (Y.along V₂ f g) i = u₁ (Y.along V₁ f (g * t (s (r i).1).val)) (r i).2

omit [NumberField K] [Fintype X] [IsCyclic X] [Fact ℓ.Prime] [Fintype ι] [LinearOrder ι]
    [Fintype ι'] [LinearOrder ι'] in
theorem labelled_sum (h : Y.labelled V₁ a u₁) (hW : W = d.ker.map U.subtype)
    (ha : ∀ v g, Nat.card ↥(a v g) = Nat.card W)
    (hb : ∀ v g, Nat.card ↥(b v g) = Nat.card U)
    (hd : ∀ v g (x y : U), x.val⁻¹ * y.val ∉ W →
      Disjoint (a v (g * t x.val)) (a v (g * t y.val)))
    (hu : ∀ v g j, j ∈ b v g ↔ ∃ x : U, j ∈ a v (g * t x.val))
    (hp : Y.DirectSum d t V₁ V₂ u₁ u₂) :
    Y.labelled V₂ b u₂ := by
  obtain ⟨s,hs,hr⟩ := hp
  intro f
  obtain ⟨v,hv⟩ := h f
  refine ⟨v,fun g ↦ ?_⟩
  choose e he using fun x : U ↦ hv (g * t x.val)
  obtain ⟨l,hl⟩ := separate_blocks (a:=fun x : U ↦ a v (g * t x.val))
    hW s hs (fun x ↦ ha _ _) (hb v g) (hd v g) (hu v g) e
  obtain ⟨r,hm⟩ := hr f g
  refine ⟨r.trans l,fun i ↦ ?_⟩
  rw [hm,he,Equiv.trans_apply,hl]

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TheTameQuotientRepresentsFramedLifts
section


/-! # The matrix quotient represents the actual local lifting functor -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


variable [IsLocalRing A] [Fact p.Prime] {T : FullTame ℓ q I φ}

abbrev universal (q : ℕ) (g : Fˣ) (χ : ι → Fˣ →* Aˣ) (b : Bool) :=
  ev (proj q g χ) b

theorem represents_local (d : ResidueCoordinate T g) (χ : ι → Fˣ →* Aˣ)
    (hl : ℓ.Coprime p) (hq : q.Coprime p) :
    Prorepresents p d χ (coeff q g χ) (universal q g χ false) (universal q g χ true) := by
  constructor
  · intro R _ _ _ _ _ v
    have h : characterEquations q g χ ≤ RingHom.ker (v.comp (proj q g χ)) := by
      intro x hx
      rw [RingHom.mem_ker,RingHom.comp_apply,proj,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
    simp only [universal,ev,value_map]
    exact lift_from_map d hl hq rfl h
  · intro R _ _ _ _ _ l t ht
    obtain ⟨f,⟨he,hf,hφ,hτ⟩,hu⟩ := map_from_lift hl hq ht
    let v := Ideal.Quotient.lift (characterEquations q g χ) f hf
    have hv : v.comp (proj q g χ) = f := rfl
    simp only [universal,ev,value_map]
    refine ⟨v,⟨?_,?_,?_⟩,?_⟩
    · exact he
    · rw [hv];exact hφ
    · rw [hv];exact hτ
    rintro w ⟨hw,e₁,e₂⟩
    apply Ideal.Quotient.ringHom_ext
    rw [show Ideal.Quotient.mk _ = proj q g χ from rfl,hv]
    refine hu _ ⟨hw,?_,e₁,e₂⟩
    intro x hx
    rw [RingHom.mem_ker,RingHom.comp_apply,proj,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  · intro R S _ _ _ _ _ _ v w t ht h₁ h₂
    refine ⟨ht.change w,?_,?_⟩
    · exact congrArg w.mapMatrix h₁
    · exact congrArg w.mapMatrix h₂

end BUFM.TameGeometry.MatrixTheorem

end
end
