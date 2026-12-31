import LnCEverywhere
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
  RelativeFrobenius Coefficient
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {T : Lattice δ pr D ι k 2} {R : Lattice δ pr D ι k₁ ℓ} {ζ : K} {e : ι ≃ Index D.r}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}
    {J : Path δ pr Q'} {Δ : Type u} [Group Δ] {i₁ i₂ : Δ}
    {G : GeometricFibre D ι k₁ i₁ i₂} {t : K}

def FlagPoint (Λ : CoefficientTheory.{u})
    (T : Lattice δ pr D ι k 2) (R : Lattice δ pr D ι k₁ ℓ)
    (u : (Closure T.V.D)ˣ) (v : (Closure R.V.D)ˣ)
    (J : Path δ pr Q') (e : ι ≃ Index D.r) (ζ : K) (G : GeometricFibre D ι k₁ i₁ i₂)
    (t : K) : Prop :=
  letI := matrixOrder ι
  KatzGrading R.iota (R.extended J) e ζ v.val ∧
    FixedSingle D.m u v (base T.V) (base R.V) (T.fibre J) (R.fibre J) ∧
    Crystalline.Rational.Completion.hasLines (base R.V) (R.fibre J) ∧ Λ.regularCrystal R.κ (base R.V) (R.fibre J) ∧
    Boundary G ℓ t (R.extended J)

omit [NumberField H] [NumberField L] [Algebra L H] in
theorem FlagPoint.atPoint {u : (Closure T.V.D)ˣ} {v : (Closure R.V.D)ˣ}
    (h : FlagPoint Λ T R u v J e ζ G t)
    (hu : IsPrimitiveRoot u D.m) (hv : IsPrimitiveRoot v D.m)
    (C : Coefficient.Comparison T.V.D) (j : Closure T.V.D ≃+* Closure R.V.D)
    (hj : j u.val = v.val) (hd : D.m ∣ ℓ-1) (B : Parameters.{u}) :
    AtPoint Λ (Hodge.parameters (adicParameters B)) T R J e ζ G t := by
  letI := matrixOrder ι
  obtain ⟨hw,hc,hf,hg⟩ := h
  exact ⟨⟨C,j,v.val,IsPrimitiveRoot.coe_units_iff.mpr hv,.localField T.V T.κ C j,hw.converted,
    (hc.compare hu hv (j:=j.toRingHom) (i:=RingHom.id _) hj).counts⟩,(FlagCriterion.crystals_iff R.κ (R.fibre J) e hd).mpr hf,hg⟩

end CharacterPair
end BUFM.PositiveBG

