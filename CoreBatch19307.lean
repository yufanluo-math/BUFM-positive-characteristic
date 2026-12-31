import CoreBatch19303
import CoreBatch19304


-- PencilDRMark
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace DR
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] cpBase Ground.LogField.base
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 730000


variable {K V W E I : Type u} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [Fintype W] [DecidableEq W] [Fintype I]

def columns (b : Basis I K V) (e : W ≃ I) (L : V →ₗ[K] (W → E)) : Matrix W W E :=
  Matrix.of (fun i j ↦ L (b (e j)) i)

theorem fullRank (b : Basis I K V) (e : W ≃ I) (L : V →ₗ[K] (W → E))
    (h : ∀ S : Submodule E (W → E), (∀ v, L v ∈ S) → S = ⊤) : (columns b e L).det ≠ 0 := by
  let M := columns b e L
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  change Surjective M.mulVecLin
  rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]
  apply h
  intro v
  rw [← b.sum_repr v,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [L.map_smul]
  apply Submodule.smul_of_tower_mem
  apply Submodule.subset_span
  refine ⟨e.symm j,?_⟩
  change L (b (e (e.symm j))) = _
  rw [e.apply_symm_apply]

theorem columns_span (M : Matrix W W E) (h : M.det ≠ 0)
    (S : Submodule E (W → E)) (hS : ∀ j, M.col j ∈ S) : S = ⊤ := by
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))
  have ht : LinearMap.range M.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hs
  rw [Matrix.range_mulVecLin] at ht
  apply top_unique
  rw [← ht]
  exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hS j)

variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
    {t : B.Rˣ} (X : Ground.DeRham.{u} D t)

def inclusion (s : K →+* TateFixed.A p) : K →+* X.V.Y :=
  X.O.val.toRingHom.comp (X.canonical.toRingHom.comp s)

theorem proj_linear (s : K →+* TateFixed.A p) (n : ℤ) :
    letI := (inclusion X s).toAlgebra
    letI := ((emb (CpL.{u} p)).comp s).toAlgebra
    ∀ U : V →ₗ[K] (W → X.V.Y),
    (∀ v i, X.V.ι t.val ^ n * U v i ∈ X.O) →
    ∃ L : V →ₗ[K] (W → (CpL.{u} p).C), ∀ v, ∃ x : W → X.O,
      Subtype.val ∘ x = (X.V.ι t.val ^ n) • U v ∧ L v = proj X ∘ x := by
  letI := (inclusion X s).toAlgebra
  letI := ((emb (CpL.{u} p)).comp s).toAlgebra
  intro U h
  let y (v : V) (i : W) : X.O := ⟨_,h v i⟩
  refine ⟨⟨⟨fun v ↦ proj X ∘ y v,?_⟩,?_⟩,fun v ↦ ⟨y v,rfl,rfl⟩⟩
  · intro v w
    funext i
    change proj X (y (v+w) i) = proj X (y v i) + proj X (y w i)
    rw [← map_add]
    apply congrArg
    apply Subtype.ext
    change X.V.ι t.val ^ n * U (v+w) i = X.V.ι t.val ^ n * U v i + X.V.ι t.val ^ n * U w i
    rw [map_add,Pi.add_apply,mul_add]
  intro a v
  funext i
  change proj X (y (a • v) i) = ((emb (CpL.{u} p)).comp s) a * proj X (y v i)
  rw [RingHom.comp_apply,← proj_canonical X,← map_mul]
  apply congrArg
  apply Subtype.ext
  change X.V.ι t.val ^ n * U (a • v) i = (inclusion X s a) * (X.V.ι t.val ^ n * U v i)
  rw [map_smul,Pi.smul_apply,Algebra.smul_def,mul_left_comm]
  rfl

open BUFM.Reduction MvPolynomial Sand
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] [CharZero K]
    (x : K) (hc : Fintype.card J = m)

theorem project (s : K →+* TateFixed.A p) :
    letI := (inclusion X s).toAlgebra
    letI := ((emb (CpL.{u} p)).comp s).toAlgebra
    ∀ T : forms J m x →ₗ[K] (W → X.V.Y),
      (∀ q ≤ m-2, ∀ P i, X.V.ι t.val ^ (-((m:ℤ)-2-q)) * T (represent m q x P) i ∈ X.O) →
    ∃ U : ∀ q, homogeneousSubmodule J K (q*m) →ₗ[K] (W → (CpL.{u} p).C),
      ∀ q ≤ m-2, ∀ P, ∃ y : W → X.O,
        Subtype.val ∘ y = (X.V.ι t.val ^ (-((m:ℤ)-2-q))) • T (canonical x hc q P) ∧ 
        U q P = proj X ∘ y := by
  letI := (inclusion X s).toAlgebra
  letI := ((emb (CpL.{u} p)).comp s).toAlgebra
  intro T h
  have he (q : ℕ) (hq : q ≤ m-2) := proj_linear X s (-((m:ℤ)-2-q))
    (T.comp (canonical x hc q)) (fun P i ↦ h q hq (polynomial x hc _ P) i)
  refine ⟨fun q ↦ if hq : q ≤ m-2 then (he q hq).choose else 0,?_⟩
  intro q hq P
  simp only [dif_pos hq]
  exact (he q hq).choose_spec P

theorem rows (z : Characters J m) (h₂ : 2 ≤ m) (hx : x ^ m ≠ 1) :
    ∃ P, formsBasis x hc h₂ hx z = canonical x hc (poleDegree hc z) P := by
  rw [canonical_basis x hc h₂ hx]
  exact ⟨_,(LinearMap.map_smul (canonical x hc _) _ _).symm⟩

theorem spans (s : K →+* TateFixed.A p) (h₂ : 2 ≤ m) (hx : x^m ≠ 1)
    (e : W ≃ Characters J m) (hs : senRational) (hf : completedFixed p)
    (H : OpenSubgroup (G p)) (r : H → Matrix W W ℤ_[p])
    (hR : ∀ g : H, (r g).det ^ 2 = ((χ g.val)^((2:ℤ)-m)).val ^ Fintype.card W) :
    letI := (inclusion X s).toAlgebra
    letI := ((emb (CpL.{u} p)).comp s).toAlgebra
    ∀ T : forms J m x →ₗ[K] (W → X.V.Y),
    (∀ S : Submodule X.V.Y (W → X.V.Y), (∀ v, T v ∈ S) → S = ⊤) →
    (∀ g : H, ∀ v, (scalar X).mapMatrix (r g) *ᵥ (X.ρ g.val ∘ T v) = T v) →
    ∀ U : ∀ q, homogeneousSubmodule J K (q*m) →ₗ[K] (W → (CpL.{u} p).C),
    (∀ q ≤ m-2, ∀ P, ∃ y : W → X.O,
      Subtype.val ∘ y = (X.V.ι t.val ^ (-((m:ℤ)-2-q))) • T (canonical x hc q P) ∧ 
      U q P = proj X ∘ y) → Sand.Spans U := by
  letI := (inclusion X s).toAlgebra
  letI := ((emb (CpL.{u} p)).comp s).toAlgebra
  intro T hT hg U hU S hS
  let b := formsBasis x hc h₂ hx
  let M := columns b e T
  have hM : M.det ≠ 0 := fullRank b e T hT
  have hM' (g : H) : (scalar X).mapMatrix (r g) * M.map (X.ρ g.val) = M := by
    ext i j
    exact congrFun (hg g (b (e j))) i
  have h (j : W) : ∃ y : W → X.O,
      Subtype.val ∘ y = (X.V.ι t.val ^ (-Ground.index (e j))) • T (b (e j)) ∧
      proj X ∘ y ∈ S := by
    obtain ⟨P,hP⟩ := rows x hc (e j) h₂ hx
    have hq := poleDegree_spec hc (e j)
    obtain ⟨y,hy,hz⟩ := hU _ hq.1 P
    refine ⟨y,?_,hz ▸ hS _ hq.1 P⟩
    rw [hq.2.2]
    rw [← hP] at hy
    exact hy
  choose y hy hy' using h
  let A : Matrix W W X.O := Matrix.of (fun i j ↦ y j i)
  have hA : X.O.val.toRingHom.mapMatrix A = weighted (X.V.ι t.val) (Ground.index ∘ e) M := by
    ext i j
    rw [weighted_entry]
    exact congrFun (hy j) i
  exact columns_span _ (reduced_nonsingular X hs hf H r hc h₂ e M A hR hM hM' hA) S hy'



section Laws
variable [Algebra K X.V.Y] [Algebra K (CpL.{u} p).C]
variable (T : forms J m x →ₗ[K] (W → X.V.Y))
    (U : ∀ q, homogeneousSubmodule J K (q*m) →ₗ[K] (W → (CpL.{u} p).C))
    (hU : ∀ q ≤ m-2, ∀ P, ∃ y : W → X.O,
      Subtype.val ∘ y = (X.V.ι t.val ^ (-((m:ℤ)-2-q))) • T (canonical x hc q P) ∧ 
      U q P = proj X ∘ y)

include hU in
theorem descends (hx : x^m ≠ 1) : Sand.Descends x U := by
  intro q hq P hP
  obtain ⟨y,hy,he⟩ := hU q hq P
  rw [canonical_vanish x hc hx hP,map_zero,smul_zero] at hy
  have hz (i) : y i = 0 := Subtype.ext (congrFun hy i)
  rw [he]
  funext i
  rw [Function.comp_apply,hz,map_zero];rfl

include hU in
theorem natural {N : Type u} [Field N] (j : N →+* K)
    (a : J → rootsOfUnity m N) (ha : ∏ i, a i = 1)
    (M : Matrix W W ℤ)
    (h : ∀ q ≤ m-2, ∀ P Q : homogeneousSubmodule J K (q*m),
       Q.val = Residue.substitute (scaleAt j a) P.val →
       (Int.castRingHom X.V.Y).mapMatrix M *ᵥ T (represent m q x P) = T (represent m q x Q))
    (q : ℕ) (hq : q ≤ m-2) (P Q : homogeneousSubmodule J K (q*m))
    (he : Q.val = Residue.substitute (scaleAt j a) P.val) :
    (Int.castRingHom (CpL.{u} p).C).mapMatrix M *ᵥ U q P = U q Q := by
  obtain ⟨y,hy,hy'⟩ := hU q hq P
  obtain ⟨z,hz,hz'⟩ := hU q hq Q
  rw [hy',hz']
  apply integer_action
  rw [hy,hz,mulVec_smul]
  apply congrArg
  apply h q hq (polynomial x hc _ P) (polynomial x hc _ Q)
  change normal m x Q.val = Residue.substitute _ (normal m x P.val)
  have ha' (i) : (scaleAt j a i)^m = 1 := by
    rw [scaleAt,← map_pow,show (a i).val.val ^ m = 1 from
      congrArg Units.val ((a i).prop : (a i).val ^ m = 1),map_one]
  rw [scale_normal _ _ ha' (scale_product j a ha),he]

include hU in
theorem galois (g : G p) (R : Matrix W W ℤ_[p])
    (h : ∀ v, (scalar X).mapMatrix R *ᵥ (X.ρ g ∘ T v) = T v)
    (q : ℕ) (hq : q ≤ m-2) (P : homogeneousSubmodule J K (q*m)) :
    ((emb (CpL.{u} p)).comp (TateFixed.base p)).mapMatrix R *ᵥ
      (TateFixed.operation (CpL.{u} p) g ∘ U q P) =
        Inertial.factor (CpL.{u} p) g (-((m:ℤ)-2-q)) • U q P := by
  obtain ⟨y,hy,hy'⟩ := hU q hq P
  rw [hy']
  exact normalized_action X R g _ y _ (h _) hy
end Laws

end DR
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000
def deRham (x : K) : Prop :=
  letI := (DR.inclusion X (s.comp (algebraMap K _))).toAlgebra
  ∃ T : Sand.forms (Slots (labels D e)) D.m x →ₗ[K] (O.W → X.V.Y),
    (∀ S : Submodule X.V.Y (O.W → X.V.Y), (∀ v, T v ∈ S) → S = ⊤) ∧
    (∀ g : stabilizer s, ∀ v, (DR.scalar X).mapMatrix (ρ (atEmbedding s g)) *ᵥ
      (X.ρ g.val ∘ T v) = T v) ∧
    (∀ (z : symmetry (labels D e) N) q, q ≤ D.m-2 →
      ∀ P Q : MvPolynomial.homogeneousSubmodule (Slots (labels D e)) K (q*D.m),
        Q.val = Residue.substitute (Sand.scaleAt (algebraMap N K) z.val) P.val →
        (Int.castRingHom X.V.Y).mapMatrix (O.a z.val) *ᵥ T (Sand.represent D.m q x P) =
          T (Sand.represent D.m q x Q)) ∧
    ∀ q ≤ D.m-2, ∀ P i, X.V.ι t.val ^ (-((D.m:ℤ)-2-q)) * T (Sand.represent D.m q x P) i ∈ X.O

include hx in
theorem deRham.residues (hs : senRational) (hf : completedFixed p)
    (hr : ∀ g : GK K, (ρ g).det ^ 2 = ((epsilon K p g)^((2:ℤ)-D.m)).val ^ Fintype.card O.W)
    (h : deRham O ρ s X x) :
    residues O ρ (CpL.{u} p) s x := by
  let f := s.comp (algebraMap K _)
  letI := (DR.inclusion X f).toAlgebra
  letI := ((emb (CpL.{u} p)).comp f).toAlgebra
  have hc := slot_count (admissible D e).injective
  obtain ⟨T,hT,hg,ha,hL⟩ := h
  obtain ⟨U,hU⟩ := DR.project X x hc f T hL
  refine ⟨U, DR.descends X x hc T U hU hx, ?_, ?_, ?_⟩
  · let b := Fintype.equivOfCardEq (count O).symm
    refine DR.spans X x hc f (oddDegree D).le hx b hs hf (stabilizer s)
      (fun g ↦ ρ (atEmbedding s g)) ?_ T hT hg U hU
    intro g
    rw [hr,character_embedding s g]
  · intro z
    exact DR.natural X x hc T U hU (algebraMap N K) z.val z.prop _ (ha z)
  intro a
  exact DR.galois X x hc T U hU a.val (ρ (atEmbedding s a)) (hg a)


end HodgeColumn
end BUFM.PoleProof
end


end


-- PencilDeRhamOdd
section

set_option autoImplicit false
set_option Elab.async false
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
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

open BUFM.PoleProof.HodgeColumn BUFM.PoleProof.Ordinary

def oddDRStalk (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (hs : D.m ∣ p-1) (c : T.Tower) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      let ρ := (c.stalk η).comp Q'.emb
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        BUFM.PoleProof.HodgeColumn.deRham O ρ s (Ω.atPrime p) (algebraMap H K t)) ∧
      (∀ (v : atPrime K p) (a : PlaceRing.O v.val), atField v.val (algebraMap H K t) = into (PlaceRing.O v.val) a →
        a ∉ maximalIdeal (PlaceRing.O v.val) → IsUnit (a^D.m-1) →
        ∃ (w : RootIdeal K) (hw : Above w v.val),
          let d := Rational.Completion.point v w hw
          ∃ z : Rational.Position d, crystalFrame (R₀.cris p) z.lift (localMatrix ρ d)) ∧
        IntegralStalk.pointForms O ρ R₀ H₀ h₀ P₀ (algebraMap H K t) hs

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}


open LocalModel.ScalarPeriods.FieldData
theorem oddDRStalk.matrix (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hs : D.m ∣ p-1) (c : T.Tower) (hSen : senRational) (hf : completedFixed p)
    (hd : stalkDet (O:=O) T) (h : oddDRStalk Ω O Q T R₀ H₀ h₀ P₀ hs c) :
    oddMatrixStalk O Q T R₀ H₀ h₀ P₀ hs c := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hr z hx
  obtain ⟨hh,hsm,hp⟩ := h w Q' hH hK hr z hx
  have hz' : (algebraMap H K z) ^ D.m ≠ 1 := by
    rw [← map_pow]
    exact fun h ↦ hx ((algebraMap H K).injective (h.trans (map_one _).symm))
  exact ⟨fun s ↦ BUFM.PoleProof.HodgeColumn.deRham.residues O _ hz' s (Ω.atPrime p) hSen hf
      (fun g ↦ hd w Q' c (Between.chosenPath w z hx) g) (hh s),
    hsm,IntegralStalk.pointForms.matrix O _ hs h₂ hc hz' hp⟩


end CharacterPair
end BUFM.PositiveBG
end


set_option Elab.async false
set_option autoImplicit false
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
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

inductive DeRhamOddData (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves

    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit :
      ∃ b : ℕ,
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → ∀ hsplit : D.m ∣ ℓ-1,
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddDRStalk Ω ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ hsplit c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def DeRhamOdd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      DeRhamOddData T hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e



set_option maxRecDepth 7200
set_option maxHeartbeats 27000000
set_option synthInstance.maxHeartbeats 920000

theorem DeRhamOdd.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (hU : ∀ (p : ℕ) [Fact p.Prime], BUFM.PoleProof.Ordinary.eigenUnits T p)
    (X : DeRhamOdd hF hD T H) :
    PencilCheckOddReduced hF hD T H := by
  apply MatrixOdd.restore hU
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  refine .sheaves t ?_
  obtain ⟨b,hb⟩ := w
  refine ⟨b,?_⟩
  intro ℓ hℓ hb' h₁ h₂ h
  obtain ⟨Y₀,he,hu⟩ := hb ℓ hb' h₁ h₂ h
  refine ⟨Y₀,he,fun c' ↦ ⟨(hu c').1,?_⟩⟩
  let Y := oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)
  let o := BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd
  have hc : Chebotarev L := (BUFM.Theorem13.chebotarev L).quotients
  have hv := markedRotations e hz Y.projective (oddIndex e) Y.U
    (oddMark_normalization hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) Y.agrees
  have hp : ¬ ℓ ∣ D.m := by
    intro hd
    have hf := hℓ.out.one_lt
    have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) (hd.trans h₂)
    omega
  let C₀ := Y₀.cover.betti (oddOrigin hD D e) o
  obtain ⟨hs',_⟩ := BUFM.PoleProof.Fermat.odd_assemble Q hz (oddOrigin hD D e) Y C₀ o
    hc hr hn d hp hv he
  have h₁ := BUFM.PoleProof.Fermat.odd_geometric Q hz (oddOrigin hD D e) Y C₀ o
    hr d hp he c' (hu c').1
  have hn' := BUFM.PoleProof.Fermat.odd_compatible Q hz (oddOrigin hD D e) Y C₀ o
    hc hr hn d hp rfl rfl h₁ hs'
  have hd : stalkDet (O:=((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)) (BettiCovers.levels C₀ o) := by
    intro H' K' _ _ _ _ _ _ w' Q' t' ht' ca η g
    exact stalkDet_odd hF hD Q hr hn d hz e hc hp C₀
      (PencilCheck.compatible.natural _ C₀ (Equiv.refl _) _ (oddDegree D) hn') h₁.charts.lift.trace w' Q' ca η g
  intro E F _ _ _ _ _ _ _ _ _ _ _ w₂ Q₂ hE hF' hc' z₂ hx₂
  exact oddDRStalk.matrix (Ω:=T) (oddDegree D).le (slot_count (admissible D e).injective)
    h₂ c' hs (m.ax ℓ) hd (hu c').2 w₂ Q₂ hE hF' hc' z₂ hx₂

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Crystalline.Rational.Logarithm.Change.Ground.Radicals
theorem DeRhamOdd.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    {H : SemistableComparisons (Tilt.full C hs hf h)}
    (X : DeRhamOdd hF hD (Tilt.full C hs hf h) H) :
    PencilCheckOddReduced hF hD (Tilt.full C hs hf h) H :=
  DeRhamOdd.restore (T:=Tilt.full C hs hf h)
    (fun p _ ↦ BUFM.PoleProof.Ordinary.tilt_eigen (p:=p) C hs hf h) X


end CharacterPair
end BUFM.PositiveBG
end


end


-- PencilTaylorColumns
section




set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open AtCoefficient.PrimitiveDescent Fermat Jacobi
variable {p m : ℕ} [Fact p.Prime] [NeZero m]
    {J K L : Type u} [Fintype J] [Field K] [Field L]
    (b : PrimeField.{u} p →+* L) (j : K →+* L) (hs : m ∣ p-1)
    {ζ : K} (hz : IsPrimitiveRoot ζ m)
    (ρ : rootsOfUnity m K ≃* rootsOfUnity m (residue.{u} p))

/-- Explicit Jacobi diagonal in the prime field, by finite Fourier inversion. -/
def splitScalar (s : Characters J m) : PrimeField.{u} p :=
  (∑ g, (Fermat.middle p (Fermat.change J ρ g):PrimeField.{u} p) *
      (Section.character b j hs s g⁻¹).val) / Fintype.card (J → rootsOfUnity m K)

theorem scalar_map {F : Type u} [Field F] (β : L →+* F) (s : Characters J m) :
    (β.comp b) (splitScalar b j hs ρ s) = Jacobi.scalar (β.comp j) ρ p s := by
  rw [← Jacobi.scalar_extend, RingHom.comp_apply, splitScalar, Jacobi.scalar, Fourier.coeff]
  simp only [map_div₀, _root_.map_natCast, _root_.map_sum,_root_.map_mul,map_intCast,character_eq]

include hz in
theorem split_traces (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (g : J → rootsOfUnity m K) :
    (diagonal (splitScalar b j hs ρ) * rep (Section.character b j hs) g).trace =
      (Fermat.middle p (Fermat.change J ρ g):PrimeField.{u} p) := by
  haveI : CharZero L := charZero_of_injective_ringHom (b.comp (AtCoefficient.PrimitiveDescent.down.{u} p).symm.toRingHom).injective
  let F := AlgebraicClosure L
  let β := algebraMap L F
  let a := β.comp j
  let c := fun t : J → ZMod m ↦ Diamond.value (label a t)
  have hc : Injective c := fun _ _ h ↦ label_injective a (anchor_primitive hz)
    (MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun h g))
  have hd : Fintype.card (J → ZMod m) = Fintype.card (J → rootsOfUnity m K) := by
    rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,(anchor_primitive hz).card_rootsOfUnity']
  let t := fun g ↦ (Fermat.middle p (Fermat.change J ρ g):F)
  have hh : ∀ i ∉ Set.range (Characters.val (α:=J) (m:=m)), Fourier.coeff t (c i) = 0 := by
    intro i hi
    let f := algebraMap (ULift.{u} (ZMod p)) (residue.{u} p)
    have hq : Fintype.card (ULift.{u} (ZMod p)) = p := by rw [Fintype.card_ulift,ZMod.card]
    have d : m ∣ Fintype.card (ULift.{u} (ZMod p)) - 1 := by rw [hq]; exact hs
    have h := off_label f d a ρ hm hj (mt (all_survivors i).mp hi)
    rw [hq] at h
    exact h
  have hχ (s : Characters J m) : (β.comp b) (Section.character b j hs s g).val = c s.val g := by
    rw [RingHom.comp_apply,character_eq]
    rfl
  apply (β.comp b).injective
  simp only [Matrix.trace,Matrix.diag_apply,rep,MonoidHom.coe_mk,OneHom.coe_mk,
    Matrix.diagonal_mul, Matrix.diagonal_apply_eq, _root_.map_sum, _root_.map_mul,
    map_intCast,scalar_map,hχ]
  change (∑ s : Characters J m, Fourier.coeff t (c s.val) /
    (Fintype.card (J → rootsOfUnity m K):F) * c s.val g) = t g
  simp_rw [div_mul_eq_mul_div]
  rw [←Finset.sum_div]
  have hn : (Fintype.card (J → rootsOfUnity m K):F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [div_eq_iff hn,mul_comm,←Fourier.inversion hc hd]
  exact Fintype.sum_of_injective Characters.val (fun _ _ h ↦ Characters.ext h) _ _
    (fun i hi ↦ by rw [hh i hi,zero_mul]) (fun _ ↦ rfl)

def canonicalDiagonal (J : Type u) [Fintype J] : Matrix (Characters J m) (Characters J m) (PrimeField.{u} p) :=
  diagonal (splitScalar b j hs (splitData_exists b j hs hz).choose)

theorem canonical_frobenius (hm : 2 ≤ m) (hj : Fintype.card J = m) :
    frobeniusAt b j hs (canonicalDiagonal b j hs hz J) := by
  refine ⟨fun g ↦ ?_,_,(splitData_exists b j hs hz).choose_spec,split_traces b j hs hz _ hm hj⟩
  change diagonal _ * diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ ↦ mul_comm _ _)



end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround


open MvPolynomial
namespace Taylor
open Sand
variable {I W : Type u} [Fintype I] {F D : Type u} [Field F] [Field D]
    (i : F →+* D) (B : Matrix W I D) (Λ : ℤ → Set D)
    {O : Subring D} {t : D} (ht : t ≠ 0) (ho : t ∈ O)
    (hΛ : ∀ a, Λ a = {x | t^(-a) * x ∈ O}) (hi : ∀ z, i z ∈ O)

def depth (d : ℤ) (hΛ : ∀ a, Λ a = {x | t^(-a) * x ∈ O}) (hi : ∀ z, i z ∈ O) :
    Submodule F (I → F) where
  carrier := {v | ∀ l, (B *ᵥ (i ∘ v)) l ∈ Λ d}
  zero_mem' := by
    change ∀ l, (B *ᵥ (i ∘ (0:I → F))) l ∈ Λ d
    simp only [show i ∘ (0:I → F) = (0:I → D) by ext; simp, mulVec_zero,Pi.zero_apply,
      hΛ,Set.mem_setOf_eq,mul_zero,O.zero_mem,implies_true]
  add_mem' := by
    intro v w hv hw l
    have e : i ∘ (v+w) = i ∘ v + i ∘ w := by ext; simp
    rw [hΛ,e,mulVec_add,Pi.add_apply,Set.mem_setOf_eq,mul_add]
    exact O.add_mem (by simpa only [hΛ,Set.mem_setOf_eq] using hv l)
      (by simpa only [hΛ,Set.mem_setOf_eq] using hw l)
  smul_mem' := by
    intro c v hv l
    have e : i ∘ (c • v) = i c • (i ∘ v) := by ext; simp
    rw [hΛ,e,mulVec_smul,Pi.smul_apply,smul_eq_mul,Set.mem_setOf_eq,mul_left_comm]
    exact O.mul_mem (hi c) (by simpa only [hΛ,Set.mem_setOf_eq] using hv l)

include ht ho in
theorem depth_mono {c d : ℤ} (hle : c ≤ d) :
    depth i B Λ d hΛ hi ≤ depth i B Λ c hΛ hi := by
  intro v hv l
  rw [hΛ,Set.mem_setOf_eq,show -c = ((d-c).toNat:ℤ)+(-d) by omega,zpow_add₀ ht,
    zpow_natCast,mul_assoc]
  exact O.mul_mem (O.pow_mem ho _) (by simpa only [hΛ,Set.mem_setOf_eq] using hv l)

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {J : Type u} [Fintype J]
    {E : Type u} [NontriviallyNormedField E] [CharZero E] [CompleteSpace E]
    [NormedAlgebra ℚ_[p] E] {x : E} (hx : ‖x‖ < 1) (hp : ¬p ∣ m)
    (hc : Fintype.card J = m) (h₂ : 2 ≤ m)

def column (hc : Fintype.card J = m) (h₂ : 2 ≤ m)
    (hp : ¬p ∣ m) (hx : ‖x‖ < 1) (z : Characters J m) : Characters J m → E :=
  transfer hp hx hc h₂ (purePower E (numerator z))

include ht ho hΛ in
theorem depths (j : E →+* D) (B : Matrix W (Characters J m) D) (hj : ∀ y, j y ∈ O)
    (hz : ∀ z l, (B *ᵥ (j ∘ column hc h₂ hp hx z)) l ∈ Λ (Ground.index z)) :
    ∀ q, ∀ P : homogeneousSubmodule J E (q*m), ∀ l,
      (B *ᵥ (j ∘ isom hp hx hc h₂ (represent m q x P))) l ∈ Λ ((m:ℤ)-2-q) := by
  intro q P
  let S := depth j B Λ ((m:ℤ)-2-q) hΛ hj
  change isom hp hx hc h₂ (represent m q x P) ∈ S
  rw [isom_apply]
  refine S.smul_mem _ ?_
  change toTwist m x P.val ∈ S.comap (transport hp hx hc h₂)
  refine filtered_span x hc h₂ (smooth hx) _ ?_ le_rfl _ ((mem_homogeneousSubmodule _ _).mp P.prop)
  intro z hz'
  have hle : (m:ℤ)-2-q ≤ Ground.index z := by rw [(poleDegree_spec hc z).2.2];omega
  exact depth_mono j B Λ ht ho hΛ hj hle (hz z)

end Taylor

end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
open BUFM.Reduction Specialization NormExtension
open SinglePlace.Hodge IsDiscreteValuationRing IsLocalRing
namespace Taylor

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F]

def absolute (p : ℕ) [Fact p.Prime] := Classical.choice
    (Compatible.exists_ring (F:=ℚ_[p]) (C:=TateFixed.A p))
def embedAt (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] : F →ₐ[ℚ_[p]] TateFixed.A p := IsAlgClosed.lift

abbrev normed (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] : NormedField F :=
  letI := (absolute p).absolute.toNormedField
  NormedField.induced F (TateFixed.A p) (embedAt F p) (embedAt F p).injective

theorem embeds (a : ℚ_[p]) : letI := normed F p
    ‖algebraMap ℚ_[p] F a‖ = ‖a‖ := by
  change (absolute p).absolute (embedAt F p (algebraMap ℚ_[p] F a)) = _
  rw [AlgHom.commutes,(absolute p).isometry]

abbrev nfield (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] : NontriviallyNormedField F where
  toNormedField := normed F p
  non_trivial := by
    letI := normed F p
    obtain ⟨a,ha⟩ := NontriviallyNormedField.non_trivial (α:=ℚ_[p])
    exact ⟨algebraMap ℚ_[p] F a,by rw [embeds];exact ha⟩

def nalgebra (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] :
    letI := nfield F p
    NormedAlgebra ℚ_[p] F :=
  letI := nfield F p
  ⟨fun a y ↦ by rw [Algebra.smul_def,norm_mul,embeds]⟩

variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D)
    {E : Type v} [NormedField E] (j : V.D →+* E) (hj : ∀ a, ‖j (κ a)‖ = ‖a‖)
include hj in
theorem bounded : ∃ c : ℝ, ∀ a : V.D, ‖j a‖ ≤ c := by
  letI := κ.toAlgebra
  haveI : Module.Finite ℤ_[p] V.D := Coefficient.finite_scalar_map κ
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ_[p] V.D
  let b := Pi.basisFun ℤ_[p] (Fin n)
  refine ⟨∑ i, ‖j (f (b i))‖,fun a ↦ ?_⟩
  obtain ⟨v,rfl⟩ := hf a
  rw [← b.sum_repr v, map_sum,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul,Algebra.smul_def]
  change ‖j (κ _ * _)‖ ≤ _
  rw [map_mul,norm_mul,hj]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

include hj in
theorem powerBound (a : V.D) : ‖j a‖ ≤ 1 := by
  obtain ⟨c,hc⟩ := bounded κ j hj
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c h
  have e := hc (a^n)
  rw [map_pow,norm_pow] at e
  exact (not_lt_of_ge e) hn

include hj in
theorem maximal {a : V.D} (ha : a ∈ maximalIdeal V.D) : ‖j a‖ < 1 := by
  have h : ‖j (p:V.D)‖ < 1 := by
    rw [←map_natCast κ,hj,PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨ζ,hζ⟩ := exists_irreducible V.D
  obtain ⟨n,hn⟩ := ideal_eq_span_pow_irreducible
    (show Ideal.span {(p : V.D)} ≠ ⊥ by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr (NeZero.ne p)) hζ
  rw [(irreducible_iff_uniformizer _).mp hζ,Ideal.mem_span_singleton] at ha
  have he : a^n ∈ Ideal.span {(p:V.D)} := by
    rw [hn,Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd ha n
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp he
  have h' : ‖j a‖ ^ n < 1 := by
    rw [← norm_pow,← map_pow,hb,map_mul,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (powerBound κ j hj b)) h
  exact lt_of_not_ge fun he ↦ not_le_of_gt h' (one_le_pow₀ he)

noncomputable abbrev fractionMap (κ : ℤ_[p] →+* V.D) : Algebra ℚ_[p] (FractionRing V.D) :=
  (Crystalline.rationalScalar κ).toAlgebra

theorem small {a : V.D} (ha : a ∈ maximalIdeal V.D) :
    letI := fractionMap κ
    letI := Crystalline.finite_extension κ
    letI := nfield (FractionRing V.D) p
    ‖algebraMap V.D (FractionRing V.D) a‖ < 1 := by
  letI := fractionMap κ
  letI := Crystalline.finite_extension κ
  letI := nfield (FractionRing V.D) p
  letI := nalgebra (FractionRing V.D) p
  refine maximal κ _ ?_ ha
  intro c
  have e : algebraMap V.D (FractionRing V.D) (κ c) =
      algebraMap ℚ_[p] (FractionRing V.D) (algebraMap ℤ_[p] ℚ_[p] c) :=
    (IsFractionRing.lift_algebraMap (g:=(algebraMap V.D (FractionRing V.D)).comp κ)
      ((IsFractionRing.injective _ _).comp (Coefficient.injective κ)) c).symm
  rw [e,norm_algebraMap']
  exact PadicInt.norm_def.symm

open SinglePlace.Induction SinglePlace.OrdinaryGrading PlaceRing
theorem small_section {L : Type u} [Field L] [NumberField L] (v : PointAt L p)
    (x : L) (a : O v.v) (h : atField v.v x = into (O v.v) a)
    (ha : a ∈ maximalIdeal (O v.v)) :
    letI := structureMap v
    letI := OrdinaryGrading.finite v
    letI := nfield (localField v) p
    ‖atField v.v x‖ < 1 := by
  letI := structureMap v
  letI := OrdinaryGrading.finite v
  letI := nfield (localField v) p
  rw [h]
  exact small (SinglePlace.OrdinaryGrading.scalar v) ha



end Taylor
end BUFM.PoleProof
end


end


-- PencilTaylorEven
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround


open AtCoefficient.PrimitiveDescent
open BUFM.Singular.Central.Fourier.Residue
namespace Taylor
open Sand
variable {p m : ℕ} [Fact p.Prime] [NeZero m] {J : Type u} [Fintype J]
    {F : Type u} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    [NormedAlgebra ℚ_[p] F] {x : F} (hx : ‖x‖ < 1) (hp : ¬p ∣ m)
    (hc : Fintype.card J = m) (h₂ : 2 ≤ m)
    {E K : Type u} [Field E] [Field K] (b : F →+* E) (κ : K →+* E)

theorem basis_column (z : Characters J m) :
    isom hp hx hc h₂ (formsBasis x hc h₂ (smooth hx) z) = column hc h₂ hp hx z := by
  rw [represent_basis,map_smul,isom_apply,smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rfl

theorem column_independent : LinearIndependent E (fun z ↦ b ∘ column hc h₂ hp hx z) := by
  let A : Matrix (Characters J m) (Characters J m) F := Matrix.of (column hc h₂ hp hx)
  have hi : LinearIndependent F A.row := by
    have hi := ((formsBasis x hc h₂ (smooth hx)).map (isom hp hx hc h₂)).linearIndependent
    have he : (⇑((formsBasis x hc h₂ (smooth hx)).map (isom hp hx hc h₂))) = A.row := by
      funext z
      rw [Basis.map_apply,basis_column]
      rfl
    rwa [he] at hi
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr
    ((Matrix.linearIndependent_rows_iff_isUnit.mp hi).map b.mapMatrix)

include b in
theorem column_character (hs : m ∣ p-1) (g : J → rootsOfUnity m K)
    (hg : ∏ i, g i = 1) (z y : Characters J m) (hn : column hc h₂ hp hx z y ≠ 0) :
    Diamond.value (label κ y.val) g = Diamond.value (label κ z.val) g := by
  let a : PrimeField.{u} p →+* F := (algebraMap ℚ_[p] F).comp (AtCoefficient.PrimitiveDescent.down p).toRingHom
  choose u hu using fun i ↦ Section.scalar_of_finite (b.comp a) hs
    (Units.map κ.toMonoidHom (g i).val)
    (by rw [← _root_.map_pow,(g i).prop,_root_.map_one])
  let w := fun i ↦ a (u i).val
  have hw (i) : b (w i) = scaleAt κ g i := hu i
  have hm (i) : w i ^ m = 1 := by
    apply b.injective
    rw [_root_.map_pow,hw,scaleAt,← _root_.map_pow,show (g i).val.val ^ m = 1 from
      congrArg Units.val ((g i).prop : (g i).val^m = 1),_root_.map_one,_root_.map_one]
  have hq : ∏ i, w i = 1 := b.injective (by
    rw [_root_.map_prod,_root_.map_one]
    simp only [hw,scale_product κ g hg])
  have h := transfer_scale hc h₂ hx hp w hm hq (purePower F (numerator z)) y
  rw [scale_pure,map_smul,Pi.smul_apply,smul_eq_mul] at h
  have he := congrArg b ((mul_right_cancel₀ hn h).symm)
  simpa only [_root_.map_prod,_root_.map_pow,hw,scale_character κ g hg] using he



end Taylor

open Function
open Matrix Finset Module BUFM.PositiveBG BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Descent.ProjectiveBetti
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace MirrorArithmetic
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000
variable {K E L : Type u} [Field K] [CharZero K] [Field E] [Field L] [CharZero L]
    {m n : ℕ} [NeZero m] (Y : IntegralPencil.Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) (he : Even n) (hd : n+2 < m)

open Ordinary RealCohomology.Untwisted
open Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed
attribute [local instance] Ground.LogField.base
variable {p : ℕ} [Fact p.Prime]

    {F : Type u} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    [NormedAlgebra ℚ_[p] F] {x : F} (hx : ‖x‖ < 1) (hp : ¬p ∣ m)
    (h₂ : 2 ≤ m) (b : F →+* E) [CharZero E] 
    {D : Type v} [Field D]
    (κ : AlgebraicClosure K →+* E) (j : E →+* D)
    {O : Subring D} {t : D} {M : Matrix Y.L.W Y.L.W D}

theorem count_slots (m : ℕ) : Fintype.card (ULift.{u} (Fin m)) = m := by
  rw [Fintype.card_ulift,Fintype.card_fin]

abbrev liftColumn (z : Characters (ULift.{u} (Fin m)) m) :=
  b ∘ Taylor.column (count_slots m) h₂ hp hx z

/-- Full Fermat marking followed by the explicit Taylor columns. -/
def taylorColumns (M : Matrix Y.L.W Y.L.W D) (O : Subring D) (t : D) : Prop :=
  ∃ B : (Characters (ULift.{u} (Fin m)) m → E) ≃ₗ[E] (Y.L.W → E),
    (∀ g : diagonals m (AlgebraicClosure K), ∀ v,
      (Y.betti.stalk E).ρ g *ᵥ B v =
        B (fun z ↦ Diamond.value (Descent.label κ z.val) (liftedAction g) * v z)) ∧
    ∀ z l, (M *ᵥ (j ∘ B (liftColumn hx hp h₂ b z))) l ∈ depth O t (Ground.index z).toNat

include ho he hd in
theorem taylorOnCut {a : Eˣ} (ha : IsPrimitiveRoot a m)
    (hs : m ∣ p-1) (hj : ∀ z, j z ∈ O) (ht : t ∈ O) (ht₀ : t ≠ 0)
    {A : Matrix Y.L.W Y.L.W E}
    (hm : Commute (A.map j) M)
    (hA : A = (Y.betti.stalk E).projector hω a n)
    (h : taylorColumns Y hx hp h₂ b κ j M O t) :
    onSummand j (fun l ↦ depth O t (Mirror.width m n+l)) n A M := by
  obtain ⟨u,hu⟩ := unit_change hω κ ha
  obtain ⟨e,he'⟩ := twisted_order ho he hd Equiv.ulift.{u} u
  obtain ⟨B,hB,hl⟩ := h
  let z := twistedTerms ho he hd Equiv.ulift.{u} u ∘ e
  let v := fun i ↦ B (liftColumn hx hp h₂ b (z i))
  let P := Y.betti.flipData hω ha hd
  have hp' : A = P.idempotent := hA.trans (P.real_sum (Mirror.evaluation hω ha))
  refine onSummand_of_vectors hj ht ht₀ hm (by rw [hp',P.idem]) v ?_ ?_
  · rw [hp']
    have hi : LinearIndependent E v :=
      ((Taylor.column_independent hx hp (count_slots m) h₂ b).comp z
        ((twisted_injective ho he hd Equiv.ulift.{u} u).comp e.injective)).map' B.toLinearMap
        (LinearMap.ker_eq_bot.mpr B.injective)
    apply projected_independent P hi
    intro i g
    change (Y.betti.stalk E).ρ g *ᵥ B _ = (Mirror.character n hω ha g).val • B _
    rw [hB,←_root_.map_smul]
    apply congrArg B
    ext y
    rw [Pi.smul_apply,smul_eq_mul,←twisted_character hω ho he hd Equiv.ulift u κ ha hu (e i) g]
    change _ * b (Taylor.column _ _ _ _ (z i) y) =
      Diamond.value (Descent.label κ (z i).val) (liftedAction g) * b _
    by_cases h : Taylor.column (count_slots m) h₂ hp hx (z i) y = 0
    · rw [h,_root_.map_zero,mul_zero,mul_zero]
    rw [Taylor.column_character hx hp (count_slots m) h₂ b κ hs _ (lifted_product g) _ _ h]
  intro i l
  have he₁ : Ground.index (z i) = _ := he' i
  have hn : (Ground.index (z i)).toNat = Mirror.width m n+i.val := by omega
  rw [←hn]
  exact hl (z i) l



end MirrorArithmetic

open Function
open Matrix Finset Module BUFM.PositiveBG BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Descent.ProjectiveBetti
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace MirrorArithmetic
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000
variable {K E L : Type u} [Field K] [CharZero K] [Field E] [Field L] [CharZero L]
    {m n : ℕ} [NeZero m] (Y : IntegralPencil.Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) (he : Even n) (hd : n+2 < m)

open Ordinary RealCohomology.Untwisted
open Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed
attribute [local instance] Ground.LogField.base
variable {p : ℕ} [Fact p.Prime]

    {Γ : Type u} [Group Γ] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
    (X : Ground.DeRham.{u} D t) (μ : Γ →* G p)
    (A : Matrix Y.L.W Y.L.W ℚ_[p]) (R : Γ →* Matrix Y.L.W Y.L.W ℚ_[p])
    {F : Type u} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    [NormedAlgebra ℚ_[p] F] {x : F} (hx : ‖x‖ < 1)
    (hs : m ∣ p-1) (h₂ : 2 ≤ m)
    (b : F →+* E) (κ : AlgebraicClosure K →+* E) (δ : E ≃+* Hodge.TateFixed.A p)
    
def cs (δ : E ≃+* Hodge.TateFixed.A p) : ℚ_[p] →+* E :=
  δ.symm.toRingHom.comp (algebraMap ℚ_[p] (Hodge.TateFixed.A p))

def csDR (δ : E ≃+* Hodge.TateFixed.A p) : E →+* X.V.Y :=
  X.O.val.toRingHom.comp (X.canonical.toRingHom.comp δ.toRingHom)

theorem cs_compat (y : ℚ_[p]) :
    csDR X δ (cs δ y) = X.V.ι (algebraMap ℚ_[p] _ y) := by
  change (X.canonical (δ (δ.symm _))).val = _
  rw [δ.apply_symm_apply]
  exact (congrArg Subtype.val (X.canonical.commutes y)).trans (X.V.constant_copy (algebraMap ℚ_[p] B.R y))

def reductionTag (hs : m ∣ p-1) (hω : IsPrimitiveRoot ω m)
    (κ : AlgebraicClosure K →+* E) (δ : E ≃+* Hodge.TateFixed.A p) :=
  (Section.splitData_exists ((cs δ).comp (AtCoefficient.PrimitiveDescent.down p).toRingHom) κ hs hω).choose

theorem split_tame {m p : ℕ} [Fact p.Prime] (hs : m ∣ p-1) : ¬p ∣ m := by
  intro h
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hl := Nat.le_of_dvd (show 0 < p-1 by omega) (h.trans hs)
  omega

def taylorCrystal : Prop :=
  ∃ M : GL Y.L.W B.R,
    M.val.map D.φ.toRingHom =
      M.val * (actionAt Y (reductionTag hs hω κ δ) p).map (algebraMap ℚ_[p] B.R) ∧
    (∀ g, (R g).map (algebraMap ℚ_[p] B.R) *
      M.val.map (B.σ (μ g)).toRingEquiv.toRingHom = M.val) ∧
    Commute (A.map (algebraMap ℚ_[p] B.R)) M.val ∧
    taylorColumns Y hx (split_tame hs) h₂ b κ (csDR X δ) (M.val.map X.V.ι) X.O.toSubring (X.V.ι t.val)

include ho he hd in
theorem taylor_ambient (f : ℚ_[p] →+* L) {a : Lˣ} (ha : IsPrimitiveRoot a m)
    (hA : A.map f = (Y.betti.stalk L).projector hω a n)
    (h : taylorCrystal Y hω X μ A R hx hs h₂ b κ δ) :
    fermatCrystal Y X μ A R n := by
  let ρ := reductionTag hs hω κ δ
  haveI : CharZero E := charZero_of_injective_ringHom (cs δ).injective
  obtain ⟨M,hφ,hg,hc,hr⟩ := h
  obtain ⟨a',ha',he'⟩ := move_cut hω f (cs δ) Y.betti ha hs hA
  have hv : (A.map (cs δ)).map (csDR X δ) =
      (A.map (algebraMap ℚ_[p] B.R)).map X.V.ι :=
    Matrix.ext fun _ _ ↦ cs_compat X δ _
  have hm : Commute ((A.map (cs δ)).map (csDR X δ)) (M.val.map X.V.ι) := by
    rw [hv]
    exact hc.map X.V.ι.mapMatrix
  refine ⟨actionAt Y ρ p,⟨M,hφ,hg,hc,E,_,cs δ,csDR X δ,cs_compat X δ,
    fun y ↦ (X.canonical (δ y)).prop,?_⟩,
    Fermat.fermatEnd_commutes Y.L _ ρ p,ρ,?_⟩
  · have hw : Untwisted.degree m n = Mirror.width m n := by unfold Untwisted.degree Mirror.width; omega
    rw [hw]
    exact taylorOnCut Y hω ho he hd hx (split_tame hs) h₂ b κ (csDR X δ) ha' hs
      (fun y ↦ (X.canonical (δ y)).prop) X.positive (t.isUnit.map X.V.ι).ne_zero hm he' hr
  intro g
  have hq : Fintype.card (ULift.{u} (ZMod p)) = p := by rw [Fintype.card_ulift,ZMod.card]
  have ht := Fermat.fermatEnd_trace Y.L hω (cardinal_unit ℚ_[p] _ _ _) ρ h₂ (count_slots m)
    (algebraMap (ULift.{u} (ZMod p)) (Residue.{u} p)) (by rw [hq];exact hs) g
  rw [hq] at ht
  exact ht



section finite
variable {S : Type u} [Field S] [Algebra ℚ_[p] S] [FiniteDimensional ℚ_[p] S] 
    {u : S} (hu : letI := Taylor.nfield S p; ‖u‖ < 1)
    (c : S →+* E)
def finiteCrystal : Prop :=
  letI := Taylor.nfield S p
  letI := Taylor.nalgebra S p
  letI : CharZero S := charZero_of_injective_ringHom (algebraMap ℚ_[p] S).injective
  letI : CompleteSpace S := FiniteDimensional.complete ℚ_[p] S
  taylorCrystal Y hω X μ A R hu hs h₂ c κ δ

include ho he hd in
theorem finite_ambient (f : ℚ_[p] →+* L) {a : Lˣ} (ha : IsPrimitiveRoot a m)
    (hA : A.map f = (Y.betti.stalk L).projector hω a n)
    (h : finiteCrystal Y hω X μ A R hs h₂ κ δ hu c) :
    fermatCrystal Y X μ A R n := by
  letI := Taylor.nfield S p
  letI := Taylor.nalgebra S p
  letI : CharZero S := charZero_of_injective_ringHom (algebraMap ℚ_[p] S).injective
  letI : CompleteSpace S := FiniteDimensional.complete ℚ_[p] S
  exact taylor_ambient Y hω ho he hd X μ A R hu hs h₂ c κ δ f ha hA h

end finite

end MirrorArithmetic
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure K →+* ℂ} {s₁ : Compass.AnalyticAt β m}
    {X : Compass.Integral m C.W} {ht : 2 < m} {b₀ : ZMod m → GL C.W ℤ}

open Levels.Transport


open SinglePlace.BaseChange.Satake.Cuspidal
open Descent.ProjectiveBetti Meridians Dwork.Fermat
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 740000
open BUFM.PoleProof.Ordinary
open Rational.Logarithm.Change

open BUFM.PoleProof.MirrorArithmetic

def taylorPeriods (B₁ : Reversal m K) {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m B₁.betti.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Ground.Rings.{u})
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (h₂ : 2 ≤ m) (c : T.Tower) :
    Prop :=
  ∀ hd : m ∣ p-1,
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A₀ := rational_cut B₁.betti (closureScalar (V:=V) κ.toRingHom) hd hω (Betti.primitiveAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    let η := Between.chosenPath Y x hx
    let ρ := c.stalk η
    ∀ (z : Place L) (hz : Primes.below z = p), (atField z x)^m ≠ 1 →
      ∀ (a : O z) (ha : atField z x = into (O z) a), IsUnit (a^m-1) →
      ∃ (w : RootIdeal L) (hw : Above w z),
        let v : PointAt L p := ⟨z,w,hz,hw⟩
        ∃ y : Rational.Position v,
          if h' : a ∈ IsLocalRing.maximalIdeal (O z) then
            letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
            letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
            letI := structureMap v
            letI := SinglePlace.OrdinaryGrading.finite v
            finiteCrystal B₁ hω (M.atPrime p) y.lift A₀ (localMatrix ρ v)
              hd h₂ (y.C.i.comp Y.e.toAlgHom.toRingHom) y.i.e
              (BUFM.PoleProof.Taylor.small_section v x a ha h')
              (algebraMap (localField v) (DirectArtin.AlgebraicUnits.Ω v.v))
          else crystalFrame (M.base.rings.cris p) y.lift (localMatrix ρ v)


theorem taylor_restore (Y : Reversal m K) {M : Ground.Rings.{u}}
    {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m Y.betti.W} {T : Levels β X p}
    (hω : IsPrimitiveRoot ω m) {n : ℕ} (ho : Odd m) (he : Even n) (hd : n+2 < m)
    (c : T.Tower) (h : taylorPeriods Y T M hω n ((Nat.le_add_left 2 n).trans hd.le) c) :
    ambientPeriods Y T M hω n c := by
  intro hp
  dsimp only
  intro L _ _ _ w hr x hx z hz h₀ a ha hu
  let V := (fixedLattice.{u} p).valn
  haveI := (fixedLattice.{u} p).char
  let κ := (fixedLattice.{u} p).identify
  let j := fieldChoice p K
  let e := closureScalar κ.toRingHom
  have hA := rational_cut_map Y.betti e hp hω (Betti.primitiveAt j hω) n
  obtain ⟨w',hw',y,hy⟩ := h hp w hr x hx z hz h₀ a ha hu
  refine ⟨w',hw',y,?_⟩
  split
  · rename_i h'
    rw [dif_pos h'] at hy
    let v : PointAt L p := ⟨z,w',hz,hw'⟩
    letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
    letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
    letI := structureMap v
    letI := SinglePlace.OrdinaryGrading.finite v
    exact finite_ambient Y hω ho he hd (M.atPrime p) y.lift _ _ hp
      ((Nat.le_add_left 2 n).trans hd.le) (y.C.i.comp w.e.toAlgHom.toRingHom) y.i.e
      (BUFM.PoleProof.Taylor.small_section v x a ha h')
      (algebraMap (localField v) (DirectArtin.AlgebraicUnits.Ω v.v))
      e (Betti.primitiveAt j hω) hA hy
  · rename_i h'
    rw [dif_neg h'] at hy
    exact hy



end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

open Rational.Logarithm.Change
open BUFM.PoleProof.Ordinary
inductive TaylorEvenData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u})
    (m : ℕ) [Fact m.Prime] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : PencilCheck.Levels (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        BUFM.PoleProof.Fermat.evenExplicit (evenOrigin hD m hm ho)
          (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree hm ho) ht ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        ∀ c : T.Tower, evenMapsTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        taylorPeriods (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal T M ht.choose_spec.1 (Fintype.card ι) hm.le c)

def TaylorEven (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u}) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      TaylorEvenData hF hD M m K ι ht dim ho he hm


set_option synthInstance.maxHeartbeats 920000

theorem TaylorEven.ambient {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}} {M : Ground.Rings.{u}}
    (X : TaylorEven hF hD M) : AmbientEven hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨t⟩ := X (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves ?_
  intro p hpr h₂ hpm h
  obtain ⟨Y₀,hx,hu⟩ := t p h₂ hpm h
  let Y := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  refine ⟨Y₀,hx,fun c ↦ ⟨(hu c).1,?_⟩⟩
  exact taylor_restore Y.reversal ht.choose_spec.1 ho he dim c (hu c).2

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Ground.Radicals
theorem TaylorEven.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    (hM : (Tilt.full C hs hf h).base.rings.BaseLaws)
    (X : TaylorEven hF hD (Tilt.full C hs hf h)) :
    PencilCheckEvenReduced hF hD (Tilt.full C hs hf h).base.rings.cris :=
  AmbientEven.tilt (hF:=hF) (hD:=hD) hM X.ambient


end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end


end
