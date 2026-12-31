import CoreBatch19217
import CoreBatch19239
import CoreBatch19241
import CoreBatch19178


-- SCCorrespondence
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter


def localSpectra (X : IntegralSpace K n) (s : Emb K) : ArchCharacter.Spectra :=
  pairedSpectrum (atReal s) (germs X s)

def recover (X : IntegralSpace K n) (s : Emb K) : ArchCharacter.Row n :=
  decode n (localSpectra X s) (CentralColumn.entry X s)

def recovered : HigherCharacters.{u} where
  component _ X _ v := recover X (base v)

theorem at_real (X : IntegralSpace K n) {v : InfinitePlace K} (h : v.IsReal)
    (w : ℂˣ) : ArchCharacter.total (recover X (base v)) (LocalType.Logarithm.bar w) =
      ArchCharacter.total (recover X (base v)) w := by
  have hs : Infinity.mate (base v) = base v := by
    apply AlgHom.ext
    intro z
    exact DFunLike.congr_fun (InfinitePlace.conjugate_embedding_eq_of_isReal h) z
  have hc : reflect (CentralColumn.entry X (base v)) = CentralColumn.entry X (base v) := by
    apply ArchCharacter.character_eq
    intro z
    rw [reflect_eval, CentralColumn.real X h]
  have he : (localSpectra X (base v)).flip = localSpectra X (base v) := by
    rw [localSpectra,← pairedSpectrum_flip, flip_real X hs]
  have ht := total_reflect n (localSpectra X (base v)) (CentralColumn.entry X (base v)) w
  rw [hc,he] at ht
  exact ht.symm

theorem class_unit {χ : ClassChar K} (h : IsUnitary χ) (s : Emb K) (w : ℂˣ) :
    ‖twistAt χ s w‖ = 1 := by
  have he := h (1,infiniteFactor s w)
  change ‖(χ.fin 1 * χ.inf (infiniteFactor s w)).val‖ = 1 at he
  rw [map_one,one_mul] at he
  exact he

theorem at_twist (X Y : IntegralSpace K n) (χ : ClassChar K) (h : IsUnitary χ)
    (he : X.read.twist χ = Y.read) (s : Emb K) (w : ℂˣ) :
    twistAt χ s w * ArchCharacter.total (recover X s) w =
      ArchCharacter.total (recover Y s) w := by
  let t : LocalType.Logarithm.Character := ⟨twistAt χ s,continuous_twistAt χ s⟩
  have hu : Twisted n (CentralColumn.entry X s) (CentralColumn.entry Y s) t := by
    intro z
    rw [← CentralColumn.twist X Y χ he, mul_comm]
  have hg : localSpectra Y s = localSpectra X s := by
    have hxy : twistSpace X χ = Y := congrArg ClassicalSpace.ordinary he
    rw [← hxy,localSpectra,special_tensor,localSpectra]
  rw [recover,recover,hg]
  exact total_twist _ hu (class_unit h s) w

theorem transport_spectra [Algebra K L] (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) (he : X.read.transport f hf = Y.read)
    (s : Emb L) :
    let t := s.comp f.toAlgHom
    localSpectra Y s = if reversed t then (localSpectra X (base (site t))).flip
      else localSpectra X (base (site t)) := by
  have hxy : along f hf X = Y := congrArg ClassicalSpace.ordinary he
  have hr := real_flag (along_pull f hf X s).1
  dsimp only
  simp only [localSpectra,← hxy,transport_sections,hr]
  split
  · exact pairedSpectrum_flip _ _
  rfl

theorem trans_entry [Algebra K L] (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) (he : X.read.transport f hf = Y.read)
    (s : Emb L) :
    let t := s.comp f.toAlgHom
    CentralColumn.entry Y s = if reversed t then reflect (CentralColumn.entry X (base (site t)))
      else CentralColumn.entry X (base (site t)) := by
  dsimp only
  apply ArchCharacter.character_eq
  intro w
  rw [← CentralColumn.transport X Y f hf he, ← reverse_orient]
  split
  · rw [reflect_eval]
  rfl

theorem at_transport [Algebra K L] (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) (he : X.read.transport f hf = Y.read)
    (s : Emb L) (w : ℂˣ) :
    let t := s.comp f.toAlgHom
    ArchCharacter.total (recover X (base (site t))) (orient t w) =
      ArchCharacter.total (recover Y s) w := by
  dsimp only
  rw [recover,recover, transport_spectra X Y f hf he,trans_entry X Y f hf he,← reverse_orient]
  split_ifs
  · exact (total_reflect _ _ _ _).symm
  rfl

theorem compatibility : recovered.{u}.Compatibilities where
  real _ X _ _ h w := at_real X h w
  determinant _ X ω h _ v w := by
    rw [← CentralColumn.evaluate X h]
    exact decode_det X.positive _ _ w
  tensor _ X Y _ _ χ hu he v w := at_twist X Y χ hu he (base v) w
  places _ X Y _ _ f hf he v w := at_transport X Y f hf he (base v) w

/-- If the two Capelli operators have the expected spectra, the
construction has to return that parameter, up to permutation.
There is no multiplicity-free hypothesis. -/
theorem calibration (X : IntegralSpace K n) (s : Emb K) (x : ArchCharacter.Row n)
    (h : ArchCharacter.regular x)
    (hd : ArchCharacter.determinant (CentralColumn.entry X s) x)
    (hl : ScalarOn (atReal s) (germs X s)
      (spectralPolynomial (centered (CentralColumn.entry X s).first (fun i ↦ (x i).first))))
    (hr : ScalarOn (atReal s) (swap (germs X s))
      (spectralPolynomial (centered (CentralColumn.entry X s).second (fun i ↦ (x i).second)))) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, recover X s (e i) = x i := by
  have hn : ∃ f ∈ swap (germs X s), f 1 ≠ 0 := by
    obtain ⟨f,hf,he⟩ := nonzero_germ X s
    refine ⟨_,⟨f,hf,rfl⟩,?_⟩
    have h1 : barPoint (1 : special.{u} n) = 1 := Subtype.ext (HC.pull_one .fixed true)
    change f (barPoint 1) ≠ 0
    rw [h1]
    exact he
  exact ArchCharacter.Realizes.recovery
    (p:=localSpectra X s) (c:=CentralColumn.entry X s)
    ⟨h,hd,(read_eq (nonzero_germ X s) hl).symm,(read_eq hn hr).symm⟩





end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SCComplexified
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter
set_option linter.unusedSectionVars false
open Spectrum BUFM.Capelli
namespace SplitLie


abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev Cloud (F : Type u) [Field F] [NumberField F] (m : ℕ) := Emb F → Square m

def evalMatrix (s : Emb K) : Mat K n →+* Square n :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.ulift.{u} : Ix.{u} n ≃ Fin n)).toRingEquiv.toRingHom.comp
    (evalAt s).mapMatrix

def inc : Mat K n →+* Cloud K n := Pi.ringHom (fun s ↦ evalMatrix s)

theorem at_inc (A : Mat K n) (s : Emb K) (i j : Fin n) :
    inc A s i j = (A (ULift.up i) (ULift.up j)).val s := rfl

theorem inc_injective : Function.Injective (inc (K:=K) (n:=n)) := by
  intro A B h
  ext i j s : 4
  exact congrArg (fun T : Cloud K n ↦ T s i.down j.down) h

theorem inc_mate (A : Mat K n) (s : Emb K) (i j : Fin n) :
    inc A (Infinity.mate s) i j = conj (inc A s i j) :=
  (A (ULift.up i) (ULift.up j)).prop s

theorem inc_smul (r : ℝ) (A : Mat K n) :
    inc (r • A) = (r : ℂ) • inc A := by
  funext s
  ext i j
  exact Complex.real_smul

def realPart (M : Cloud K n) : Mat K n := Matrix.of fun i j ↦
  ⟨fun s ↦ (M s i.down j.down + conj (M (Infinity.mate s) i.down j.down))/2,
    by
      intro s
      simp only [Infinity.twice,map_div₀,map_add,starRingEnd_self_apply,map_ofNat,add_comm]⟩

theorem real_at (M : Cloud K n) (s : Emb K) (i j : Fin n) :
    inc (realPart M) s i j = (M s i j + conj (M (Infinity.mate s) i j))/2 := rfl

def imagPart (M : Cloud K n) : Mat K n := realPart ((-Complex.I) • M)

def pair (A B : Mat K n) : Cloud K n := inc A + Complex.I • inc B

theorem pair_at (A B : Mat K n) (s : Emb K) (i j : Fin n) :
    pair A B s i j = inc A s i j + Complex.I * inc B s i j := rfl

theorem imag_at (M : Cloud K n) (s : Emb K) (i j : Fin n) :
    inc (imagPart M) s i j =
      (-Complex.I * M s i j + Complex.I * conj (M (Infinity.mate s) i j))/2 := by
  rw [imagPart,real_at]
  simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_neg,Complex.conj_I,neg_neg]

theorem pair_real (A B : Mat K n) : realPart (pair A B) = A := by
  apply inc_injective
  funext s
  ext i j : 1
  simp only [real_at,pair_at,inc_mate,map_add,map_mul,starRingEnd_self_apply,Complex.conj_I]
  ring

theorem pair_imag (A B : Mat K n) : imagPart (pair A B) = B := by
  apply inc_injective
  funext s
  ext i j : 1
  simp only [imag_at,pair_at,inc_mate,map_add,map_mul,starRingEnd_self_apply,Complex.conj_I]
  linear_combination -inc B s i j * Complex.I_sq

theorem parts (M : Cloud K n) : pair (realPart M) (imagPart M) = M := by
  funext s
  ext i j : 1
  rw [pair_at,real_at,imag_at]
  linear_combination ((conj (M (Infinity.mate s) i j)-M s i j)/2) * Complex.I_sq

theorem pair_surj (M : Cloud K n) : ∃ A B, M = pair A B :=
  ⟨_,_,(parts M).symm⟩

theorem pair_smul (z : ℂ) (A B : Mat K n) :
    z • pair A B = pair (z.re • A-z.im • B) (z.im • A+z.re • B) := by
  rw [pair,pair,map_add,map_sub,inc_smul,inc_smul,inc_smul,inc_smul]
  conv_lhs => lhs; rw [← Complex.re_add_im z]
  simp only [add_mul,add_smul,smul_add,smul_sub,smul_smul, mul_assoc,Complex.I_mul_I,mul_neg,
    mul_one,neg_smul,mul_comm Complex.I]
  abel

def extReal (X : ClassicalSpace K n) (M : Cloud K n) : Ops X :=
  diffOp X (realPart M) + Complex.I • diffOp X (imagPart M)

theorem ext_pair (X : ClassicalSpace K n) (A B : Mat K n) :
    extReal X (pair A B) = diffOp X A + Complex.I • diffOp X B := by
  rw [extReal,pair_real,pair_imag]

theorem ext_add (X : ClassicalSpace K n) (M N : Cloud K n) :
    extReal X (M+N) = extReal X M + extReal X N := by
  obtain ⟨A,B,rfl⟩ := pair_surj M
  obtain ⟨C,D,rfl⟩ := pair_surj N
  have he : pair A B + pair C D = pair (A+C) (B+D) := by
    simp only [pair,map_add,smul_add];abel
  rw [he,ext_pair,ext_pair,ext_pair,map_add,map_add,smul_add]
  abel

theorem scalar_pair {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] (c : ℂ) (a b : V) :
    c.re • a - c.im • b + Complex.I • (c.im • a+c.re • b) = c • (a+Complex.I • b) := by
  have h (r : ℝ) (v : V) : r • v = (r : ℂ) • v := (IsScalarTower.algebraMap_smul ℂ r v).symm
  conv_rhs => lhs; rw [← Complex.re_add_im c]
  simp only [h,add_mul,add_smul,smul_add,smul_sub,smul_smul,
    mul_assoc,Complex.I_mul_I,mul_neg,mul_one,neg_smul,mul_comm Complex.I]
  abel

theorem ext_smul (X : ClassicalSpace K n) (c : ℂ) (M : Cloud K n) :
    extReal X (c • M) = c • extReal X M := by
  obtain ⟨A,B,rfl⟩ := pair_surj M
  rw [pair_smul,ext_pair,ext_pair,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
  exact scalar_pair (V:=Ops X) c (diffOp X A) (diffOp X B)

def complexDiff (X : ClassicalSpace K n) : Cloud K n →ₗ[ℂ] Ops X where
  toFun := extReal X
  map_add' := ext_add X
  map_smul' c M := ext_smul X c M

theorem complex_eval (X : ClassicalSpace K n) (A : Mat K n) :
    complexDiff X (inc A) = diffOp X A := by
  have he : inc A = pair A 0 := by simp [pair]
  rw [he]
  change extReal X (pair A 0) = _
  rw [ext_pair,map_zero,smul_zero,add_zero]

theorem generated {P : Cloud K n → Prop} (M : Cloud K n)
    (add : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ (c : ℂ) x, P x → P (c • x))
    (real : ∀ A, P (inc A)) : P M := by
  obtain ⟨A,B,rfl⟩ := pair_surj M
  exact add _ _ (real A) (scale _ _ (real B))

theorem extended_lie (X : ClassicalSpace K n) (M N : Cloud K n) :
    complexDiff X (M*N-N*M) =
      complexDiff X M * complexDiff X N - complexDiff X N * complexDiff X M := by
  have hl (M : Cloud K n) (B : Mat K n) :
      complexDiff X (M*inc B-inc B*M) =
      complexDiff X M * complexDiff X (inc B) - complexDiff X (inc B) * complexDiff X M := by
    induction M using generated with
    | real A =>
      rw [← map_mul,←map_mul,←map_sub,complex_eval,complex_eval,complex_eval,lie_action]
    | add M N hm hn =>
      rw [add_mul,mul_add,show M*inc B + N*inc B - (inc B*M+inc B*N) =
        (M*inc B-inc B*M)+(N*inc B-inc B*N) by abel,map_add,hm,hn,map_add,add_mul,mul_add]
      abel
    | scale c M hm =>
      rw [smul_mul_assoc,mul_smul_comm,← smul_sub,map_smul,hm,map_smul,smul_mul_assoc,
        mul_smul_comm]
      exact smul_sub c (complexDiff X M * complexDiff X (inc B))
        (complexDiff X (inc B) * complexDiff X M)
  induction N using generated with
  | real B => exact hl M B
  | add N P hn hp =>
    rw [mul_add,add_mul,show M*N + M*P - (N*M+P*M) = (M*N-N*M)+(M*P-P*M) by abel,
      map_add, hn,hp,map_add,mul_add,add_mul]
    abel
  | scale c N hn =>
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub,map_smul,hn,map_smul,mul_smul_comm,
      smul_mul_assoc]
    exact smul_sub c (complexDiff X M * complexDiff X N)
      (complexDiff X N * complexDiff X M)


end SplitLie
end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SCMovements
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter
set_option linter.unusedSectionVars false
open Spectrum BUFM.Capelli
namespace SplitLie


theorem arc_at_zero (i j : Fin n) : arc.{u} i j 0 = 1 := by
  rw [arc]
  split
  · ext a b
    simp [torusArc,Matrix.diagonal_apply,Matrix.one_apply]
  · simp [Matrix.transvection]

theorem flow_zero (i j : Fin n) : flow.{u} i j 0 = 1 :=
  Subtype.ext (Prod.ext (Units.ext (arc_at_zero i j)) rfl)

theorem bar_flow (i j : Fin n) (z : ℂ) :
    Duality.conjugation (flow.{u} i j z).val = (flow i j (conj z)).val := by
  apply Prod.ext
  · apply Units.ext
    ext a b
    change conj (arc i j z a b) = arc i j (conj z) a b
    simp only [arc]
    split
    · simp only [torusArc,Matrix.diagonal_apply]; split_ifs <;> simp [← Complex.exp_conj]
    · simp only [Matrix.transvection,Matrix.stdBasisMatrix,Matrix.add_apply,Matrix.one_apply,Matrix.of_apply]
      split_ifs <;> simp
  exact map_one (Units.map _)

abbrev Allowed (s : Emb K) (z : ℂ) : Prop := Infinity.mate s = s → conj z = z

theorem allow_real (s : Emb K) : Allowed s 1 := fun _ ↦ map_one _

theorem allow_imag {s : Emb K} (h : Infinity.mate s ≠ s) : Allowed s Complex.I :=
  fun e ↦ (h e).elim

theorem allow_flow {s : Emb K} {z : ℂ} (h : Allowed s z) (i j : Fin n) (t : ℝ) :
    definedOver s (flow i j (z*t)).val := by
  intro he
  rw [bar_flow,map_mul,h he,Complex.conj_ofReal]

def gen (i j : Fin n) : Square n :=
  RankOne.traceless (BUFM.Capelli.standard ℂ n i) (BUFM.Capelli.standard ℂ n j)

theorem gen_entry (i j a b : Fin n) :
    gen i j a b = (if a=i ∧ b=j then 1 else 0) -
      (if i=j ∧ a=b then 1/(n:ℂ) else 0) := by
  simp only [gen, RankOne.traceless, RankOne.outer, BUFM.Capelli.standard,
    Pi.basisFun_apply, dotProduct_single_one, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Pi.single_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
  rw [show (if j = i then (1:ℂ) else 0) = if i = j then 1 else 0 by simp only [eq_comm]]
  simp only [ite_and,ite_mul,mul_ite,ite_div,zero_div,one_mul,mul_one,mul_zero,zero_mul,
    ite_self]
  split_ifs <;> rfl

theorem scalar_derivative (c : ℂ) :
    HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x:=0))
  simpa only [mul_one] using h.const_mul c

theorem torus_derivative (i a b : Fin n) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ torusArc.{u} i (z*t) (ULift.up a) (ULift.up b))
      (z * gen i i a b) 0 := by
  have hd := scalar_derivative z
  simp only [torusArc, Matrix.diagonal_apply, ULift.up.injEq,gen_entry, and_self, true_and]
  by_cases h : a = b
  · subst b
    simp only [and_self]
    by_cases e : a = i
    · simpa only [if_pos e, if_true, Complex.ofReal_zero,mul_zero,zero_div,sub_zero,
        Complex.exp_zero,one_mul,mul_sub,mul_one, ← mul_div_assoc] using
        (hd.sub (hd.div_const n)).cexp
    · simp only [if_neg e,if_true,mul_sub,mul_zero,←mul_div_assoc,mul_one]
      simpa using ((hasDerivAt_const (0:ℝ) (0:ℂ)).sub (hd.div_const n)).cexp
  simp only [if_neg h,mul_zero]
  have ha : ¬ (a=i ∧ b=i) := by rintro ⟨rfl,rfl⟩; exact h rfl
  simpa [ha] using hasDerivAt_const (0:ℝ) (0:ℂ)

theorem flow_derivative (i j a b : Fin n) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (flow.{u} i j (z*t)).val.1.val (ULift.up a) (ULift.up b))
      (z * gen i j a b) 0 := by
  change HasDerivAt (fun t : ℝ ↦ arc.{u} i j (z*t) (ULift.up a) (ULift.up b)) _ _
  by_cases h : i = j
  · subst j
    simpa only [arc,if_true] using torus_derivative.{u} i a b z
  have he : ¬ (i=j ∧ a=b) := fun e ↦ h e.1
  simp only [arc,if_neg h,Matrix.transvection,Matrix.add_apply,Matrix.stdBasisMatrix,of_apply,
    ULift.up.injEq,gen_entry,if_neg he,sub_zero,eq_comm (a:=i) (b:=a),eq_comm (a:=j) (b:=b)]
  by_cases hp : a=i ∧ b=j
  · simp only [if_pos hp,mul_one]
    exact (scalar_derivative z).const_add _
  simp only [if_neg hp,mul_zero,add_zero]
  exact hasDerivAt_const _ _

theorem bar_flow_derivative (i j a b : Fin n) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦
      (Duality.conjugation (flow.{u} i j (z*t)).val).1.val (ULift.up a) (ULift.up b))
      (conj z * gen i j a b) 0 := by
  simp only [bar_flow,map_mul,Complex.conj_ofReal]
  exact flow_derivative i j a b (conj z)

open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {s : Emb K} {z : ℂ}
def move (h : Allowed s z) (i j : Fin n) (t : ℝ) : Factor K n :=
  (insertAt s (flow i j (z*t)).val (allow_flow h i j t)).1

theorem move_zero (h : Allowed s z) (i j : Fin n) : move h i j 0 = 1 := by
  have he : flow.{u} i j (z * ((0:ℝ):ℂ)) = 1 := by rw [Complex.ofReal_zero,mul_zero,flow_zero]
  unfold move
  simp only [he]
  exact congrArg Prod.fst (HC.translate_identity (one_real (n:=n) s))

def offset (s t : Emb K) (z : ℂ) : ℂ :=
  if t=s then z else if t=Infinity.mate s then conj z else 0

theorem slot (h : Allowed s z) (i j a b : Fin n) (t : Emb K) :
    HasDerivAt (fun r : ℝ ↦ inc (move h i j r).val t a b) (offset s t z * gen i j a b) 0 := by
  have he (r : ℝ) : inc (move h i j r).val t a b =
      (Duality.extend s (flow.{u} i j (z*r)).val t).1.val (ULift.up a) (ULift.up b) :=
    congrArg (fun p : ComplexPair.{u} n ↦ p.1.val (ULift.up a) (ULift.up b))
      (insert_at s _ (allow_flow h i j r) t)
  simp only [he,Duality.extend,offset]
  split
  · exact flow_derivative i j a b z
  split
  · exact bar_flow_derivative i j a b z
  rw [zero_mul]
  exact hasDerivAt_const _ _

open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {s : Emb K} {z : ℂ}

theorem smooth_move (h : Allowed s z) (i j : Fin n) :
    DifferentiableAt ℝ (fun r : ℝ ↦ (move h i j r).val) 0 := by
  let f : Mat K n →ₗ[ℝ] Fin n → Fin n → Emb K → ℂ :=
    LinearMap.pi fun a ↦ LinearMap.pi fun b ↦ LinearMap.pi fun t ↦
      (coord K (ULift.up a) (ULift.up b) t).toLinearMap
  have hf : Function.Injective f := by
    intro A B e
    exact inc_injective (funext fun t ↦ Matrix.ext fun a b ↦
      congrFun (congrFun (congrFun e a) b) t)
  apply diff_from_inj (E:=Mat K n) f hf
  exact differentiableAt_pi.mpr fun a ↦ differentiableAt_pi.mpr fun b ↦
    differentiableAt_pi.mpr fun t ↦ (slot h i j a b t).differentiableAt

def velocity (h : Allowed s z) (i j : Fin n) : Mat K n :=
  deriv (fun r : ℝ ↦ (move h i j r).val) 0

theorem eval_velocity (h : Allowed s z) (i j a b : Fin n) (t : Emb K) :
    inc (velocity h i j) t a b = offset s t z * gen i j a b := by
  have hd : HasDerivAt (fun t : ℝ ↦ (move h i j t).val) (velocity h i j) 0 :=
    DifferentiableAt.hasDerivAt (𝕜:=ℝ) (F:=Mat K n) (f:=fun t : ℝ ↦ (move h i j t).val) (x:=0) (smooth_move h i j)
  let c := coord K (ULift.up a) (ULift.up b) t
  have he := HasFDerivAt.comp_hasDerivAt (𝕜:=ℝ) (F:=Mat K n) (E:=ℂ)
    (f:=fun t : ℝ ↦ (move h i j t).val) (f':=velocity h i j) (l:=c) (l':=c)
    (0:ℝ) (ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=Mat K n) (F:=ℂ) c (x:=(move h i j 0).val)) hd
  exact he.unique (slot h i j a b t)

theorem velocity_real (hs : Infinity.mate s = s) (i j : Fin n) :
    inc (velocity (allow_real s) i j) = Pi.single s (gen i j) := by
  funext t
  ext a b : 1
  rw [eval_velocity,offset,hs,Pi.single_apply]
  split_ifs <;> simp

theorem velocity_complex (hs : Infinity.mate s ≠ s) (i j : Fin n) :
    (1/2:ℂ) • (inc (velocity (allow_real s) i j) - Complex.I •
      inc (velocity (allow_imag hs) i j)) = Pi.single s (gen i j) := by
  funext t
  ext a b : 1
  simp only [Pi.smul_apply,Pi.sub_apply, Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    eval_velocity,offset,Pi.single_apply]
  split_ifs <;> simp [← mul_assoc,Complex.I_mul_I]
  all_goals ring


end SplitLie
end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SCEvaluationLaw
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter
set_option linter.unusedSectionVars false
open Spectrum BUFM.Capelli
namespace SplitLie


open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n} {s : Emb K} {z : ℂ}

theorem evaluate_move (x : X.V) (g : Point K n) (h : Allowed s z) (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ Spectrum.ev x (g.1 * move h i j t,g.2))
      (Spectrum.ev (diffOp X (velocity h i j) x) g) 0 := by
  rcases g with ⟨d,b⟩
  change HasDerivAt _ (Spectrum.ev (Spectrum.operate X (velocity h i j) x) (d,b)) _
  rw [operate_ev]
  have hm : HasDerivAt (fun t : ℝ ↦ (d * move h i j t).val) (d.val * velocity h i j) 0 :=
    (DifferentiableAt.hasDerivAt (𝕜:=ℝ) (F:=Mat K n) (f:=fun t : ℝ ↦ (move h i j t).val) (x:=0) (smooth_move h i j)).const_mul d.val
  have hc : HasFDerivAt (Spectrum.ambient x b)
      (fderiv ℝ (Spectrum.ambient x b) d.val) (d * move h i j 0).val := by
    rw [move_zero,mul_one]
    exact ((Spectrum.chart x b d).differentiableAt (by simp)).hasFDerivAt
  exact (hc.comp_hasDerivAt 0 hm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (ambient_unit x b (d * move h i j t)).symm)

def restrictVector (s : Emb K) (x : X.V) (g : Point K n) (p : special.{u} n) : ℂ :=
  sectionAt x.val g (trivialCharacter K) s p.val

variable {X : ClassicalSpace K n} {s : Emb K} {z : ℂ}

theorem at_move (x : X.V) (g : Point K n) (p : special.{u} n) (h : Allowed s z) (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ restrictVector s x g (p * flow i j (z*t)))
      (restrictVector s (diffOp X (velocity h i j) x) g p) 0 := by
  by_cases hp : definedOver s p.val
  · let d := HC.translation s p.val hp
    have ht := evaluate_move x (g*d) h i j
    rw [restrictVector,sectionAt,dif_pos hp,trivial_value]
    refine ht.congr_of_eventuallyEq ?_
    apply Filter.Eventually.of_forall
    intro t
    have he := allow_flow h i j t
    simp only [restrictVector,sectionAt,Subgroup.coe_mul,dif_pos (HC.over_mul hp he),
      trivial_value,insert_mul _ _ _ hp he,Prod.fst_mul]
    change (Adelic.value x.val (g * ((insertAt s p.val hp).1 * move h i j t,1))).down =
      (Adelic.value x.val ((g*d).1 * move h i j t,(g*d).2)).down
    simp [d,HC.translation,Adelic.value,mul_assoc]
  have he (t : ℝ) : ¬ definedOver s (p * flow i j (z*t)).val :=
    mt (HC.over_mul_iff (p:=p.val) (allow_flow h i j t)).mp hp
  simp only [restrictVector,sectionAt,dif_neg hp,dif_neg (he _)]
  exact hasDerivAt_const _ _

variable {X : ClassicalSpace K n}

def linearEval (s : Emb K) (g : Point K n) (p : special.{u} n) : X.V →ₗ[ℂ] ℂ where
  toFun x := restrictVector s x g p
  map_add' x y := by
    by_cases h : definedOver s p.val
    · simp only [restrictVector,sectionAt,dif_pos h,trivial_value]
      rfl
    simp only [restrictVector,sectionAt,dif_neg h,add_zero]
  map_smul' c x := by
    by_cases h : definedOver s p.val
    · simp only [restrictVector,sectionAt,dif_pos h,trivial_value]
      rfl
    simp only [restrictVector,sectionAt,dif_neg h,smul_zero]

theorem first_actual (s : Emb K) (x : X.V) (g : Point K n)
    (p : special.{u} n) (i j : Fin n) :
    firstOrder (atReal s) i j (restrictVector s x g) p =
      linearEval s g p (complexDiff X (Pi.single s (gen i j)) x) := by
  have hr := (at_move x g p (allow_real s) i j).deriv
  simp only [one_mul] at hr
  rw [firstOrder]
  by_cases h : Infinity.mate s = s
  · rw [←velocity_real h,complex_eval]
    simp only [atReal,decide_eq_true h,if_true,hr]
    rfl
  have hi := (at_move x g p (allow_imag h) i j).deriv
  rw [← velocity_complex h,map_smul,map_sub,map_smul,complex_eval,complex_eval]
  simp only [atReal,decide_eq_false h,Bool.false_eq_true,if_false,hr,hi]
  let L := linearEval (X:=X) s g p
  let A := diffOp X (velocity (allow_real s) i j) x
  let B := diffOp X (velocity (allow_imag h) i j) x
  change (L A - Complex.I * L B)/2 = L ((1/2:ℂ) • (A - Complex.I • B))
  rw [map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul]
  ring


end SplitLie
end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SCSchur
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter
set_option linter.unusedSectionVars false
open Spectrum BUFM.Capelli
namespace SplitLie


theorem rotate_full (X : ClassicalSpace K n) (k : unitary K n) (M : Cloud K n) :
    Spectrum.rotate X k * complexDiff X M =
      complexDiff X (inc k.val.val * M * inc (k.val⁻¹).val) * Spectrum.rotate X k := by
  induction M using generated with
  | real A =>
    rw [← map_mul,← map_mul,complex_eval,complex_eval]
    exact (rotate_op X k A).symm
  | add M N h g =>
    rw [map_add,mul_add,h,g,mul_add,add_mul,map_add,add_mul]
  | scale c M h =>
    rw [map_smul,mul_smul_comm,h,mul_smul_comm,smul_mul_assoc,map_smul,smul_mul_assoc]

def finiteOp (X : ClassicalSpace K n) (g : FiniteGL K n) : Ops X :=
  X.discrete.toMinimal.space.action g

theorem finite_full (X : ClassicalSpace K n) (g : FiniteGL K n) (M : Cloud K n) :
    finiteOp X g * complexDiff X M =
    complexDiff X M * finiteOp X g := by
  induction M using generated with
  | real A =>
    rw [complex_eval]
    exact (X.differential_commutes _ (differential X A) g).symm
  | add M N h f => rw [map_add,mul_add,add_mul,h,f]
  | scale c M h => rw [map_smul,mul_smul_comm,h,smul_mul_assoc]

abbrev centerValue (X : ClassicalSpace K n) (s : Emb K) (z : ℂ) : Ops X :=
  BUFM.Capelli.operator (RankOne.project (complexDiff X) s) z

theorem scalar (X : ClassicalSpace K n) (s : Emb K) (z : ℂ) :
    ∃ c : Coefficient.{u}, centerValue X s z = c • (1 : Ops X) := by
  have hl : RankOne.LieMap (k:=ℂ) (E:=Ops X) (n:=n) (ι:=Emb K) (complexDiff X) := extended_lie X
  apply X.scalar
  · intro g
    change Commute (centerValue X s z) (finiteOp X g)
    unfold centerValue
    have ha := (RankOne.LieMap.ident (k:=ℂ) (E:=Ops X) (n:=n) (ι:=Emb K) (complexDiff X) s hl z (finiteOp X g) (finite_full X g)).symm
    exact ha
  · intro k
    change Commute (centerValue X s z) (Spectrum.rotate X k)
    unfold centerValue
    have ha := (RankOne.rotation (k:=ℂ) (E:=Ops X) (n:=n) (ι:=Emb K) (complexDiff X) s hl z (inc k.val.val) (inc (k.val⁻¹).val)
      (by rw [←map_mul,Units.mul_inv,map_one]) (by rw [←map_mul,Units.inv_mul,map_one])
      (Spectrum.rotate X k) (rotate_full X k)).symm
    exact ha
  intro r
  obtain ⟨A,he⟩ := tangent_is_op X r
  rw [he,←complex_eval]
  unfold centerValue
  have ha := (RankOne.all_lie (k:=ℂ) (E:=Ops X) (n:=n) (ι:=Emb K) (complexDiff X) s hl z (inc A)).symm
  exact ha




end SplitLie
end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SCCapelliActual
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter
set_option linter.unusedSectionVars false
open Spectrum BUFM.Capelli
namespace SplitLie


variable {X : ClassicalSpace K n}

def shift (n : ℕ) : ℂ := ((n:ℂ)-1)/2

abbrev testCell (X : ClassicalSpace K n) (s : Emb K) (z : ℂ) (i j : Fin n) : Ops X :=
  cell (RankOne.project (complexDiff X) s) (z+shift n-i.val)
    (BUFM.Capelli.standard ℂ n i) (BUFM.Capelli.standard ℂ n j)

theorem cell_eval (s : Emb K) (z : ℂ) (i j : Fin n) (x : X.V) (g : Point K n) :
    entryOperator (atReal s) z i j (restrictVector s x g) =
      restrictVector s (testCell X s z i j x) g := by
  funext p
  rw [entryOperator,first_actual]
  let L := linearEval (X:=X) s g p
  let T := complexDiff X (Pi.single s (gen i j))
  have ht : testCell X s z i j x =
      ((BUFM.Capelli.standard ℂ n i ⬝ᵥ BUFM.Capelli.standard ℂ n j) •
        ((z+halfSum i) • x)) - T x := by
    have he : z+halfSum i = z + shift n - i.val := by unfold halfSum shift;ring
    rw [he]
    rfl
  change (if i=j then (z+halfSum i)*L x else 0) - L (T x) = L (testCell X s z i j x)
  rw [ht,map_sub,map_smul,map_smul,standard_pair,Matrix.one_apply]
  by_cases he : i = j
  · subst i
    simp only [if_true,one_smul,smul_eq_mul,one_mul]
  rw [if_neg he,if_neg (Ne.symm he),zero_smul]

variable {X : ClassicalSpace K n}

theorem ordered_eval (s : Emb K) (z : ℂ) (σ : Equiv.Perm (Fin n)) (l : List (Fin n))
    (x : X.V) (g : Point K n) :
    ordered (atReal s) z σ l (restrictVector s x g) =
      restrictVector s ((l.map (fun i ↦ testCell X s z i (σ i))).prod x) g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change entryOperator _ _ _ _ (ordered _ _ _ l _) = _
    rw [ih,cell_eval,List.map_cons,List.prod_cons]
    rfl

theorem permutation_eval (s : Emb K) (z : ℂ) (σ : Equiv.Perm (Fin n))
    (x : X.V) (g : Point K n) (p : special.{u} n) :
    ordered (atReal s) z σ (List.finRange n) (restrictVector s x g) p =
      linearEval s g p
        (term (k:=ℂ) (E:=Ops X) (n:=n) (RankOne.project (E:=Ops X) (n:=n) (k:=ℂ) (complexDiff X) s) (z+shift n)
          (BUFM.Capelli.standard ℂ n) (BUFM.Capelli.standard ℂ n) σ x) := by
  rw [ordered_eval]
  rfl

variable {X : ClassicalSpace K n}

def probe (s : Emb K) (x : X.V) (g : Point K n) (p : special.{u} n) :
    Ops X →ₗ[ℂ] ℂ where
  toFun T := linearEval s g p (T x)
  map_add' T U := map_add (linearEval (X:=X) s g p) (T x) (U x)
  map_smul' z T := map_smul (linearEval (X:=X) s g p) z (T x)

theorem probe_one (s : Emb K) (x : X.V) (g : Point K n) (p : special.{u} n) :
    probe s x g p 1 = restrictVector s x g p := rfl

theorem sign_value {E : Type*} [AddCommGroup E] [Module ℂ E] (f : E →ₗ[ℂ] ℂ)
    (z : ℤˣ) (a : E) : f (z • a) = ((z:ℤ) : ℂ) * f a := by
  rw [Units.smul_def,← Int.cast_smul_eq_zsmul ℂ,map_smul,smul_eq_mul]

theorem capelli_probe (s : Emb K) (z : ℂ) (x : X.V) (g : Point K n) (p : special.{u} n) :
    capelli (atReal s) z (restrictVector s x g) p =
      probe s x g p (centerValue X s (z + shift n)) := by
  unfold centerValue BUFM.Capelli.operator BUFM.Capelli.quantity
  rw [capelli,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [permutation_eval,sign_value (E:=Ops X)]
  rfl

theorem operates (s : Emb K) (z : ℂ) (x : X.V) (g : Point K n) (p : special.{u} n)
    {u : ℂ} (h : centerValue X s (z+shift n) = u • (1:Ops X)) :
    capelli (atReal s) z (restrictVector s x g) p = u * restrictVector s x g p := by
  rw [capelli_probe,h,map_smul,smul_eq_mul,probe_one]

variable {X : ClassicalSpace K n}

theorem normalized (X : IntegralSpace K n) (s : Emb K) :
    ∃ L : Ops X.read →ₗ[ℂ] ℂ, L 1 = 1 := by
  obtain ⟨_,⟨_,⟨x,g,c,rfl⟩,rfl⟩,hf⟩ := nonzero_germ X s
  let f := probe (X:=X.read) s x g 1
  have he : f 1 ≠ 0 := right_ne_zero_of_mul hf
  refine ⟨(f 1)⁻¹ • f,?_⟩
  rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ he]

theorem centerPolynomial (X : IntegralSpace K n) (s : Emb K) :
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = n ∧
      ∀ z, centerValue X.read s (z+shift n) = p.eval z • (1:Ops X.read) := by
  obtain ⟨L,hL⟩ := normalized X s
  obtain ⟨p,hp,hd,he⟩ := BUFM.Capelli.polynomial (k:=ℂ) (E:=Ops X.read) (n:=n)
    (RankOne.project (k:=ℂ) (E:=Ops X.read) (n:=n) (complexDiff X.read) s)
    (shift n) L hL
  refine ⟨p,hp,hd,?_⟩
  intro z
  obtain ⟨c,hc⟩ := SplitLie.scalar X.read s (z+shift n)
  have ht : centerValue X.read s (z+shift n) = c.down • (1:Ops X.read) := hc
  have hv : L (centerValue X.read s (z+shift n)) = p.eval z := he z
  rw [ht,map_smul,hL,smul_eq_mul,mul_one] at hv
  rw [←hv]
  exact ht

theorem polynomial_on_restrictions (X : IntegralSpace K n) (s : Emb K) :
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = n ∧ ScalarOn (atReal s) (germs X s) p := by
  obtain ⟨p,hp,hd,he⟩ := centerPolynomial X s
  refine ⟨p,hp,hd,?_⟩
  rintro _ ⟨_,⟨x,g,c,rfl⟩,rfl⟩ z
  have heq : restrictionOf (fun q ↦ c * sectionAt x.val g (trivialCharacter K) s q) =
      restrictVector (X:=X.read) s (c • x) g := by
    funext q
    exact (map_smul (linearEval (X:=X.read) s g q) c x).symm
  rw [heq]
  exact operates s z _ g 1 (he z)

theorem sections_mate (s : Emb K) (x : Form K n) (g : Point K n) (p : special.{u} n) :
    sectionAt x g (trivialCharacter K) s (barPoint p).val =
      sectionAt x g (trivialCharacter K) (Infinity.mate s) p.val := by
  by_cases hs : Infinity.mate s = s
  · rw [hs,real_test hs]
  have hs' : Infinity.mate (Infinity.mate s) ≠ Infinity.mate s := by
    rw [Infinity.twice]
    exact Ne.symm hs
  have h : definedOver s (barPoint p).val := fun e ↦ (hs e).elim
  have k : definedOver (Infinity.mate s) p.val := fun e ↦ (hs' e).elim
  have he : insertAt s (barPoint p).val h = insertAt (Infinity.mate s) p.val k := by
    apply injective_family
    intro t
    rw [insert_at,insert_at,Duality.extend,Duality.extend,Infinity.twice]
    change (if t=s then Duality.conjugation p.val else
        if t=Infinity.mate s then Duality.conjugation (Duality.conjugation p.val) else 1) = _
    rw [bar_twice]
    split_ifs <;> first | rfl | exact (hs (by solve_by_elim [Eq.trans,Eq.symm])).elim
  rw [sectionAt,sectionAt,dif_pos h,dif_pos k,he]

theorem germs_mate (X : IntegralSpace K n) (s : Emb K) :
    swap (germs X s) = germs X (Infinity.mate s) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_,⟨_,⟨x,g,c,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨x,g,c,rfl⟩,?_⟩
    funext p
    exact congrArg (c*·) (sections_mate s x.val g p).symm
  rintro _ ⟨_,⟨x,g,c,rfl⟩,rfl⟩
  refine ⟨_,⟨_,⟨x,g,c,rfl⟩,rfl⟩,?_⟩
  funext p
  exact congrArg (c*·) (sections_mate s x.val g p)

theorem at_mate (s : Emb K) : atReal (Infinity.mate s) = atReal s := by
  apply real_flag
  rw [Infinity.twice,eq_comm]

theorem scalar_at (X : IntegralSpace K n) (s : Emb K) :
    (localSpectra X s).left.Monic ∧ (localSpectra X s).left.natDegree = n ∧
    ScalarOn (atReal s) (germs X s) (localSpectra X s).left := by
  obtain ⟨p,hp,hd,he⟩ := polynomial_on_restrictions X s
  have h : (localSpectra X s).left = p := read_eq (nonzero_germ X s) he
  rw [h]
  exact ⟨hp,hd,he⟩

/-- The choice of zero in readSpectrum is never used on a cuspidal space.
Both Capelli operators act by monic scalar polynomials of the exact rank. -/
theorem actual_spectra (X : IntegralSpace K n) (s : Emb K) :
    (localSpectra X s).left.Monic ∧ (localSpectra X s).left.natDegree = n ∧
    ScalarOn (atReal s) (germs X s) (localSpectra X s).left ∧
    (localSpectra X s).right.Monic ∧ (localSpectra X s).right.natDegree = n ∧
    ScalarOn (atReal s) (swap (germs X s)) (localSpectra X s).right := by
  obtain ⟨hp,hd,hl⟩ := scalar_at X s
  refine ⟨hp,hd,hl,?_⟩
  have he : (localSpectra X s).right = (localSpectra X (Infinity.mate s)).left := by
    unfold localSpectra pairedSpectrum
    simp only [at_mate,germs_mate]
  rw [he,germs_mate]
  simpa only [at_mate] using scalar_at X (Infinity.mate s)




end SplitLie
end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SCHighestWeight
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter
set_option linter.unusedSectionVars false
open Spectrum BUFM.Capelli
namespace SplitLie


def unitarized (X : ClassicalSpace K n) : IntegralSpace K n :=
  ClassicalSpace.ordinary (X.twist (normalizeBy X))

def undo (X : ClassicalSpace K n) (s : Emb K) : LocalType.Logarithm.Character :=
  ⟨twistAt (normalizeBy X).inverse s,continuous_twistAt _ _⟩

def atEmbedding (X : ClassicalSpace K n) (s : Emb K) : ArchCharacter.Row n :=
  twistAndOrient (recover (unitarized X) (base (site s))) (undo X s) (reversed s)

def allParam (X : ClassicalSpace K n) (s : Emb K) :=
  recovered.all.system.embeddings.extend.parameters X s

theorem atEmbedding_trace (X : ClassicalSpace K n) (hn : 1 < n) (s : Emb K) (w : ℂˣ) :
    LocalType.Logarithm.total (atEmbedding X s) w = (allParam X s).trace w := by
  let A := ClassicalSpace.ordinary (X.twist (normalizeBy X))
  have h : OnUnitarySpectrum A.read := Unitarize.normalized X
  let Y := recovered.all.component A h (site s)
  have he : Y = recover A (base (site s)) := by
    simp only [Y,HigherCharacters.all,dif_pos hn]
    rfl
  change _ = (scalarTensor (view (CharacterData.parameter Y) s)
    (undo X s).χ (undo X s).regular).trace w
  rw [ArchParameter.trace]
  change _ = LinearMap.trace ℂ (Columns n)
    ((undo X s).χ w • (view (CharacterData.parameter Y) s).act w)
  rw [map_smul,smul_eq_mul,mul_comm]
  change _ = (view (CharacterData.parameter Y) s).trace w * _
  rw [view_trace,(CharacterData.parameter_acts Y).trace,Finset.sum_mul,he,
    ← reverse_orient,LocalType.Logarithm.total]
  apply Finset.sum_congr rfl
  intro i _
  simp only [atEmbedding,twistAndOrient,tensor_eval]
  split
  · rw [reflect_eval]
    rfl
  rfl

theorem first_labels (X : ClassicalSpace K n) (hn : 1 < n) (s : Emb K) :
    ∃ e : Equiv.Perm (Fin n), ∀ i,
      ((allParam X s).terms (e i)).first = (atEmbedding X s i).first := by
  let U : ArchCharacter.Row n := fun i ↦ reflect (atEmbedding X s i)
  have ht (w : ℂˣ) : LocalType.Logarithm.total U (LocalType.Logarithm.bar w) =
      LocalType.Logarithm.total (allParam X s).terms w := by
    rw [ArchParameter.sum,← atEmbedding_trace X hn]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [U]
    rw [reflect_eval,twice_bar]
  obtain ⟨e,he⟩ := LocalType.Logarithm.matched U _ ht
  exact ⟨e,fun i ↦ (he i).trans (reflect_second _)⟩

theorem weight_forces_realized (X : ClassicalSpace K n) (hn : 1 < n) (s : Emb K)
    {a : Fin n → ℤ} (ha : Antitone a)
    (h : ∃ e : Equiv.Perm (Fin n), ∀ i,
      ((allParam X s).terms (e i)).first = Highest.infinitesimal a i) :
    let Z := unitarized X
    let v := base (site s)
    ArchCharacter.Realizes (localSpectra Z v) (CentralColumn.entry Z v) (recover Z v) := by
  obtain ⟨e,he⟩ := first_labels X hn s
  obtain ⟨f,hf⟩ := h
  apply weight_calibration hn ha (t:=undo X s) (b:=reversed s)
  refine ⟨f.trans e.symm,fun i ↦ ?_⟩
  change (atEmbedding X s (e.symm (f i))).first = Highest.infinitesimal a i
  rw [← he,e.apply_symm_apply,hf]

abbrev archLaws : recovered.{u}.all.system.embeddings.Laws :=
  compatibility.full.arithmetic.proper.simple.scalar.spectral.laws.full.full.full.full.unitary

theorem classical_terms (X : ClassicalSpace K n) (s : Emb K) :
    ((CyclicForms.classical archLaws).all K n).arch X s = (allParam X s).terms := rfl

variable (d : FiniteComparison.Fields.{u}) (Λ : correspondenceAt d)

/-- The characters of any regular algebraic parameter used in
the placewise attachment problem are taken from the actual two
spectra. The evenly divided extension cannot occur, even before
the unitarizing twist is removed. -/
theorem ofWeight (X : ClassicalSpace K n) (hn : 1 < n) (a : Highest.Weight K n)
    (h : Highest.OfWeight ((CyclicForms.data archLaws d Λ).packets.spectrum.systems K n).classes
      X a) (s : Emb K) :
    let Z := unitarized X
    let v := base (site s)
    ArchCharacter.Realizes (localSpectra Z v) (CentralColumn.entry Z v) (recover Z v) :=
  weight_forces_realized X hn s (h.1 s) (h.2 s)




end SplitLie
end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SCUnitary
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter
set_option linter.unusedSectionVars false
open Spectrum BUFM.Capelli
namespace SplitLie


variable {X : ClassicalSpace K n}

def adjoints (B : X.V → X.V → ℂ) (P Q : Ops X) : Prop :=
  ∀ x y, B (P x) y = B x (Q y)

structure IsInvariant (B : X.V → X.V → ℂ) : Prop where
  add : ∀ x z y, B (x+z) y = B x y + B z y
  scalar : ∀ (c : ℂ) x y, B (c • x) y = c * B x y
  symmetry : ∀ x y, conj (B x y) = B y x
  nonzero : ∃ x y, B x y ≠ 0
  skew : ∀ (A : Mat K n) x y, B (diffOp X A x) y = -B x (diffOp X A y)

theorem invariant_form (h : OnUnitarySpectrum X) :
    ∃ B : X.V → X.V → ℂ, IsInvariant (X:=X) B := by
  obtain ⟨B,a,b,c,d,e⟩ := Periodic.unitary_pairing X h
  exact ⟨B,a,b,c,d,e⟩

variable {B : X.V → X.V → ℂ}

theorem IsInvariant.add_right (h : IsInvariant (X:=X) B) (x y z : X.V) :
    B x (y+z) = B x y + B x z := by
  rw [← h.symmetry, h.add, map_add, h.symmetry, h.symmetry]

theorem IsInvariant.scalar_right (h : IsInvariant (X:=X) B) (c : ℂ) (x y : X.V) :
    B x (c • y) = conj c * B x y := by
  rw [← h.symmetry, h.scalar, map_mul,h.symmetry]

theorem IsInvariant.laws (h : IsInvariant (X:=X) B) :
    BUFM.Capelli.Adjoint.Laws (adjoints (X:=X) B) where
  zero x y := by
    change B 0 y = B x 0
    simpa only [zero_smul,map_zero,zero_mul] using
      (h.scalar 0 x y).trans ((by rw [h.scalar_right 0, map_zero] : (0:ℂ)*B x y = B x ((0:ℂ) • y)))
  one x y := rfl
  add {P Q U V} hP hU x y := by
    change B (P x + U x) y = B x (Q y + V y)
    rw [h.add, hP, hU, h.add_right]
  mul {P Q U V} hP hU x y := by
    change B (P (U x)) y = B x (V (Q y))
    rw [hP, hU]
  scalar c {P Q} hP x y := by
    change B (c • P x) y = B x (conj c • Q y)
    rw [h.scalar, h.scalar_right, starRingEnd_self_apply, hP]

def mirror (M : Cloud K n) : Cloud K n :=
  fun s ↦ Matrix.of fun i j ↦ conj (M (Infinity.mate s) i j)

theorem pair_mirror (A B : Mat K n) :
    mirror (pair A B) = inc A + (-Complex.I) • inc B := by
  funext s
  ext i j : 1
  change conj (pair A B (Infinity.mate s) i j) =
    inc A s i j + (-Complex.I) * inc B s i j
  rw [pair_at,inc_mate,inc_mate,map_add,map_mul,Complex.conj_I,
    starRingEnd_self_apply,starRingEnd_self_apply]

theorem mirror_gen (s : Emb K) (i j : Fin n) :
    mirror (Pi.single s (gen i j)) = Pi.single (Infinity.mate s) (gen i j) := by
  funext t
  ext a b : 1
  by_cases he : t = Infinity.mate s
  · subst t
    simp only [mirror, Matrix.of_apply, Infinity.twice,Pi.single_eq_same,gen_entry]
    split_ifs <;> simp
  · have hne : Infinity.mate t ≠ s := by
      intro ht
      apply he
      rw [←ht,Infinity.twice]
    simp only [mirror,Matrix.of_apply,Pi.single_eq_of_ne he,Pi.single_eq_of_ne hne,
      Matrix.zero_apply,map_zero]

variable {X : ClassicalSpace K n} {B : X.V → X.V → ℂ}

theorem IsInvariant.skew_extended (h : IsInvariant (X:=X) B) (M : Cloud K n) :
    adjoints (X:=X) B (complexDiff X M) (-(complexDiff X (mirror M))) := by
  obtain ⟨A,C,rfl⟩ := pair_surj M
  rw [pair_mirror,pair,map_add,map_add,map_smul,map_smul,complex_eval,complex_eval]
  intro x y
  change B (diffOp X A x + Complex.I • diffOp X C x) y =
    B x (-(diffOp X A y + (-Complex.I) • diffOp X C y))
  rw [h.add,h.scalar,h.skew,h.skew,← neg_one_smul ℂ (_ + _),h.scalar_right,
    h.add_right,h.scalar_right,map_neg,map_neg,map_one,Complex.conj_I]
  ring

theorem IsInvariant.skew_at (h : IsInvariant (X:=X) B) (s : Emb K) :
    BUFM.Capelli.Adjoint.Skew (adjoints (X:=X) B)
      (RankOne.project (complexDiff X) s)
      (RankOne.project (complexDiff X) (Infinity.mate s)) := by
  intro i j
  have h₁ := h.skew_extended (Pi.single s (gen i j))
  rw [mirror_gen] at h₁
  exact h₁

variable {X : ClassicalSpace K n} {B : X.V → X.V → ℂ}

theorem IsInvariant.reflect_at (h : IsInvariant (X:=X) B) (s : Emb K) (z : ℂ) :
    adjoints (X:=X) B (centerValue X s (z+shift n))
      (((-1:ℂ)^n) • centerValue X (Infinity.mate s) (-conj z+shift n)) := by
  have hl : RankOne.LieMap (k:=ℂ) (E:=Ops X) (n:=n) (ι:=Emb K) (complexDiff X) := extended_lie X
  have hbr := RankOne.bracket (k:=ℂ) (n:=n) (ι:=Emb K) (E:=Ops X)
    (complexDiff X) (Infinity.mate s) hl
  unfold centerValue
  have he := h.laws.reflection (h.skew_at s) hbr z
  exact he

theorem IsInvariant.scalar_eq (h : IsInvariant (X:=X) B) {a b : ℂ}
    (he : adjoints (X:=X) B (a • (1 : Ops X)) (b • (1 : Ops X))) :
    b = conj a := by
  obtain ⟨x,y,hxy⟩ := h.nonzero
  have hd := he x y
  change B (a • x) y = B x (b • y) at hd
  rw [h.scalar,h.scalar_right] at hd
  have ht := mul_right_cancel₀ hxy hd
  rw [ht,starRingEnd_self_apply]

theorem center_acts (X : IntegralSpace K n) (s : Emb K) (z : ℂ) :
    centerValue X.read s (z+shift n) = (localSpectra X s).left.eval z • (1:Ops X.read) := by
  obtain ⟨p,hp,hd,he⟩ := centerPolynomial X s
  have h' : ScalarOn (atReal s) (germs X s) p := by
    rintro _ ⟨_,⟨x,g,c,rfl⟩,rfl⟩ w
    have heq : restrictionOf (fun q ↦ c * sectionAt x.val g (trivialCharacter K) s q) =
        restrictVector (X:=X.read) s (c • x) g := by
      funext q
      exact (map_smul (linearEval (X:=X.read) s g q) c x).symm
    rw [heq]
    exact operates s w _ g 1 (he w)
  have ht : (localSpectra X s).left = p := read_eq (nonzero_germ X s) h'
  rw [ht]
  exact he z

theorem spectral_reflection (X : IntegralSpace K n) (hu : OnUnitarySpectrum X.read)
    (s : Emb K) (z : ℂ) :
    (localSpectra X s).right.eval (-conj z) = (-1 : ℂ)^n * conj ((localSpectra X s).left.eval z) := by
  obtain ⟨B,hB⟩ := invariant_form hu
  have ha := hB.reflect_at s z
  rw [center_acts,center_acts,smul_smul] at ha
  have he : (localSpectra X s).right = (localSpectra X (Infinity.mate s)).left := by
    unfold localSpectra pairedSpectrum
    simp only [at_mate,germs_mate]
  rw [he, ← hB.scalar_eq ha,← mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]




end SplitLie
end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
