import KMSweep


-- KMSheet
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

open Angular
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
open CyclicForms.Journal.PrimeEval.Terminal

def Stays (i : ℕ) (a : Ambient K n) := level a = 0 ∧
  ∀ j : Ix.{u} n, idx j < i → ∀ b, a.val b j = (1 : Matrix _ _ _) b j

lemma Stays.one (i : ℕ) : Stays i (1 : Ambient K n) := ⟨level_one,fun _ _ _ ↦ rfl⟩

lemma Stays.pin {a : Ambient K n} (ha : Stays i a) {j : Ix.{u} n} (hj : idx j < i) :
    Pins (split K n a) j := by
  constructor
  · intro k
    change (a.val k j).1 = _
    rw [ha.2 j hj k,Matrix.one_apply,Matrix.one_apply];split <;> rfl
  intro k
  change (a.val k j).2 = _
  rw [ha.2 j hj k,Matrix.one_apply,Matrix.one_apply];split <;> rfl

lemma Stays.step {j : Ix.{u} n} {a : Ambient K n} (ha : Stays (idx j+1) a)
    (x : Row K n) : Stays (idx j) (a * C j x) := by
  refine ⟨by rw [level_add,ha.1,level_C,zero_add],?_⟩
  intro k hk b
  have hn : k ≠ j := by rintro rfl;omega
  have he (p : Ix.{u} n) : (C j x).val p k = (1 : Matrix _ _ _) p k := by
    simp [C,col_entry,hn]
  rw [Units.val_mul,Matrix.mul_apply]
  simp only [he,←Matrix.mul_apply,mul_one]
  exact ha.2 k (by omega) b

structure Sheet (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (i : ℕ) (f : X.V → Ambient K n → ℂ) : Prop extends Carrier V f where
  stage : ∀ y, Stage i (f y)
  last : ∀ y, terminal i (f y) = wh y
  finite : ∀ y a k, f ((CyclicForms.functions X).action k y) a = f y (a*finitePart K n k)
  inherits : ∀ y g (M : ℝ), (∀ a : Ambient K n, Stays i a → ‖sample y (a*g)‖ ≤ M) → ‖f y g‖ ≤ M

variable {f : X.V → Ambient K n → ℂ} {j : Ix.{u} n}

lemma Sheet.start (hx : OnUnitarySpectrum X) : Sheet V n (sample (X:=X)) := by
  refine ⟨⟨fun y ↦ (sample_stage y).cont,sample_cap hx,sample_transport⟩,
    sample_stage,fun _ ↦ rfl,sample_action,?_⟩
  intro y g M h
  simpa only [one_mul] using h _ (Stays.one _)

lemma Sheet.downward (hf : Sheet V (idx j+1) f) (hj : 0 < idx j) :
    Sheet V (idx j) (fun y ↦ down j (f y)) := by
  refine ⟨hf.toCarrier.down hf.stage hj,fun y ↦ (hf.stage y).lower hj,?_,?_,?_⟩
  · intro y;rw [←hf.last y,terminal_step hj]
  · intro y a k
    simp only [down,Data.projectColumn,Data.Flow.apply,hf.finite,mul_assoc]
  intro y g M h
  let Q := (datum K).segment j (idx j)
  have he := flow_int (fund K n) Q ((hf.stage y).stable.col (hf.stage y).cont _) g
  refine le_trans (le_of_eq (congrArg Norm.norm he)) ?_
  have hl (v : Row K n) : ‖Q.θ v * f y (Q.u v*g)‖ ≤ M := by
    have hq : ‖Q.θ v‖ = 1 := by
      change ‖((datum K).phase (C j v))⁻¹‖ = 1
      rw [norm_inv,show ‖(datum K).phase (C j v)‖ = 1 from (datum K).unit _,inv_one]
    rw [norm_mul,hq,one_mul]
    exact hf.inherits y _ M fun a ha ↦ by simpa only [mul_assoc] using h _ (ha.step v)
  simpa using norm_integral_le_of_norm_le_const (μ:=(fund K n).ν) (C:=M)
    (f:=fun v ↦ Q.θ v * f y (Q.u v*g)) (Eventually.of_forall hl)

theorem sheet (hx : OnUnitarySpectrum X) (hi : 0 < i) (hn : i ≤ n) :
    ∃ f : X.V → Ambient K n → ℂ, Sheet V i f := by
  induction hn using Nat.decreasingInduction with
  | self => exact ⟨_,Sheet.start hx⟩
  | of_succ i hn ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    let j : Ix.{u} n := ⟨⟨i,hn⟩⟩
    exact ⟨_,hf.downward (j:=j) hi⟩

variable {r : ℕ} (B : Fin r → Angular.Arc K n V) (P : Fin r → Angular.Window V) (b : Ambient K n)

theorem Sheet.final (hf : Sheet V i f) (hi : 0 < i) (hn : i ≤ n) (y : X.V) :
    terminal i (response B P b f y) = response B P b wh y := by
  rw [←hf.toCarrier.terminal B P b y hi hn hf.stage]
  simp only [hf.last]

theorem Sheet.start_stage (hf : Sheet V i f) (y : X.V) : Stage i (response B P b f y) :=
  hf.toCarrier.stage B P b y (hf.stage y)

theorem Sheet.down_response (hf : Sheet V (idx j+1) f) (y : X.V) :
    down j (response B P b f y) = response B P b (fun a ↦ down j (f a)) y :=
  (sweep B P b y _ hf.toCarrier ((hf.stage y).stable.col (hf.stage y).cont _)).symm

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

open Angular
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {r : ℕ} {I : Type w} {a : I → Ambient K n} {w : I → ℝ}
  {B : Fin r → Angular.Arc K n V} {f : X.V → Ambient K n → ℂ}

structure Envelope (X : ClassicalSpace K n) (i : ℕ) (a : I → Ambient K n) (w : I → ℝ) : Prop where
  positive : ∀ z, 0 ≤ w z
  estimate : ∃ L : ℕ, ∀ (y : X.V) (D : Set (FiniteGL K n)) (E : ℝ), IsCompact D →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : I) (g c : Ambient K n), Stays i g → (split K n c⁻¹).2 ∈ D →
      |level c⁻¹| ≤ E → ‖sample y (g * (a z * c))‖ ≤ C * w z * Angular.scale c⁻¹ ^ L

theorem Envelope.source (h : Envelope X i a w) (hf : Sheet V i f) (hB : ConstantFinite B)
    (b : Ambient K n) :
    ∃ N : ℕ, Source B b (fun q : I × (Fin r → V) ↦ fun y g ↦ f y (a q.1 * g)) Prod.snd
      (fun q ↦ w q.1 * Rankin.Harmonic.size q.2 ^ N) := by
  obtain ⟨L,hL⟩ := h.estimate
  obtain ⟨N,hN⟩ := run_envelope B b hB
  refine ⟨N*L,fun q ↦ left_proper hf.cont _,fun q j ↦ left_law (hf.law _) _,
    fun q ↦ mul_nonneg (h.positive _) (pow_nonneg (Rankin.Harmonic.size_pos _).le _),?_⟩
  intro y D hD
  obtain ⟨C,E,M,hC,hM,hm⟩ := hN D hD
  obtain ⟨R,hR,hr⟩ := hL y C E hC
  refine ⟨R*M^L,by positivity,?_⟩
  rintro ⟨z,t⟩ u hu
  obtain ⟨ha,he,hh⟩ := hm t u hu
  refine hf.inherits _ _ _ (fun g hg ↦ (hr z g _ hg ha he).trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos _).le hh L)
    (mul_nonneg hR (h.positive z))).trans_eq ?_
  dsimp only
  rw [mul_pow,pow_mul];ring

theorem Envelope.response (h : Envelope X i a w) (hf : Sheet V i f) (hB : ConstantFinite B)
    (P : Fin r → Angular.Window V) (b : Ambient K n) (y : X.V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖Angular.response B P b f y (a z)‖ ≤ M * w z := by
  obtain ⟨N,hN⟩ := h.source hf hB b
  let L := Module.finrank ℝ V + 1
  obtain ⟨C,hC,hc⟩ := hN.rapid P y (N+L)
  let J := fun t : Fin r → V ↦ (Rankin.Harmonic.size t ^ L)⁻¹
  have hi : Integrable J := Rankin.Harmonic.integrable_size L (Nat.lt_succ_self _)
  have hp : 0 ≤ ∫ t, J t := integral_nonneg (fun t ↦
    inv_nonneg.mpr (pow_nonneg (Rankin.Harmonic.size_pos _).le _))
  refine ⟨C * ∫ t, J t,by positivity,fun z ↦ ?_⟩
  refine (norm_integral_le_of_norm_le (hi.const_mul (C * w z))
    (Eventually.of_forall fun t ↦ ?_)).trans_eq ?_
  · have he := hc (z,t)
    dsimp only at he
    rw [pow_add,←mul_assoc C (w z),mul_assoc] at he
    have ht := pow_pos (Rankin.Harmonic.size_pos t) N
    rw [mul_comm (C * w z) (_^N)] at he
    dsimp only [J]
    rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (Rankin.Harmonic.size_pos _) _),mul_comm]
    exact le_of_mul_le_mul_left he ht
  rw [integral_const_mul];ring

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMMark
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

lemma tiny {U : Set (FiniteRing K)} (hU : U ∈ 𝓝 0) :
    ∃ d : K, d ≠ 0 ∧ adele K d ∈ U := by
  let x : ℕ → FiniteRing K := fun n ↦ adele K (n:K)
  have hx (n : ℕ) : x n ∈ O K := by
    simpa only [x,map_natCast,nsmul_eq_mul,mul_one] using (O K).nsmul_mem (one_int K) n
  obtain ⟨a,_,φ,hφ,ha⟩ := (compact_int K).tendsto_subseq hx
  have ht := (ha.comp (tendsto_add_atTop_nat 1)).sub ha
  rw [sub_self] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (show ∀ᶠ x in 𝓝 (0 : FiniteRing K), x ∈ U from hU)).exists
  refine ⟨(φ (k+1):K)-φ k,sub_ne_zero.mpr ?_,by rw [map_sub];exact hk⟩
  exact_mod_cast (hφ (Nat.lt_succ_self k)).ne'

lemma denom {D : Set (FiniteGL K n)} (hD : IsCompact D) :
    ∃ d : K, d ≠ 0 ∧ ∀ a ∈ D, ∀ i j, a.val i j * adele K d ∈ O K := by
  let S (i j : Ix.{u} n) := {p : FiniteGL K n × FiniteRing K | p.1.val i j * p.2 ∈ O K}
  have ho (i j) : IsOpen (S i j) := (open_int K).preimage
    (((Units.continuous_val.comp continuous_fst).matrix_elem i j).mul continuous_snd)
  have ht : IsOpen (⋂ i, ⋂ j, S i j) :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite (ho i)
  have hs : D ×ˢ ({0} : Set (FiniteRing K)) ⊆ ⋂ i, ⋂ j, S i j := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    change z = 0 at hz
    subst z
    exact Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ by
      change a.val i j * 0 ∈ O K;rw [mul_zero];exact (O K).zero_mem
  obtain ⟨A,U,_,ho,hA,hU,hu⟩ := generalized_tube_lemma hD isCompact_singleton ht hs
  obtain ⟨d,hd,he⟩ := tiny (ho.mem_nhds (hU (Set.mem_singleton _)))
  exact ⟨d,hd,fun a ha i j ↦ Set.mem_iInter.mp (Set.mem_iInter.mp
    (hu (show (a,adele K d) ∈ A ×ˢ U from ⟨hA ha,he⟩)) i) j⟩

lemma mark_pinned {p : Ambient K n} {j : Ix.{u} n} (hp : Pins (split K n p) j)
    {c : Ambient K n} {d : K} (hd : d ≠ 0)
    (hu : ∀ i, (split K n c⁻¹).2.val i j * adele K d ∈ O K) :
    Marked (split K n (p*c)) (Angular.scale c⁻¹ * (1 + ‖original K d‖)) := by
  rw [map_mul]
  apply marks_from_pin hp hd
  · intro i
    apply (norm_mul_le _ _).trans
    refine mul_le_mul ?_ (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) (Angular.scale_pos _).le
    rw [←Prod.fst_inv,←map_inv]
    exact (norm_le_pi_norm _ j).trans (Angular.row_le_scale _ i)
  intro i
  rw [←Prod.snd_inv,←map_inv];exact hu i

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

variable {A : Type w} {a : A → Ambient K n} {w u : A → ℝ}

structure Column (i : ℕ) (a : A → Ambient K n) (u : A → ℝ) : Prop where
  positive : ∀ z, 0 < u z
  marks : ∀ D : Set (FiniteGL K n), IsCompact D →
    ∃ M : ℝ, 0 < M ∧ ∀ (z : A) (g c : Ambient K n), Stays i g → (split K n c⁻¹).2 ∈ D →
       Marked (split K n (g*(a z*c))) (M * u z * Angular.scale c⁻¹)

lemma Column.bound (hx : OnUnitarySpectrum X) (h : Column i a u) (hw : ∀ z, 0 ≤ w z)
    (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (he : ∀ z, u z ^ (k * dimRow K n) * Real.exp (-(k:ℝ) * level (a z)) ≤ R * w z) :
    Envelope X i a w := by
  let L := k * dimRow K n
  refine ⟨hw,L,fun y D E hD ↦ ?_⟩
  obtain ⟨C,hC,hc⟩ := rapid_marked hx y k
  obtain ⟨M,hM,hm⟩ := h.marks D hD
  refine ⟨C * (n*M)^L * Real.exp (k*E) * R,by positivity,fun z g c hg hd hb ↦ ?_⟩
  let U := M * u z * Angular.scale c⁻¹
  have hu := h.positive z
  have hv := Angular.scale_pos c⁻¹
  have hU : 0 < U := by unfold U;positivity
  have hh := hc _ _ hU (hm z g c hg hd)
  change ‖sample y (g*(a z*c))‖ * Real.exp (k * depth _) ≤ C * (n*U)^L at hh
  rw [depth,ContinuousMulEquiv.symm_apply_apply,level_add,hg.1,zero_add,level_add] at hh
  have hq : level c⁻¹ = -level c := (neg_eq_of_add_eq_zero_right
    (by rw [←level_add,mul_inv_cancel,level_one])).symm
  rw [hq] at hb
  have h1 : -(k:ℝ)*(level (a z)+level c) ≤ -(k:ℝ)*level (a z) + k*E := by
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (Nat.cast_nonneg (α:=ℝ) k)]
  have h2 : ‖sample y (g*(a z*c))‖ ≤ C * (n*U)^L *
      (Real.exp (-(k:ℝ)*level (a z)) * Real.exp (k*E)) := by
    rw [←Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by positivity))
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    exact hh
  refine h2.trans ?_
  calc
    _ = C * (n*M)^L * Real.exp (k*E) *
        (u z ^ L * Real.exp (-(k:ℝ)*level (a z))) * Angular.scale c⁻¹ ^ L := by
      unfold U
      simp only [mul_pow];ring
    _ ≤ _ := by
      rw [mul_assoc _ R (w z)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he z) (by positivity))
        (by positivity)

lemma Column.fixed {j : Ix.{u} n} (hj : idx j < i)
    (ha : ∀ z, ∀ b, (a z).val b j = (1 : Matrix _ _ _) b j) :
    Column i a (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ one_pos,fun D hD ↦ ?_⟩
  obtain ⟨d,hd,h⟩ := denom hD
  refine ⟨1 + ‖original K d‖,by positivity,fun z g c hg hc ↦ ?_⟩
  have he (b : Ix.{u} n) : (g*a z).val b j = (1 : Matrix _ _ _) b j := by
    rw [Units.val_mul,Matrix.mul_apply]
    simp only [ha,←Matrix.mul_apply,mul_one]
    exact hg.2 j hj b
  have hp : Pins (split K n (g*a z)) j := by
    constructor
    · intro b
      change ((g*a z).val b j).1 = _
      rw [he b,Matrix.one_apply,Matrix.one_apply];split <;> rfl
    intro b
    change ((g*a z).val b j).2 = _
    rw [he b,Matrix.one_apply,Matrix.one_apply];split <;> rfl
  rw [←mul_assoc,mul_one,mul_comm _ (Angular.scale c⁻¹)]
  exact mark_pinned hp hd (fun l ↦ h _ hc l _)

theorem level_envelope {j : Ix.{u} n} (hx : OnUnitarySpectrum X) (hj : idx j < i)
    (ha : ∀ z, ∀ b, (a z).val b j = (1 : Matrix _ _ _) b j)
    (s : ℝ) {b : ℝ} (hb : ∀ z, b ≤ level (a z)) :
    Envelope X i a (fun z ↦ Real.exp (-s*level (a z))) := by
  obtain ⟨k,hk⟩ := exists_nat_gt s
  apply (Column.fixed hj ha).bound hx (fun z ↦ (Real.exp_pos _).le) k
    (R:=Real.exp ((s-k)*b)) (Real.exp_pos _).le
  intro z
  rw [one_pow,one_mul,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonpos_left (hb z) (sub_nonpos.mpr hk.le)]

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

theorem sum_lower (K : Type u) [Field K] [NumberField K] (n : ℕ) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g : Point K n, Reduced g → |depth g| ≤ B →
      -D ≤ ∑ i, Real.log (Spectrum.size g i) := by
  obtain ⟨A,hA,ha⟩ := standard_box K n
  obtain ⟨C,hC⟩ := hA.bddAbove_image depth_cont.abs.continuousOn
  refine ⟨max (C+B) 0,le_max_right _ _,fun g hg hb ↦ ?_⟩
  have hc : |depth (frame g,g.2)| ≤ C := hC (Set.mem_image_of_mem _ (ha g hg))
  let x := ∑ i, Real.log (Spectrum.size g i)
  by_cases he : 0 ≤ x
  · exact (neg_nonpos.mpr (le_max_right _ _)).trans he
  have hn : (1:ℝ) ≤ archdim K := by exact_mod_cast archdim_pos K
  have h := mul_le_mul_of_nonpos_right hn (le_of_not_ge he)
  change _ ≤ x
  rw [one_mul] at h
  refine le_trans (neg_le_neg (le_max_left _ _)) ?_
  have hd := affine g
  change depth g = depth _ - archdim K * x at hd
  linarith only [hd,h,(abs_le.mp hc).1,(abs_le.mp hb).2]

lemma height_max (g : Point K n) (p : Ix.{u} n) {D : ℝ} {L : ℕ} (hD : 0 ≤ D)
    (hL : n ≤ L) (hs : -D ≤ ∑ i, Real.log (Spectrum.size g i))
    (hp : ∀ i, Real.log (Spectrum.size g i) ≤ Real.log (Spectrum.size g p)) :
    logHeight g ≤ L * (Real.log (Spectrum.size g p) + D) + D := by
  let x := fun i : Ix.{u} n ↦ Real.log (Spectrum.size g i)
  let U := x p
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt (show (p.down.val) < n from p.down.isLt)
  have hu : ∑ i, x i ≤ (n:ℝ)*U := by
    simpa only [Finset.card_univ,Fintype.card_ulift,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ x U (fun i _ ↦ hp i)
  have he : 0 ≤ U+D := by
    by_contra! e
    have hu' := mul_le_mul_of_nonpos_right hn (show U ≤ 0 by linarith)
    rw [one_mul] at hu'
    exact (not_lt.mpr hs) (hu.trans_lt (hu'.trans_lt (by linarith)))
  have hl : (n:ℝ)*(U+D) ≤ L*(U+D) := mul_le_mul_of_nonneg_right (by exact_mod_cast hL) he
  have h0 : 0 ≤ (L:ℝ)*(U+D)+D := by positivity
  apply (pi_norm_le_iff_of_nonneg h0).mpr
  intro i
  change ‖x i‖ ≤ _
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_,?_⟩
  · have hi := Finset.single_le_sum (s:=Finset.univ) (f:=fun i ↦ U-x i)
      (fun j _ ↦ sub_nonneg.mpr (hp j)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_ulift,
      Fintype.card_fin,nsmul_eq_mul] at hi
    have h' := mul_le_mul_of_nonneg_right hn hD
    change -D ≤ ∑ i, x i at hs
    dsimp only at hi
    have ht : U-x i ≤ (L:ℝ)*(U+D) := by
      refine hi.trans (le_trans ?_ hl)
      rw [mul_add]
      exact sub_le_iff_le_add.mpr (by linarith only [hs,h'])
    linarith only [ht,he]
  have h' := mul_le_mul_of_nonneg_right hn he
  exact (show x i ≤ U from hp i).trans (by linarith only [h',hl,hD])

theorem strongest (K : Type u) [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
    (B : ℝ) {L : ℕ} (hL : n ≤ L) (k : ℕ) :
    ∃ (p : Point K n → Ix.{u} n) (R : ℝ), 0 ≤ R ∧ ∀ g, Reduced g → |depth g| ≤ B →
      (Spectrum.size g (p g))⁻¹ ^ L * Real.exp (-(k:ℝ)*depth g) ≤ R * Real.exp (-logHeight g) := by
  obtain ⟨D,hD,hd⟩ := sum_lower K n B
  have hs (g : Point K n) : ∃ p, ∀ i, Real.log (Spectrum.size g i) ≤ Real.log (Spectrum.size g p) := by
    obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ (fun i ↦ Real.log (Spectrum.size g i))
      ⟨⟨⟨0,hn⟩⟩,Finset.mem_univ _⟩
    exact ⟨p,fun i ↦ hp i (Finset.mem_univ _)⟩
  choose p hp using hs
  refine ⟨p,Real.exp (L*D+D+k*B),by positivity,fun g hg hb ↦ ?_⟩
  have h1 := height_max g _ hD hL (hd g hg hb) (hp g)
  have e : (Spectrum.size g (p g))⁻¹ ^ L = Real.exp (L * (-Real.log (Spectrum.size g (p g)))) := by
    rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (Spectrum.size_pos _ _)]
  rw [e,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [h1,mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (Nat.cast_nonneg (α:=ℝ) k)]

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMFramed
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

def fixedPart (h : n ≤ m) (g : Point K n) : Ambient K m :=
  grow h ((split K n).symm (frame g,g.2))

lemma fixed_bounded (K : Type u) [Field K] [NumberField K] (h : n ≤ m) :
    ∃ A : Set (Ambient K m), IsCompact A ∧ ∀ g : Point K n, Reduced g → fixedPart h g ∈ A := by
  obtain ⟨B,hB,hb⟩ := standard_box K n
  exact ⟨_,(hB.image (split K n).symm.continuous).image (continuous_grow h),fun g hg ↦
    Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (hb g hg))⟩

lemma grow_frame (h : n ≤ m) (a : Ambient K n) :
    grow h a = archPart K m (grow h (scales (split K n a))) * fixedPart h (split K n a) := by
  rw [fixedPart,←grow_archPart,←map_mul]
  congr 1
  apply (split K n).injective
  rw [map_mul,Angular.split_arch,ContinuousMulEquiv.apply_symm_apply]
  exact Prod.ext (mul_inv_cancel_left _ _).symm (one_mul _).symm

lemma column_scales (h : n ≤ m) (g : Point K n) (q : Factor K m) (k : Ix.{u} m) (p : Ix.{u} n) :
    (q * (grow h (scales g))⁻¹).val k (put h p)
      = q.val k (put h p) * algebraMap ℝ (realRing K) (Spectrum.size g p)⁻¹ := by
  let r (i : Ix.{u} m) := if e : idx i < n then
    algebraMap ℝ (realRing K) (Spectrum.size g (take i e))⁻¹ else 1
  have he : ((grow h (scales g))⁻¹).val = Matrix.diagonal r := by
    rw [←map_inv]
    apply Matrix.ext;intro i j
    rcases full_cases h i j with ⟨a,b,rfl,rfl⟩|e
    · rw [inside]
      change Matrix.diagonal (fun p ↦ algebraMap ℝ (realRing K) (Spectrum.size g p)⁻¹) a b = _
      simp [Matrix.diagonal_apply,r,(put_inj h).eq_iff,put_lt,take_put]
    rw [active _ _ _ _ e]
    by_cases h' : i=j
    · subst j;simp [r,dif_neg (show ¬idx i < n by omega)]
    simp [Matrix.one_apply,h']
  rw [Units.val_mul,he,Matrix.mul_diagonal]
  exact congrArg (_ * ·) (dif_pos (put_lt h p))

lemma column_bound (h : n ≤ m) (g : Point K n) (c : Ambient K m) (k : Ix.{u} m) (p : Ix.{u} n)
    (d : K) :
    ‖((split K m c).1 * (grow h (scales g))⁻¹).val k (put h p) * original K d‖ ≤
      Angular.scale c * (Spectrum.size g p)⁻¹ * ‖original K d‖ := by
  rw [column_scales]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_mul_le _ _).trans ?_
  have hone : ‖(1 : realRing K)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro σ;rw [map_one,Pi.one_apply,norm_one]
  rw [norm_algebraMap,Real.norm_of_nonneg (inv_nonneg.mpr (Spectrum.size_pos _ _).le)]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (inv_nonneg.mpr (Spectrum.size_pos _ _).le) hone) (norm_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ (put h p)).trans (Angular.row_le_scale c k))
    (inv_nonneg.mpr (Spectrum.size_pos _ _).le)

lemma mark_lower (h : n ≤ m) (a : Ambient K n) (c : Ambient K m) (p : Ix.{u} n)
    {u : Ambient K m} (hu : Pins (split K m u) (put h p)) {d : K} (hd : d ≠ 0)
    (hf : ∀ i, (split K m (c⁻¹*(fixedPart h (split K n a))⁻¹)).2.val i (put h p) * adele K d ∈ O K)
    {M : ℝ} (hM : Angular.scale (fixedPart h (split K n a))⁻¹ ≤ M) :
    Marked (split K m (u * (grow h a * c)))
      ((M * (1+‖original K d‖)) * (Spectrum.size (split K n a) p)⁻¹ * Angular.scale c⁻¹) := by
  let g := split K n a
  let b := c⁻¹*(fixedPart h g)⁻¹
  rw [map_mul]
  apply marks_from_pin hu hd
  · intro i
    rw [←Prod.fst_inv,←map_inv,_root_.mul_inv_rev,grow_frame h a,_root_.mul_inv_rev,←mul_assoc,
      map_mul,map_inv,Angular.split_arch]
    refine (column_bound h g b i p d).trans ?_
    have hb : Angular.scale b ≤ Angular.scale c⁻¹ * M :=
      (Angular.scale_mul _ _).trans (mul_le_mul_of_nonneg_left hM (Angular.scale_pos _).le)
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hb
      (inv_nonneg.mpr (Spectrum.size_pos g p).le)) (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _) ((mul_nonneg (Angular.scale_pos b).le
        (inv_nonneg.mpr (Spectrum.size_pos _ _).le)).trans (mul_le_mul_of_nonneg_right hb
          (inv_nonneg.mpr (Spectrum.size_pos g p).le)))) ?_
    unfold g;exact le_of_eq (by ring)
  intro i
  rw [←Prod.snd_inv,←map_inv,_root_.mul_inv_rev,grow_frame h a,_root_.mul_inv_rev,
    ←mul_assoc,map_mul,map_inv,Angular.split_arch,Prod.snd_mul,Prod.snd_inv,inv_one,mul_one]
  exact hf i

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

variable {j : Ix.{u} m} {Y' : ClassicalSpace K m} {A : Type w} (h : n ≤ m)
  (a : A → Ambient K n) (x : A → Row K m)

lemma tall_column (hj : idx j = n) (ha : ∀ z, Reduced (split K n (a z))) (p : Point K n → Ix.{u} n) :
    Column (idx j+1) (fun z ↦ C j (x z) * grow h (a z))
      (fun z ↦ (Spectrum.size (split K n (a z)) (p (split K n (a z))))⁻¹) := by
  refine ⟨fun z ↦ inv_pos.mpr (Spectrum.size_pos _ _),fun D hD ↦ ?_⟩
  obtain ⟨U,hU,hu⟩ := fixed_bounded K h
  obtain ⟨M,hM⟩ := hU.inv.bddAbove_image Angular.scale_cont.continuousOn
  obtain ⟨d,hd,he⟩ := denom (hD.mul (hU.inv.image (split K m).continuous.snd))
  refine ⟨(max M 1) * (1+‖original K d‖),mul_pos (lt_max_of_lt_right one_pos) (by positivity),
    fun z g c hg hc ↦ ?_⟩
  have h1 : (fixedPart h (split K n (a z)))⁻¹ ∈ U⁻¹ := Set.inv_mem_inv.mpr (hu _ (ha z))
  have ht := (hM (Set.mem_image_of_mem _ h1)).trans (le_max_left _ (1:ℝ))
  have h2 : (split K m (c⁻¹*(fixedPart h (split K n (a z)))⁻¹)).2 ∈
      D * (fun t ↦ (split K m t).2) '' U⁻¹ := by
    rw [map_mul,Prod.snd_mul]
    exact Set.mul_mem_mul hc (Set.mem_image_of_mem _ h1)
  rw [mul_assoc (C j (x z)), ←mul_assoc g]
  exact mark_lower h _ _ _ ((hg.step _).pin (by rw [hj];exact put_lt _ _)) hd
    (fun i ↦ he _ h2 _ _) ht

theorem slab_envelope (hx : OnUnitarySpectrum Y') (hn : 0 < n) (hj : idx j = n)
    (ha : ∀ z, Reduced (split K n (a z))) {B : ℝ} (hb : ∀ z, |level (a z)| ≤ B) :
    Envelope Y' (idx j+1) (fun z ↦ C j (x z) * grow h (a z)) (fun z ↦ decay (a z)) := by
  obtain ⟨p,R,hR,he⟩ := strongest K hn B (h.trans (Nat.le_mul_of_pos_right _
    (dimRow_pos K Y'.positive))) m
  refine (tall_column h a x hj ha p).bound hx (fun z ↦ (Real.exp_pos _).le) m hR ?_
  intro z
  have hd : depth (split K n (a z)) = level (a z) :=
    congrArg level ((split K n).symm_apply_apply _)
  have hr := he _ (ha z) (hd.symm ▸ hb z)
  rw [hd] at hr
  rw [level_add,level_C,zero_add,grow_level]
  exact hr

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {r : ℕ} {B : Fin r → Angular.Arc K m V} {f : Y'.V → Ambient K m → ℂ}
    (P : Fin r → Angular.Window V) (b : Ambient K m)

theorem slab_decay (hx : OnUnitarySpectrum Y') (hn : 0 < n) (hj : idx j = n)
    (hf : Sheet V (idx j+1) f) (hB : Angular.ConstantFinite B) (y : Y'.V) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Ambient K n), Reduced (split K n g) → |level g| ≤ T →
      ∀ x : Row K m, ‖Angular.response B P b f y (C j x * grow h g)‖ ≤ M * decay g := by
  let Z := {g : Ambient K n // Reduced (split K n g) ∧ |level g| ≤ T} × Row K m
  obtain ⟨M,hM,hm⟩ := (slab_envelope h (fun z : Z ↦ z.1.val) Prod.snd hx hn hj
    (fun z ↦ z.1.property.1) (B:=T) (fun z ↦ z.1.property.2)).response hf hB P b y
  exact ⟨M,hM,fun g hg hl x ↦ hm (⟨g,hg,hl⟩,x)⟩

theorem level_decay (hx : OnUnitarySpectrum Y') (hj : idx j = n)
    (hf : Sheet V (idx j+1) f) (hB : Angular.ConstantFinite B) (y : Y'.V) (s T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Ambient K n), T ≤ level g →
      ‖Angular.response B P b f y (grow h g)‖ ≤ M * Real.exp (-s*level g) := by
  let Z := {g : Ambient K n // T ≤ level g}
  have ht : ∀ z : Z, T ≤ level (grow h z.val) := fun z ↦ by rw [grow_level];exact z.property
  obtain ⟨M,hM,hm⟩ := (level_envelope hx (j:=j) (Nat.lt_succ_self _) (b:=T)
    (fun (z : Z) i ↦ active h z.val i j (Or.inr hj.ge)) s ht).response hf hB P b y
  exact ⟨M,hM,fun g hg ↦ by simpa only [grow_level] using hm ⟨g,hg⟩⟩

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMRise
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

variable {p : Ix.{u} n} {j : Ix.{u} m} {T : Test K n} {w : ℝ → ℂ}
  {H : Ambient K n → ℂ} {f : Ambient K m → ℂ}

def Trim (T : Test K n) (p : Ix.{u} n) (H : Ambient K n → ℂ) :=
  ∀ g, H g ≠ 0 → T.eval (g.val p) = 1

lemma Trim.finite (ht : Trim T p H) (hp : idx p+1=n) (g : Ambient K n) :
    (Function.support (fun b : Face K n n ↦ H (repr hp b*g))).Finite := by
  have hs : Summable (fun b : Face K n n ↦ T.eval (move g (entire K ∘ b.val))) :=
    (T.rows_summable g).subtype _
  refine (eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually
    (eventually_ne_nhds zero_ne_one))).subset (fun b hb ↦ ?_)
  have he := ht _ (Function.mem_support.mp hb)
  rw [row_read hp] at he
  exact not_not.mpr he

lemma Trim.downward (ht : Trim T p H) {l : Ix.{u} n} (hl : idx l ≤ idx p) :
    Trim T p (down l H) := by
  intro g hg
  by_contra he
  have hz (x : Row K n) : H (C l x * g) = 0 := by
    by_contra hh
    apply he
    have hr (i : Ix.{u} n) : (C l x).val p i = (1 : Matrix _ _ _) p i := by
      rw [C,col_entry,if_neg,add_zero];omega
    have h1 : (C l x*g).val p = g.val p := by
      funext i
      rw [Units.val_mul,Matrix.mul_apply];simp only [hr,←Matrix.mul_apply,one_mul]
    rw [←h1];exact ht _ hh
  apply hg
  have hs (x : Row K n) : H (((datum K).segment l (idx l)).u x * g) = 0 := hz x
  simp only [down,Data.projectColumn,Data.Flow.apply,hs,zero_mul,Data.avg_const]

lemma Trim.terminal (ht : Trim T p H) (hp : idx p+1=n) (hi : 0 < i) (hn : i ≤ n) :
    Trim T p (Ascent.terminal i H) := by
  induction i using Nat.strong_induction_on generalizing H with
  | h i ih =>
    by_cases e : i = 1
    · subst i;rw [terminal_one];exact ht
    let l := Cell.last.{u} hi hn
    have he : idx l+1 = i := Cell.last_spec.{u} hi hn
    rw [←he,terminal_step (show 0 < idx l by omega)]
    exact ih _ (by omega) (ht.downward (by omega)) (by omega) (by omega)

lemma Trim.weight (ht : Trim T p H) (p' : Ambient K n → ℂ) (g : Ambient K n) :
    weighted (rowTest T p w) p' H g = w (level g) * pair p' H g := by
  by_cases he : H g = 0
  · simp [weighted,pair,he]
  rw [weighted,rowTest,ht g he,mul_one]

lemma Trim.energy (ht : Trim T p H) (g : Ambient K n) :
    weighted (rowTest T p w) H H g = w (level g) * pair H H g := ht.weight H g

lemma first_sum (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n)
    (hf : Stage (idx j+1) f) (ht : Trim T p (down j f ∘ grow h)) (w : ℝ → ℂ)
    (x : X.V) (a : Ambient K n) (g : Ambient K n) :
    (∑' z : Face K n n, weighted (rowTest T p w) (shifted x a) (down j f ∘ grow h) (repr hp z*g)) =
      w (level g) * shifted x a g * conj (f (grow h g)) := by
  have he := inversion h hj hp hf g (ht.finite hp g)
  have hr (z : Face K n n) : level (repr hp z*g) = level g := by
    rw [level_add,repr,level_rational,zero_add]
  simp only [ht.weight,hr,pair,shifted_row _ _ hp,Function.comp_apply,tsum_mul_left]
  rw [he,Complex.conj_tsum,mul_assoc]

lemma first_energy (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n)
    (hf : Stage (idx j+1) f) (ht : Trim T p (down j f ∘ grow h)) (w : ℝ → ℂ)
    (D : Cell K m) (g : Ambient K n) :
    (∑' z : Face K n n,
      ‖weighted (rowTest T p w) (down j f ∘ grow h) (down j f ∘ grow h) (repr hp z*g)‖ₑ) =
    ‖w (level g)‖ₑ * ∫⁻ x, ‖pair f f (C j x * grow h g)‖ₑ ∂D.ν := by
  have hr (z : Face K n n) : level (repr hp z*g) = level g := by
    rw [level_add,repr,level_rational,zero_add]
  simp only [ht.energy,hr,enorm_mul,ENNReal.tsum_mul_left]
  have hc : Continuous (fun x : Row K m ↦ f (C j x*grow h g)) :=
    hf.cont.comp ((col_cont _ _).mul continuous_const)
  exact congrArg (_ * ·) (enorm_sum (μ:=D.ν) (fun x ↦ f (C j x*grow h g))
    (fun z : Face K n n ↦ down j f (grow h (repr hp z*g)))
    (parseval h hj hp hf D g) (D.finite_integral (Complex.continuous_normSq.comp hc))).symm

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

variable {p : Ix.{u} n} {j : Ix.{u} m} {T : Test K n} {w : ℝ → ℂ}
    {f : Ambient K m → ℂ}

def SlabBound (h : n ≤ m) (j : Ix.{u} m) (f : Ambient K m → ℂ) :=
  ∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Ambient K n), Reduced (split K n g) → |level g| ≤ B →
    ∀ x : Row K m, ‖f (C j x * grow h g)‖ ≤ M * decay g

lemma energy_cap (h : n ≤ m) (j : Ix.{u} m) (D : Cell K m) {M : ℝ} (hM : 0 ≤ M)
    (g : Ambient K n) (hm : ∀ x : Row K m, ‖f (C j x*grow h g)‖ ≤ M * decay g) :
    (∫⁻ x, ‖pair f f (C j x*grow h g)‖ₑ ∂D.ν) ≤ ENNReal.ofReal (M^2 * decay g) := by
  have hd : 0 ≤ decay g := (Real.exp_pos _).le
  have he : decay g ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (logHeight_nonneg _))
  refine (lintegral_mono (g:=fun _ ↦ ENNReal.ofReal (M^2 * decay g)) ?_).trans_eq
    (by rw [lintegral_const,measure_univ,mul_one])
  intro x
  dsimp only
  rw [←ofReal_norm_eq_enorm,pair,norm_mul,RCLike.norm_conj]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ (M*decay g) * M := mul_le_mul (hm x) ((hm x).trans (mul_le_of_le_one_right hM he))
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma low_stage (h : n ≤ m) (hj : idx j = n) (hn : 0 < n)
    (hf : Stage (idx j+1) f) : Stage n (down j f ∘ grow h) := by
  have hh := hf.lower (j:=j) (by omega)
  rw [hj] at hh
  exact restrict_stage h le_rfl hh

theorem secondary_square (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n)
    (hf : Stage (idx j+1) f) (ht : Trim T p (down j f ∘ grow h)) (hw : Weight w)
    (hb : SlabBound h j f) (F : Cell K n) (U : Rankin.Stages.Window (F.J n)) :
    Square (rowTest T p w) (down j f ∘ grow h) (U.base (Periodic.haar K n)) := by
  let D := chart K n
  have hh := low_stage h hj (by omega) hf
  have hr := rowTest_fixed T hp hw
  apply (U.integrable_series (F.initial D) (F.G_rows hp) (F.law_G _).symmetric
    (hr.measurable hh hh) (hr.stationary hh hh F le_rfl)).mpr
  rw [F.base_initial]
  obtain ⟨A,C,hC,hc⟩ := hw.cap
  obtain ⟨M,hM,hm⟩ := hb A
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (D.rapid.const_mul (C * M^2)).hasFiniteIntegral
  filter_upwards [ae_restrict_mem D.measurable] with g hg
  rw [first_energy h hj hp hf ht w (fund K m)]
  by_cases he : w (level g) = 0
  · rw [he,enorm_zero,zero_mul];exact bot_le
  obtain ⟨hg',he'⟩ := hc _ he
  have hd : 0 ≤ decay g := (Real.exp_pos _).le
  rw [Real.enorm_of_nonneg (by positivity : 0 ≤ C*M^2 * decay g),mul_assoc,ENNReal.ofReal_mul hC]
  exact mul_le_mul' ((ofReal_norm_eq_enorm _).symm.trans_le (ENNReal.ofReal_le_ofReal he'))
    (energy_cap h j _ hM g (hm g (D.reduced g hg) hg'))

theorem cross (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n)
    (hf : Stage (idx j+1) f) (ht : Trim T p (down j f ∘ grow h)) (hw : Weight w)
    (hb : SlabBound h j f) (hx : OnUnitarySpectrum X) (x : X.V) (a : Ambient K n)
    (F : Cell K n) (D : Chart K n) (U : Rankin.Stages.Window (F.J n)) :
    (∫ g, w (level g) * shifted x a g * conj (f (grow h g)) ∂D.μ) =
      ∫ g, weighted (rowTest T p w) (shifted x a) (down j f ∘ grow h) g ∂U.base (Periodic.haar K n) := by
  have hh := low_stage h hj X.positive hf
  have hr := rowTest_fixed T hp hw
  have hx' := shifted_stage x a
  have he := U.series (μ:=Periodic.haar K n) (F.initial D) (F.G_rows hp) (F.law_G _).symmetric
    (hr.measurable hx' hh) (hr.stationary hx' hh F le_rfl)
    (Square.cross hr hx' hh (F.first_square T hp hw hx x a U) (secondary_square h hj hp hf ht hw hb F U))
  simp only [F.base_initial,first_sum h hj hp hf ht] at he
  exact he

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

variable {p : Ix.{u} n} {j : Ix.{u} m} {T : Test K n} {w : ℝ → ℂ}
    {f : Ambient K m → ℂ}

lemma local_auto (h : n ≤ m) (hj : idx j = n)
    (hf : Stage (idx j+1) f) : Auto (Gamma K n) (f ∘ grow h) := by
  intro a g
  obtain ⟨P,hP⟩ := a.property
  change diagonalEmbedding K n P = a.val at hP
  have he : Data.Mirabolic (idx j+1) (grow h P) :=
    ⟨(active _ _).weaken (by omega),fun i k hi ↦ active _ _ _ _ (Or.inl (by omega))⟩
  rw [Function.comp_apply,Function.comp_apply,←hP,map_mul,grow_embedding]
  exact hf.stable _ he _

def bare (h : n ≤ m) (w : ℝ → ℂ) (x : X.V) (a : Ambient K n) (H : Ambient K m → ℂ)
    (g : Ambient K n) := w (level g) * wh x (g*a) * conj (H (grow h g))

lemma drift (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n)
    (hf : Stage (idx j+1) f) (ht : Trim T p (down j f ∘ grow h)) (hw : Weight w)
    (hb : SlabBound h j f) (hx : OnUnitarySpectrum X) (x : X.V) (a : Ambient K n)
    (F : Cell K n) (D : Chart K n) (U : Rankin.Stages.Window (F.J 1)) :
    Integrable (bare h w x a (terminal (idx j+1) f)) (U.base (Periodic.haar K n)) ∧
    (∫ g, w (level g) * shifted x a g * conj (f (grow h g)) ∂D.μ) =
      ∫ g, bare h w x a (terminal (idx j+1) f) g ∂U.base (Periodic.haar K n) := by
  let V := F.cutJ n X.positive le_rfl
  let H := down j f ∘ grow h
  have hh := low_stage h hj X.positive hf
  have hr := rowTest_fixed T hp hw
  have hx' := shifted_stage x a
  obtain ⟨hi,hk,he⟩ := F.descend X.positive le_rfl hr hx' hh V U
    (F.first_square T hp hw hx x a V) (secondary_square h hj hp hf ht hw hb F V)
  have ht' : Trim T p (terminal n H) := ht.terminal hp X.positive le_rfl
  have hlt : terminal n H = terminal (idx j+1) f ∘ grow h := by
    have hn := X.positive
    have hj' : 0 < idx j := by omega
    rw [terminal_step hj',hj]
    have ha := hf.lower (j:=j) hj'
    rw [hj] at ha
    exact restrict_terminal h hn le_rfl ha
  have h1 : weighted (rowTest T p w) (terminal n (shifted x a)) (terminal n H) =
      bare h w x a (terminal (idx j+1) f) := by
    funext g
    rw [ht'.weight,←raw_eq,hlt]
    simp only [bare,pair,raw,Function.comp_apply,mul_assoc]
  rw [←h1,cross h hj hp hf ht hw hb hx x a F D V,he]
  exact ⟨Square.cross hr (hx'.terminal_stage X.positive le_rfl)
    (hh.terminal_stage X.positive le_rfl) hi hk,rfl⟩

def incline (w : ℝ → ℂ) (s t r : ℝ) := w (r-t) * (Real.exp (s*r) : ℂ)

lemma incline_weight (hw : Weight w) (s t : ℝ) : Weight (incline w s t) := by
  have h1 : Weight (fun r ↦ w (r-t)) := by simpa only [sub_eq_add_neg] using hw.translate (-t)
  exact ⟨h1.1.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))),h1.2.mul_right⟩

def Altitude (h : n ≤ m) (f : Ambient K m → ℂ) (s : ℝ) :=
  ∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ g : Ambient K n, T ≤ level g →
    ‖f (grow h g)‖ ≤ M * Real.exp (-s*level g)

lemma drift_bound (h : n ≤ m) (hj : idx j = n) (hf : Stage (idx j+1) f)
    (hw : Weight w) {s : ℝ} (hs : Altitude h f s) (hx : OnUnitarySpectrum X) (x : X.V)
    {a : Ambient K n} (ha : level a = 0) (D : Chart K n) :
    Oscillatory (fun t ↦ ∫ g, incline w s t (level g) * shifted x a g * conj (f (grow h g)) ∂D.μ)
      0 (fun _ ↦ 1) := by
  let H := fun g : Ambient K n ↦ (Real.exp (s*level g):ℂ) * conj (f (grow h (g*a⁻¹)))
  have hH : Auto (Gamma K n) H := by
    intro k g
    unfold H
    rw [level_auto,mul_assoc]
    exact congrArg (fun z : ℂ ↦ _ * conj z) (local_auto h hj hf k (g*a⁻¹))
  have hc : Continuous H :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul level_cont))).mul
      (Complex.continuous_conj.comp (hf.cont.comp ((continuous_grow h).comp
        (continuous_id.mul continuous_const))))
  have he : ∀ A : ℝ, ∃ M : ℝ, ∀ g, A ≤ level g → ‖H g‖ ≤ M := by
    intro A
    obtain ⟨M,hM,hm⟩ := hs A
    refine ⟨M,fun g hg ↦ ?_⟩
    have he : level (g*a⁻¹) = level g := by
      rw [level_add]
      have hq : level a⁻¹ = 0 := by
        have ht := level_add a a⁻¹
        rw [mul_inv_cancel,level_one,ha,zero_add] at ht;exact ht.symm
      rw [hq];ring
    have hh := hm (g*a⁻¹) (by rwa [he])
    rw [he,neg_mul,Real.exp_neg] at hh
    unfold H
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,RCLike.norm_conj]
    refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one]
  have H0 := mixed_law D hw hx x hc hH he
  have eq (t : ℝ) : (∫ g, mixed w x H t g ∂D.μ) =
      ∫ g, incline w s t (level g) * shifted x a g * conj (f (grow h g)) ∂D.μ := by
    rw [←D.toDomain.int_shift (mixed_auto w x hH t) a]
    apply integral_congr_ae
    filter_upwards with g
    simp only [mixed,moment,incline,H,shifted,level_add,ha,add_zero,mul_inv_cancel_right]
    ring
  simp only [eq] at H0
  exact H0

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {r : ℕ} {Y' : ClassicalSpace K m}
    {p : Ix.{u} n} {j : Ix.{u} m} {B : Fin r → Angular.Arc K m V}
    (P : Fin r → Angular.Window V) (b : Ambient K m)
    {f : Y'.V → Ambient K m → ℂ} {w : ℝ → ℂ} {a : Ambient K n}

def CutAt (h : n ≤ m) (j : Ix.{u} m) (p : Ix.{u} n) (f : Ambient K m → ℂ) :=
  ∃ T : Test K n, Trim T p (down j f ∘ grow h)

theorem mixed_integral (h : n ≤ m) (hj : idx j = n) (hp : idx p+1=n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y') (hf : Sheet V (idx j+1) f)
    (hB : Angular.ConstantFinite B) (hw : Weight w) (s : ℝ) (ha : level a = 0)
    (x : X.V) (y : Y'.V) (ht : CutAt h j p (Angular.response B P b f y))
    (F : Cell K n) (U : Rankin.Stages.Window (F.Q 1)) :
    (∀ t : ℝ, Integrable (bare h (incline w s t) x a (Angular.response B P b wh y))
      (U.base (Periodic.haar K n))) ∧
    Oscillatory (fun t ↦ ∫ g, bare h (incline w s t) x a (Angular.response B P b wh y) g
      ∂U.base (Periodic.haar K n)) 0 (fun _ ↦ 1) := by
  obtain ⟨T,hT⟩ := ht
  have hr := hf.start_stage B P b y
  have hi := slab_decay h P b hy X.positive hj hf hB y
  have hv := level_decay h P b hy hj hf hB y s
  have he (t : ℝ) := drift h hj hp hr hT (incline_weight hw s t) hi hx x a F (chart K n)
  rw [F.J_final] at he; simp only [hf.final B P b (Nat.succ_pos _) (show idx j+1 ≤ m from j.down.isLt) y] at he
  refine ⟨fun t ↦ (he t U).1,?_⟩
  have hh := drift_bound h hj hr hw hv hx x ha (chart K n)
  exact (show (fun t ↦ ∫ g, incline w s t (level g) * shifted x a g *
      conj (Angular.response B P b f y (grow h g)) ∂(chart K n).μ) =
      (fun t ↦ ∫ g, bare h (incline w s t) x a (Angular.response B P b wh y) g
      ∂U.base (Periodic.haar K n)) from funext (fun t ↦ (he t U).2)) ▸ hh

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMStill
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

open CyclicForms CyclicForms.Journal CyclicForms.Journal.PrimeEval.Terminal
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {r : ℕ}
    {B : Fin r → Angular.Arc K n V} {f : X.V → Ambient K n → ℂ}

lemma fixed_run (hB : Angular.ConstantFinite B) (b : Ambient K n) (t u : Fin r → V) :
    (split K n (Angular.run B b t u)).2 = (split K n b).2 := by
  suffices he : ∀ d, (split K n (Angular.chain B b t u d)).2 = (split K n b).2 from he r
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    by_cases hd : d < r
    · simp only [Angular.chain,dif_pos hd,Angular.Arc.atPoint,map_mul,Prod.snd_mul,ih,
        (hB _ _).1,Angular.split_arch,one_mul]
    simpa only [Angular.chain,dif_neg hd] using ih

lemma fin_shift (a : Ambient K n) (k : FiniteGL K n) :
    finitePart K n k * a = a * finitePart K n ((split K n a).2⁻¹*k*(split K n a).2) := by
  apply (split K n).injective
  simp only [map_mul,split_finite]
  exact Prod.ext (by simp) (by simp [←mul_assoc])

lemma small_fix (y : X.V) : ∀ᶠ k : FiniteGL K n in 𝓝 1, (functions X).action k y = y := by
  obtain ⟨L,hL⟩ := X.smooth y
  let M := meet L (FiniteLevel.standard K n)
  have hi : M.product ≤ FiniteLevel.Basics K n := fun _ h ↦ (mem_meet h).2
  filter_upwards [(product_topology M hi).1.mem_nhds M.product.one_mem] with k hk
  exact hL _ (mem_meet hk).1

lemma sheet_fixed (P : Fin r → Angular.Window V) (b : Ambient K n)
    (hB : Angular.ConstantFinite B) (hf : Sheet V i f) (y : X.V) :
    ∀ᶠ k : FiniteGL K n in 𝓝 1, ∀ g, Angular.response B P b f y (g*finitePart K n k) =
      Angular.response B P b f y g := by
  let z := (split K n b).2
  have hc : Continuous (fun k : FiniteGL K n ↦ z⁻¹*k*z) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have ht : Tendsto (fun k : FiniteGL K n ↦ z⁻¹*k*z) (𝓝 1) (𝓝 1) := by simpa using hc.tendsto 1
  filter_upwards [ht.eventually (small_fix y)] with k hk g
  apply Angular.response_right
  intro t u
  rw [mul_assoc,fin_shift,fixed_run hB,←mul_assoc,←hf.finite]
  exact congrArg (fun w ↦ f w _) hk

def Still (j : Ix.{u} n) (H : Ambient K n → ℂ) :=
  ∀ᶠ z : Ultr K n in 𝓝 0, ∀ g, H (g*finitePart K n (C j z)) = H g

theorem still (j : Ix.{u} n) (P : Fin r → Angular.Window V) (b : Ambient K n)
    (hB : Angular.ConstantFinite B) (hf : Sheet V i f) (y : X.V) :
    Still j (Angular.response B P b f y) := by
  have hc : Continuous (fun x : Ultr K n ↦ C j x) := col_cont _ _
  have h0 : C j (0 : Ultr K n) = 1 := by
    apply Units.ext;apply Matrix.ext;intro a b;simp [C,col_entry]
  have ht := hc.tendsto 0
  rw [h0] at ht
  exact ht.eventually (sheet_fixed P b hB hf y)

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

open CyclicForms.Journal.PrimeEval.Terminal
variable {p j : Ix.{u} m} {H : Ambient K m → ℂ}

lemma same_left {i : ℕ} {a b : Ambient K m}
    (ha : Agree i (split K m a).1 (split K m b).1)
    (hb : Agree i (split K m a).2 (split K m b).2) : Agree i a b :=
  fun x y hy ↦ Prod.ext (ha x y hy) (hb x y hy)

lemma same_C (j : Ix.{u} m) (x : Ix.{u} m → R) : Agree (idx j) (C j x) 1 := by
  intro a b hb
  have he : b ≠ j := by intro e;subst b;omega
  simp [C,col_entry,he]

lemma psi_fixed (h : n ≤ m) (hj : idx j = n) (hp : idx p+1 = idx j)
    (hf : Stage (idx j) H) (hu : Still j H) (g : Ambient K n) (hg : H (grow h g) ≠ 0) :
    ∀ᶠ z : Ultr K m in 𝓝 0, finitePhase (((split K m (grow h g)).2.val *ᵥ z) p) = 1 := by
  filter_upwards [hu] with z hz
  let q := (split K m (grow h g)).2
  let r := C j (q.val *ᵥ z)
  have hq : Active (idx j) q := by
    unfold q;rw [grow_split,hj];exact active _ _
  have he : grow h g * finitePart K m (C j z) = finitePart K m r * grow h g := by
    apply (split K m).injective
    rw [map_mul,map_mul,split_finite,split_finite]
    exact Prod.ext (by simp) (C_exchange _ hq _)
  have ha : Agree (idx j) (finitePart K m r) 1 := by
    apply same_left
    · rw [split_finite,map_one];exact fun _ _ _ ↦ rfl
    rw [split_finite,map_one];exact same_C _ _
  have hs := hz (grow h g)
  rw [he,hf.phase (u:=finitePart K m r) (finite_upper (upper_col _ _ _)) ha,finite_phase,
    show simpleSum r = _ from Shrink.signal_C hp _] at hs
  exact (mul_right_cancel₀ hg (hs.trans (one_mul _).symm))

open Angular
open scoped RealInnerProductSpace

lemma modulated (h : n ≤ m) (hj : idx j = n) (hp : idx p+1 = idx j)
    (hf : Stage (idx j) H) (g : Ambient K n) (t : Variables K m) (a : Ambient K m) :
    H (grow h g * (shearAt j t * a)) =
    modulate (Angular.frame K m ((split K m (grow h g)).1.val p)) t * H (grow h g*a) := by
  let q := (split K m (grow h g)).1
  let r := C j (q.val *ᵥ -frequency K m t)
  have hq : Active (idx j) q := by
    unfold q;rw [grow_split,hj];exact active _ _
  have he : grow h g * shearAt j t = archPart K m r * grow h g := by
    apply (split K m).injective
    rw [shearAt,map_mul,map_mul,split_arch,split_arch]
    exact Prod.ext (C_exchange _ hq _) (by simp)
  have ha : Agree (idx j) (archPart K m r) 1 := by
    apply same_left
    · rw [split_arch,map_one];exact same_C _ _
    rw [split_arch,map_one];exact fun _ _ _ ↦ rfl
  have hw : (datum K).phase (archPart K m r) = modulate (Angular.frame K m (q.val p)) t := by
    rw [arch_phase,show simpleSum r = _ from Shrink.signal_C hp _,trace_wave,
      Matrix.mulVec_neg,Pi.neg_apply,map_neg (traceR (K:=K)),neg_neg,Matrix.mulVec,dotProduct,frequency_pair]
    unfold modulate
    rw [real_inner_comm]
  rw [←mul_assoc,he,mul_assoc,hf.phase (u:=archPart K m r) (arch_upper (upper_col _ _ _)) ha,hw]

variable {f : Y.V → Ambient K n → ℂ}

lemma tight_arch {Y' : ClassicalSpace K m} (h : n ≤ m) (hj : idx j = n) (hp : idx p+1 = idx j)
    {F : Y'.V → Ambient K m → ℂ} (hf : Sheet (Variables K m) (idx j) F)
    {r : ℕ} {B : Fin (r+1) → Track K m} (P : Fin (r+1) → Film K m) (b : Ambient K m)
    (hB : ∃ R, B (Fin.last r) = innerArc j R) (y : Y'.V) :
    ∃ D : Set (Arch K m), IsCompact D ∧ ∀ g : Ambient K n,
      response B P b F y (grow h g) ≠ 0 → (split K m (grow h g)).1.val p ∈ D := by
  obtain ⟨R,hr⟩ := hB
  let W := P (Fin.last r)
  refine ⟨_,W.compact.image (Angular.frame K m).symm.continuous,fun g hg ↦ ?_⟩
  let u := (split K m (grow h g)).1.val p
  have he : Signal (B (Fin.last r)) F y (grow h g) 0 (Angular.frame K m u) := by
    rw [hr]
    intro t c
    have hm : modulate 0 t = 1 := by simp [modulate]
    rw [hm,one_mul]
    exact modulated h hj hp (hf.stage y) g t c
  rw [hf.toCarrier.invert_raw _ _ _ _ _ _ he] at hg
  exact ⟨_,subset_tsupport _ (left_ne_zero_of_mul hg),(Angular.frame K m).symm_apply_apply _⟩

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

open CyclicForms.Journal.PrimeEval CyclicForms.Journal.PrimeEval.Terminal PlaceRing
variable {j p : Ix.{u} m} {H : Ambient K m → ℂ}

lemma column_small (hs : Still j H) :
    ∃ δ : (FiniteRing K)ˣ, ∀ i : Ix.{u} m, ∀ t ∈ Spectrum.O K, ∀ a,
      H (a * finitePart K m (C j (Pi.single i (δ.val*t)))) = H a := by
  obtain ⟨U,hu,he⟩ := Filter.Eventually.exists_mem hs
  obtain ⟨W,hw,ho,h0⟩ := mem_nhds_iff.mp hu
  have hl (i : Ix.{u} m) : ∀ᶠ x : FiniteRing K in 𝓝 0, ∀ t ∈ Spectrum.O K,
      Pi.single i (x*t) ∈ W := by
    let f := fun z : FiniteRing K × FiniteRing K ↦ (Pi.single i (z.1*z.2) : Ultr K m)
    have hc : Continuous f := (continuous_single i).comp (continuous_fst.mul continuous_snd)
    have hm : ({0} : Set (FiniteRing K)) ×ˢ ↑(Spectrum.O K) ⊆ f ⁻¹' W := by
      rintro ⟨a,t⟩ ⟨ha,_⟩
      change a=0 at ha
      subst a
      simpa [f] using h0
    obtain ⟨A,D,hA,_,ha,hd,h⟩ := generalized_tube_lemma isCompact_singleton (compact_int K)
      (ho.preimage hc) hm
    filter_upwards [hA.mem_nhds (ha (Set.mem_singleton _))] with x hx t ht
    exact h (show (x,t) ∈ A ×ˢ D from ⟨hx,hd ht⟩)
  obtain ⟨d,hd,ht⟩ := tiny (K:=K) (U:={x | ∀ i : Ix.{u} m, ∀ t ∈ Spectrum.O K,
    Pi.single i (x*t) ∈ W}) (Filter.eventually_all.mpr hl)
  exact ⟨Units.map (adele K).toMonoidHom (Units.mk0 d hd),
    fun i t ht' ↦ he _ (hw (ht i t ht'))⟩

lemma conductor_test (K : Type u) [Field K] [NumberField K] :
    ∃ r : (FiniteRing K)ˣ, ∀ q : FiniteRing K,
      (∀ t ∈ Spectrum.O K, finitePhase (q*t) = 1) → q*r.val ∈ Spectrum.O K := by
  obtain ⟨s,c,hc,hs⟩ := conductor_family K
  obtain ⟨r,hr⟩ := Shrink.idele s.finite_toSet c
  have hk (v : Place K) : atPlace v r.val = (c v).val⁻¹ := by
    rw [hr]
    split
    · rfl
    next h => rw [hs _ h,Units.val_one,inv_one]
  refine ⟨r,fun q hq v ↦ ?_⟩
  apply (Shrink.wave_test (hc v) _).mp
  intro b
  have hb : spike v b.val ∈ Spectrum.O K := by
    intro w
    rcases eq_or_ne w v with rfl|e
    · rw [spike_here];exact b.property
    rw [spike_away e];exact (panel w).O.zero_mem
  have he : spike v ((c v).val * (atPlace v (q * r.val) * b.val)) = q*spike v b.val := by
    apply determine
    intro w;rw [map_mul (atPlace w) q (spike _ _)]
    rcases eq_or_ne w v with rfl|e
    · rw [spike_here,spike_here,map_mul,hk]
      field_simp
    rw [spike_away e,spike_away e,mul_zero]
  rw [Shrink.wave,he]
  exact ULift.ext _ _ (hq _ hb)

theorem finite_cap (h : n ≤ m) (hj : idx j = n) (hp : idx p+1 = idx j)
    (hf : Stage (idx j) H) (hu : Still j H) :
    ∃ κ : (FiniteRing K)ˣ, ∀ g : Ambient K n, H (grow h g) ≠ 0 →
      ∀ i, (split K m (grow h g)).2.val p i * κ.val ∈ Spectrum.O K := by
  obtain ⟨δ,hδ⟩ := column_small hu
  obtain ⟨r,hr⟩ := conductor_test K
  refine ⟨δ*r,fun g hg i ↦ ?_⟩
  rw [Units.val_mul,←mul_assoc]
  apply hr
  intro t ht
  let z : Ultr K m := Pi.single i (δ.val*t)
  let q := (split K m (grow h g)).2
  let a := C j (q.val *ᵥ z)
  have hq : Active (idx j) q := by
    unfold q;rw [grow_split,hj];exact active _ _
  have he : grow h g * finitePart K m (C j z) = finitePart K m a * grow h g := by
    apply (split K m).injective
    rw [map_mul,map_mul,split_finite,split_finite]
    exact Prod.ext (by simp) (C_exchange _ hq _)
  have ha : Agree (idx j) (finitePart K m a) 1 := by
    apply same_left
    · rw [split_finite,map_one];exact fun _ _ _ ↦ rfl
    rw [split_finite,map_one];exact same_C _ _
  have hs : H (grow h g*finitePart K m (C j z)) = H (grow h g) := hδ i _ ht _
  rw [he,hf.phase (u:=finitePart K m a) (finite_upper (upper_col _ _ _)) ha,finite_phase,
    show simpleSum a = _ from Shrink.signal_C hp _] at hs
  have hw : finitePhase ((q.val *ᵥ z) p) = 1 := mul_right_cancel₀ hg (hs.trans (one_mul _).symm)
  rw [Matrix.mulVec,show z = Pi.single i (δ.val*t) from rfl,dotProduct_single,←mul_assoc] at hw
  exact hw

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

open CyclicForms.Journal.PrimeEval.Terminal
variable {j : Ix.{u} m} {p : Ix.{u} n} {H : Ambient K m → ℂ}

lemma make_trim (h : n ≤ m) (p : Ix.{u} n) (κ : (FiniteRing K)ˣ)
    {D : Set (Arch K m)} (hD : IsCompact D)
    (ha : ∀ g : Ambient K n, H (grow h g) ≠ 0 → (split K m (grow h g)).1.val (put h p) ∈ D)
    (hf : ∀ g : Ambient K n, H (grow h g) ≠ 0 → ∀ i,
      (split K m (grow h g)).2.val (put h p) i * κ.val ∈ O K) :
    ∃ T : Test K n, Trim T p (H ∘ grow h) := by
  let R := Angular.frame K n
  let F (z : Arch K m) := R (z ∘ put h)
  have hF : Continuous F := R.continuous.comp (continuous_pi fun i ↦ continuous_apply (put h i))
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn hF.continuousOn
  let U : ContDiffBump (0 : Angular.Variables K n) :=
    ⟨max B 1,max B 1 + 1,lt_max_of_lt_right one_pos,lt_add_one _⟩
  let φ := Complex.ofRealCLM ∘ U ∘ R
  have hφ : ContDiff ℝ ∞ φ :=
    Complex.ofRealCLM.contDiff.comp (U.contDiff.comp (ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Arch K n) (F:=Angular.Variables K n) R.toContinuousLinearMap))
  have hφ' : HasCompactSupport φ :=
    (U.hasCompactSupport.comp_homeomorph R.toHomeomorph).comp_left (map_zero _)
  let z := Shrink.rowOne (FiniteRing K) p
  let ψ := fun a ↦ Shrink.slit p κ (a+z)
  have hψ : Continuous ψ := (Shrink.slit_cont p κ).comp (continuous_id.add continuous_const)
  have hψ' : HasCompactSupport ψ :=
    (Shrink.slit_compact p κ).comp_homeomorph (Homeomorph.addRight z)
  have he : ∀ᶠ y : Ultr K n in 𝓝 0, ∀ x, ψ (x+y) = ψ x := by
    filter_upwards [Shrink.slit_stable p κ] with y hy x
    unfold ψ;rw [add_right_comm,hy]
  refine ⟨⟨φ,ψ,hφ,hψ,he,hφ',hψ'⟩,fun g hg ↦ ?_⟩
  let a := (split K m (grow h g)).1.val (put h p)
  have ht : F a = R (arch (g.val p)) := by
    apply congrArg R
    funext i
    unfold a
    rw [Function.comp_apply,grow_split]
    exact inside h _ _ _
  have hu := (hB a (ha g hg)).trans (le_max_left _ (1:ℝ))
  rw [ht] at hu
  have hv : U (R (arch (g.val p))) = 1 :=
    U.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right];exact hu)
  change (U (R (arch (g.val p))) : ℂ) * ψ (ultr (g.val p)) = 1
  rw [hv,Complex.ofReal_one,one_mul]
  apply if_pos
  intro i
  have hh := hf g hg (put h i)
  rw [grow_split] at hh
  change (grow h (split K n g).2).val (put h p) (put h i) * κ.val ∈ O K at hh
  rw [inside] at hh
  rw [Pi.add_apply,show z i = Shrink.rowOne _ p i from rfl,add_sub_cancel_right,mul_comm]
  exact hh

open Angular
variable {Y' : ClassicalSpace K m} {r : ℕ} {B : Fin (r+1) → Track K m}
    {f : Y'.V → Ambient K m → ℂ}

theorem sheet_cut (h : n ≤ m) (hj : idx j = n) (hp : idx p+1 = n)
    (hf : Sheet (Variables K m) (idx j+1) f) (hB : Angular.ConstantFinite B)
    (hR : ∃ R, B (Fin.last r) = innerArc j R) (P : Fin (r+1) → Film K m) (b : Ambient K m)
    (y : Y'.V) : CutAt h j p (response B P b f y) := by
  have hq : idx (put h p)+1 = idx j := hp.trans hj.symm
  have hd := hf.downward (j:=j) (by omega)
  obtain ⟨D,hD,ha⟩ := tight_arch h hj hq hd P b hR y
  obtain ⟨κ,hκ⟩ := finite_cap h hj hq (hd.start_stage B P b y) (still j P b hB hd y)
  unfold CutAt
  rw [hf.down_response B P b y]
  exact make_trim h p κ hD ha hκ

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end
