import CoreBatch19138
import CoreBatch10057
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import CoreBatch10918
import CoreBatch10183
import CoreBatch10394
import CoreBatch10293
import CoreBatch10464
import CoreBatch10560
import CoreBatch10568
import CoreBatch10309
import CoreBatch10929


-- RedIGLower
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Pivot
variable {F : TestSpace.{u} r n →ₗ[ℂ] ℂ × ℂ}

def Realized (F : TestSpace.{u} r n →ₗ[ℂ] ℂ × ℂ) (X : CMats.{u} n) : Prop :=
  ∃ g : group.{u} r n, Tests.Cone.Line F g ∧ mat g = X

variable [MeasurableSpace (group.{u} r n)] [BorelSpace (group.{u} r n)]
    {μ : Measure (group.{u} r n)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

lemma Realized.mul {X Y : CMats.{u} n} (hx : Realized F X) (hy : Realized F Y) :
    Realized F (X*Y) := by
  obtain ⟨g,hg,rfl⟩ := hx
  obtain ⟨k,hk,rfl⟩ := hy
  exact ⟨g*k,hg.mul hk,rfl⟩

lemma Realized.one (F : TestSpace.{u} r n →ₗ[ℂ] ℂ × ℂ) :
    Realized F 1 := ⟨1,Tests.Cone.Line.one F,rfl⟩

lemma Realized.line {g : group.{u} r n} (h : Realized F (mat g)) :
    Tests.Cone.Line F g := by
  obtain ⟨k,hk,e⟩ := h
  exact mat_inj e ▸ hk

lemma legal_split {z : ℂ} (hz : Legal r z) (hn : z ≠ 0) :
    ∃ b : Bool, ∃ s t : ℝ, (bit b:ℂ) * Complex.exp ((s:ℂ) * phase r false) *
      Complex.exp ((t:ℂ) * phase r true) = z := by
  cases r
  · refine ⟨false,(Complex.log z).re,(Complex.log z).im,?_⟩
    rw [show (bit false:ℂ) = 1 from by simp [bit],one_mul,← Complex.exp_add,
      separate (r:=false) (z:=Complex.log z) (by simp [Legal]),Complex.exp_log hn]
  have he : (z.re:ℂ) = z := by simpa [phase] using separate hz
  have h₀ : z.re ≠ 0 := by
    intro h
    apply hn
    rw [← he,h,Complex.ofReal_zero]
  rcases lt_or_gt_of_ne h₀ with h|h
  · refine ⟨true,Real.log (-z.re),0,?_⟩
    rw [show phase true false = 1 from rfl,mul_one,← Complex.ofReal_exp,Real.exp_log (neg_pos.mpr h)]
    simpa [bit] using he
  exact ⟨false,Real.log z.re,0,by
    simpa [bit,phase,← Complex.ofReal_exp,Real.exp_log h] using he⟩

lemma EigenPair.elementary (h : EigenPair μ F) {a b : Ix.{u} n} (hab : b < a)
    {z : ℂ} (hz : Legal r z) : Realized F (transvection a b z) := by
  have he (d : Bool) (t : ℝ) : Realized F (transvection a b ((t:ℂ) * phase r d)) := by
    refine ⟨axis r (a,b,d) t,?_,axis_off r (a,b,d) hab.ne' t⟩
    obtain ⟨j,s,e⟩ := lower_axis r (a,b,d) hab t
    rw [e]
    exact ⟨1,fun p => by rw [h.lower,one_smul]⟩
  have hv := (he false z.re).mul (he true z.im)
  rwa [transvection_mul_transvection_same _ _ hab.ne',separate hz] at hv

lemma EigenPair.slot_diagonal (h : EigenPair μ F) (a : Ix.{u} n)
    {z : ℂ} (hz : Legal r z) (hn : z ≠ 0) :
    Realized F (diagonal fun j => if a = j then z else 1) := by
  obtain ⟨b,s,t,he⟩ := legal_split hz hn
  let ε : Signs.{u} n := fun i => if a = i then b else false
  have hs : Realized F (diagonal fun i => (bit (ε i):ℂ)) :=
    ⟨_,h.sign ε,sign_val r ε⟩
  have hd (d : Bool) (u : ℝ) :
      Realized F (diagonal fun j => Complex.exp ((u:ℂ) * slot a (phase r d) j)) :=
    ⟨_,h.diag (a,d) u,diagAxis_val r (a,d) u⟩
  have hv := (hs.mul (hd false s)).mul (hd true t)
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal] at hv
  convert hv using 2
  funext i
  by_cases e : a = i
  · simpa [slot,ε,e] using he.symm
  simp [slot,ε,e,bit]

lemma EigenPair.diagonal (h : EigenPair μ F) (d : Ix.{u} n → ℂ)
    (hd : ∀ a, Legal r (d a)) (hn : ∀ a, d a ≠ 0) : Realized F (Matrix.diagonal d) := by
  have hpart (S : Finset (Ix.{u} n)) :
      Realized F (Matrix.diagonal (fun j => if j ∈ S then d j else 1)) := by
    induction S using Finset.induction_on with
    | empty => simpa using Realized.one F
    | @insert j S hj ih =>
      have he := (h.slot_diagonal j (hd j) (hn j)).mul ih
      rw [diagonal_mul_diagonal] at he
      convert he using 2
      funext a
      by_cases ha : a = j
      · subst a; simp [hj]
      simp [ha,Ne.symm ha]
  simpa using hpart Finset.univ

lemma EigenPair.lowerLine (h : EigenPair μ F) (g : group.{u} r n) (hg : Lower (mat g)) :
    Tests.Cone.Line F g := by
  suffices hs : ∀ k : ℕ, ∀ y : group.{u} r n, (below (mat y)).card ≤ k →
      Lower (mat y) → Realized F (mat y) from (hs _ g le_rfl hg).line
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y hy hlow
    have hd : (mat y).det ≠ 0 := (GeneralLinearGroup.det y.val).ne_zero
    by_cases hn : (below (mat y)).Nonempty
    · obtain ⟨i,j,hij,he⟩ := lower_clean hlow hd hn
      let z : ℂ := mat y i j / mat y j j
      have hz : Legal r z := (legal_entry y i j).div (legal_entry y j j)
      have hz' : Legal r (-z) := fun e => by rw [map_neg,hz e]
      obtain ⟨a,_,ha⟩ := h.elementary hij hz'
      have e : (below (mat (a*y))).card < k := by
        rw [mat_mul,ha]
        exact lt_of_lt_of_le he hy
      have hl : Lower (mat (a*y)) := by
        rw [mat_mul,ha]
        exact (lower_shear hij _).mul hlow
      have hr := (h.elementary hij hz).mul (ih _ e (a*y) le_rfl hl)
      rwa [mat_mul,ha,← mul_assoc,transvection_mul_transvection_same _ _ hij.ne',
        add_neg_cancel,transvection_zero,one_mul] at hr
    rw [lower_empty hlow hn]
    exact h.diagonal _ (fun i => legal_entry y i i) (hlow.diag_ne hd)


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIGWhittaker
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}
    [MeasurableSpace (group.{u} r n)] [BorelSpace (group.{u} r n)]
    {μ : Measure (group.{u} r n)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {F : TestSpace.{u} r n →ₗ[ℂ] ℂ × ℂ}

lemma EigenPair.orbit_line (h : EigenPair μ F) : Orbit.EigenLine (orbit r n) F := by
  intro x hx
  obtain ⟨a,ha⟩ := h.lowerLine (B x)⁻¹ (lower_inv (lower_B hx))
  have hu : RealOrComplex.upper (N x) := ⟨fun _ _ e => (unip_N hx).entry e,(unip_N hx).2⟩
  refine ⟨RealOrComplex.character (N x) * a,fun p => ?_⟩
  change F (left (chart r n) (N x)⁻¹ (right (chart r n) (B x)⁻¹ p)) = _
  rw [h.upper _ hu,ha,smul_smul]

theorem open_cell : OpenCellTheorem.{u} := by
  intro r m _ _ _ μ _ _ F h p q hp hq
  letI := FiniteDimensional.proper ℝ (Ambient.{u} m)
  letI := (view_closed.{u} r m).locallyCompactSpace
  exact Orbit.Cell.rank (μ:=μ) (D:=directions r m) h.orbit_line h.order p q hp hq

end MatrixTests
end RealOrComplex

/-- Multiplicity one for pairs of bounded smooth models over the two archimedean fields. -/
theorem archimedean_models : StandardModels.{u} :=
  RealOrComplex.MatrixTests.models_of_open RealOrComplex.MatrixTests.open_cell

/-- Single-place Whittaker uniqueness for admissible local modules. -/
theorem archimedean_uniqueness : AdmissibleUniqueness.{u} :=
  standard_models archimedean_models

/-- The simultaneous archimedean uniqueness statement used by the global argument. -/
theorem infinite_uniqueness : InfiniteUniqueness.{u} :=
  infinite_of_admissible archimedean_uniqueness

end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end





end


-- GrunCharacter
section


/-! # Continuity and restriction of the descended character -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open Reduction
variable {C : Type u} [CommGroup C] [Fintype C] [hp : Fact (Nat.card C).Prime]
variable {K : Type u} [Field K] [CharZero K]

open IntermediateField
namespace Radical
variable (R : Radical C K)

theorem fixed (g : GK K) (m : ∀ χ : Tone C K, move g χ = χ)
    (h : ∀ χ, actOn g (R.b χ) = R.b χ) : R.character g = 1 := by
  rw [R.characteristic g 1 (fun χ ↦ by rw [Frequency.value_one,one_mul,h]) m,one_pow]

theorem smooth : IsLocallyConstant R.character := by
  let f : (Tone C K) ⊕ (Tone C K × C) → AlgebraicClosure K :=
    Sum.elim R.b (fun k ↦ k.1.value k.2)
  let E := IntermediateField.adjoin K (Set.range f)
  haveI : FiniteDimensional K E :=
    finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have ho := (InfiniteGalois.isOpen_iff_finite E).mpr ‹FiniteDimensional K E›
  have hk : E.fixingSubgroup ≤ R.character.ker := by
    intro g hg
    have hf (x) : actOn g (f x) = f x :=
      (E.mem_fixingSubgroup_iff g).mp hg _ (subset_adjoin _ _ ⟨_,rfl⟩)
    exact R.fixed g (fun χ ↦ Frequency.eq_of_value (fun c ↦ hf (.inr (χ,c))))
      (fun χ ↦ hf (.inl χ))
  exact BUFM.Marked.lc_of_open (R.character.ker.isOpen_of_mem_nhds
    (g:=1) (Filter.mem_of_superset (ho.mem_nhds (E.fixingSubgroup.one_mem)) hk))

theorem frequency_count :
    (Nat.card C).Coprime (Nat.card (Tone C K)) :=
  hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt Nat.card_pos Frequency.small)

/-- Computing only on the subgroup fixing the frequencies is sufficient. -/
theorem test {G : Type v} [Group G] (ι : G →* GK K) (f : G →* C)
    (h : ∀ t : G, (∀ χ : Tone C K, move (ι t) χ = χ) →
      ∀ χ : Tone C K, χ.value (f t) * R.b χ = actOn (ι t) (R.b χ)) (g : G) :
    R.character (ι g) = f g ^ Nat.card (Tone C K) := by
  let m := Nat.card (Equiv.Perm (Tone C K))
  have hg (χ : Tone C K) : move (ι (g^m)) χ = χ := by
    rw [map_pow];exact power_move _ _
  have he := R.characteristic _ (f (g^m)) (h _ hg) hg
  rw [map_pow,map_pow,map_pow,pow_right_comm (f g)] at he
  exact (powCoprime (G:=C) (power_coprime (K:=K))).injective he

theorem kernel_iff {G : Type v} [Group G] (ι : G →* GK K) (f : G →* C)
    (h : ∀ t : G, (∀ χ : Tone C K, move (ι t) χ = χ) →
      ∀ χ : Tone C K, χ.value (f t) * R.b χ = actOn (ι t) (R.b χ)) (g : G) :
    R.character (ι g) = 1 ↔ f g = 1 := by
  rw [R.test ι f h]
  let e := powCoprime (G:=C) (frequency_count (K:=K))
  exact ⟨fun hh ↦ e.injective (hh.trans (one_pow _).symm),fun hh ↦ by rw [hh,one_pow]⟩

end Radical


end BUFM.PositiveBG.Grunwald
end

end


-- GrunNonzero
section


/-! # Choosing a local element with all nontrivial resolvents nonzero -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
variable {C : Type u} [CommGroup C]
variable {A : Type v} [Field A]

/-- Over characteristic zero, finitely many nonzero additive forms admit a
simultaneous nonzero value.  One integral translate avoids all old kernels. -/
theorem avoid_zeros {I V : Type*} [Finite I] [AddCommGroup V] [CharZero A]
    (f : I → V →+ A) (hh : ∀ i, ∃ v, f i v ≠ 0) :
    ∃ v, ∀ i, f i v ≠ 0 := by
  letI := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ v, ∀ i ∈ s, f i v ≠ 0 by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u,hu⟩ := hh i
    obtain ⟨v,hv⟩ := ih
    let bad : I → A := fun j ↦ -(f j v) / f j u
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := (Set.infinite_range_of_injective
      (Nat.cast_injective (R:=A))).exists_not_mem_finite
        ((Finset.finite_toSet (insert i s)).image bad)
    refine ⟨v+n • u,fun j hj ↦ ?_⟩
    rw [map_add,map_nsmul,nsmul_eq_mul]
    intro he
    by_cases hj' : f j u = 0
    · rcases Finset.mem_insert.mp hj with rfl|hh'
      · exact hu hj'
      · rw [hj',mul_zero,add_zero] at he
        exact hv j hh' he
    · apply hn
      exact ⟨j,hj,((eq_div_iff hj').mpr ((eq_neg_iff_add_eq_zero).mpr
        ((add_comm _ _).trans he))).symm⟩

variable [Fintype C]

def projected {V : Type*} [Field V] (f : C → V →+* A) (χ : Frequency C A) : V →+ A where
  toFun z := fourier (fun c ↦ f c z) χ
  map_zero' := by simp [fourier]
  map_add' x y := by simp [fourier,mul_add,Finset.sum_add_distrib]

theorem nonzero_projection {V : Type*} [Field V] (f : C → V →+* A)
    (hf : Injective f) (χ : Frequency C A) : ∃ z, projected f χ z ≠ 0 := by
  let g (c : C) : V →* A := (f c).toMonoidHom
  have hg : Injective g := fun i j h ↦ hf (RingHom.ext fun x ↦ DFunLike.congr_fun h x)
  have h := (linearIndependent_monoidHom V A).comp g hg
  by_contra! he
  apply χ.nonzero 1
  apply Fintype.linearIndependent_iff.mp h χ.value
  ext z
  rw [Finset.sum_apply]
  exact he z

theorem all_projections {V : Type*} [Field V] [CharZero A] (f : C → V →+* A)
    (hf : Injective f) : ∃ z, ∀ χ, fourier (fun c ↦ f c z) χ ≠ 0 :=
  avoid_zeros (projected f) (nonzero_projection f hf)


end BUFM.PositiveBG.Grunwald
end

end


-- GrunConvolution
section


/-! # Invariant coefficients of powers of resolvents -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
variable {C : Type u} [CommGroup C]
variable {A : Type v} [Field A]

variable [Fintype C]

def convolution (a b : C → A) (x : C) := ∑ y, a y * b (y⁻¹ * x)

def times (a : C → A) : ℕ → C → A
  | 0 => fun x ↦ if x = 1 then 1 else 0
  | n+1 => convolution a (times a n)

theorem transform (a b : C → A) (χ : Frequency C A) :
    fourier (convolution a b) χ = fourier a χ * fourier b χ := by
  unfold fourier convolution
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Equiv.sum_comp (Equiv.mulLeft y) (fun x ↦ χ.value x * (a y * b (y⁻¹ * x)))]
  apply Finset.sum_congr rfl
  intro z _
  rw [Equiv.coe_mulLeft,inv_mul_cancel_left,Frequency.value_mul]
  ring

theorem transform_times (a : C → A) (n : ℕ) (χ : Frequency C A) :
    fourier (times a n) χ = fourier a χ ^ n := by
  induction n with
  | zero => simp [fourier,times]
  | succ n ih => rw [times,transform,ih,pow_succ']

theorem shifted (a b : C → A) (g : A →+* A) (r t : C)
    (ha : ∀ x, g (a x) = a (x / r)) (hb : ∀ x, g (b x) = b (x / t)) (x : C) :
    g (convolution a b x) = convolution a b (x / (r*t)) := by
  rw [convolution,convolution,map_sum]
  refine Fintype.sum_equiv (Equiv.mulRight r⁻¹) _ _ (fun y ↦ ?_)
  rw [map_mul,ha,hb]
  change _ = a (y * r⁻¹) * b ((y * r⁻¹)⁻¹ * (x / (r*t)))
  simp [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]
  rw [mul_left_comm r x,mul_inv_cancel_left]
  exact Or.inl rfl

theorem invariant_times (a : C → A) (g : A →+* A) (r : C)
    (ha : ∀ x, g (a x) = a (x / r)) (x : C) :
    g (times a (Nat.card C) x) = times a (Nat.card C) x := by
  suffices ∀ n x, g (times a n x) = times a n (x / r ^ n) by
    simpa only [pow_card_eq_one',div_one] using this (Nat.card C) x
  intro n
  induction n with
  | zero => intro z; simp [times,apply_ite g]
  | succ n ih =>
    intro z
    rw [times,pow_succ']
    exact shifted _ _ g _ _ ha ih _

theorem eigen (a : C → A) (g : A →+* A) (r : C)
    (ha : ∀ x, g (a x) = a (x / r)) (χ : Frequency C A) (hc : ∀ t, g (χ.value t) = χ.value t) :
    g (fourier a χ) = χ.value r * fourier a χ := by
  simp only [fourier,map_sum,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight r⁻¹) _ _ (fun y ↦ ?_)
  rw [map_mul,ha,hc,← mul_assoc,← Frequency.value_mul]
  change _ = χ.value (r * (y * r⁻¹)) * a (y * r⁻¹)
  rw [mul_left_comm, mul_inv_cancel,mul_one,div_eq_mul_inv]


end BUFM.PositiveBG.Grunwald
end

end


-- GrunLocal
section


/-! # Local Kummer equations from an arbitrary cyclic quotient of prime order -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open Reduction
variable {C : Type u} [CommGroup C] [Fintype C] [hp : Fact (Nat.card C).Prime]
variable {K : Type u} [Field K] [CharZero K]

open IntermediateField

variable (f : GK K →* C)

theorem local_orbit (ho : IsLocallyConstant f) (hs : Function.Surjective f) :
    ∃ a : C → AlgebraicClosure K, (∀ χ, fourier a χ ≠ 0) ∧
      ∀ (g : GK K) (c : C), actOn g (a c) = a (c / f g) := by
  have hk : IsOpen (f.ker : Set (GK K)) := ho.isOpen_fiber 1
  let M := fixedField f.ker
  have hM : M.fixingSubgroup = f.ker := InfiniteGalois.fixingSubgroup_fixedField
    ⟨f.ker,f.ker.isClosed_of_isOpen hk⟩
  let res (g : GK K) := (actOn g).toRingEquiv.toRingHom.comp M.val.toRingHom
  have he (g h : GK K) : res g = res h ↔ f g = f h := by
    have e : f g = f h ↔ h⁻¹ * g ∈ M.fixingSubgroup := by
      rw [hM,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one,eq_comm]
    rw [e,M.mem_fixingSubgroup_iff]
    constructor
    · intro a x hx
      have b : actOn g x = actOn h x := DFunLike.congr_fun a ⟨x,hx⟩
      change (actOn h).symm (actOn g x) = x
      rw [b,AlgEquiv.symm_apply_apply]
    · intro a
      apply RingHom.ext
      intro x
      exact (actOn h).symm_apply_eq.mp (a x x.prop)
  choose s h using (fun c : C ↦ hs c⁻¹)
  have hi : Function.Injective (fun c ↦ res (s c)) := by
    intro i j e
    have ht := (he _ _).mp e
    rwa [h,h,inv_inj] at ht
  obtain ⟨y,hy⟩ := all_projections (fun c ↦ res (s c)) hi
  refine ⟨fun c ↦ res (s c) y,hy,fun g c ↦ ?_⟩
  have he' : res (g * s c) = res (s (c / f g)) := by
    rw [he,map_mul,h,h,inv_div,div_eq_mul_inv]
  exact DFunLike.congr_fun he' y

/-- Local Kummer equations written over the original ground field. -/
structure Target (f : GK K →* C) extends Radical C K where
  eigen : ∀ (g : GK K) (χ : Tone C K), (∀ t, actOn g (χ.value t) = χ.value t) →
    actOn g (b χ) = χ.value (f g) * b χ

theorem local_target (ho : IsLocallyConstant f) (hs : Function.Surjective f) :
    Nonempty (Target f) := by
  obtain ⟨a,ha,he⟩ := local_orbit f ho hs
  have ex (c : C) : ∃ x : K, algebraMap K (AlgebraicClosure K) x = times a (Nat.card C) c := by
    apply IntermediateField.mem_bot.mp
    rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
    exact fun g _ ↦ invariant_times a (actOn g).toRingEquiv.toRingHom _ (he g) c
  choose d hd using ex
  refine ⟨⟨⟨d,fourier a,ha,?_⟩,fun g χ h ↦ eigen a
    (actOn g).toRingEquiv.toRingHom _ (he g) χ h⟩⟩
  intro χ
  rw [coefficient,← transform_times,show algebraMap K (AlgebraicClosure K) ∘ d =
    times a (Nat.card C) from funext hd]

def split_target (C K : Type u) [CommGroup C] [Fintype C] [Field K] [CharZero K] :
    Target (1 : GK K →* C) where
  a x := if x = 1 then 1 else 0
  b _ := 1
  nonzero _ := one_ne_zero
  power χ := by simp [coefficient,fourier]
  eigen _ _ _ := by simp


end BUFM.PositiveBG.Grunwald
end

end


-- GrunRoot
section




/-! # Continuity of the unordered roots in the integral congruence filtration -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open Primes.Scaling Polynomial
open IsLocalRing
variable {O E : Type u} [CommRing O] [IsDomain O] [Field E] [Algebra O E]
    {π : O} {n : ℕ} {x y : E}

theorem near_mul (h : Near π n x y) {a : E} (ha : IsIntegral O a) :
    Near π n (a*x) (a*y) := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨a*z,ha.mul hz,by rw [← mul_sub,he,mul_left_comm]⟩

theorem near_sum {I : Type*} [Fintype I] {a b : I → E}
    (h : ∀ i, Near π n (a i) (b i)) :
    Near π n (∑ i, a i) (∑ i, b i) := by
  choose z hz he using h
  refine ⟨∑ i, z i,?_,?_⟩
  · exact (integralClosure O E).sum_mem fun i _ ↦ hz i
  · rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ he i)

variable [IsDiscreteValuationRing O] [IsAlgClosed E]
    (hπ : Irreducible π) (hf : Function.Injective (algebraMap O E))
    (ht : ∀ z : E, IsIntegral O z ∨ IsIntegral O z⁻¹)

include hπ hf ht in
/-- No integrality condition on the radicands is needed. -/
theorem root_close {p : ℕ} (hp : 0 < p)
    (h : Near π (n*p+1) (x^p) (y^p)) :
    ∃ z, z ^ p = y ^ p ∧ Near π n x z := by
  let g : E[X] := X^p - Polynomial.C (y^p)
  have hm : g.Monic := monic_X_pow_sub_C _ hp.ne'
  have hs := IsAlgClosed.splits g
  have hd : g.natDegree = g.roots.card := by simpa using natDegree_eq_card_roots hs
  have hp' := (map_ne_zero_iff _ hf).mpr hπ.ne_zero
  have hd' : g.natDegree = p := natDegree_X_pow_sub_C
  have heval : g.eval x = x^p - y^p := by simp [g]
  by_contra! hn
  have hi : ∀ z ∈ g.roots, ¬Near π n x z := by
    intro z hz
    apply hn z
    have e := (mem_roots hm.ne_zero).mp hz
    simpa [g,IsRoot.def,sub_eq_zero] using e
  obtain ⟨b,hb,he⟩ := product_divides_power ht hi hp'
  obtain ⟨a,ha,hh⟩ := h
  rw [← hd,← eval_eq_prod_roots_sub_of_monic_of_splits_id hm hs,heval,hd',hh,pow_succ] at he
  apply no_inverse (π := π) (by rw [hπ.maximalIdeal_eq];exact Ideal.subset_span (Set.mem_singleton _))
    (ha.mul hb)
  apply mul_left_cancel₀ (pow_ne_zero (n*p) hp')
  rw [mul_one,← mul_assoc,← mul_assoc,← he]


end BUFM.PositiveBG.Grunwald
end

end


-- GrunStable
section


/-! # Stability of all local Kummer eigenvalues -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open Primes.Scaling Polynomial
open IsLocalRing
variable {O E : Type u} [CommRing O] [IsDomain O] [Field E] [Algebra O E]
    {π : O} {n : ℕ} {x y : E}
variable {C : Type u} [CommGroup C] [Fintype C] [hp : Fact (Nat.card C).Prime]
    [IsAlgClosed E] [CharZero E]

theorem integral_value (χ : Frequency C E) (c : C) : IsIntegral O (χ.value c) :=
  IsIntegral.of_pow hp.out.pos (by rw [χ.power];exact isIntegral_one)

theorem orbit_of_power (χ : Frequency C E) (hx : x ≠ 0)
    (h : y ^ Nat.card C = x ^ Nat.card C) : ∃ c : C, y = χ.value c * x := by
  have he : (y/x) ^ Nat.card C = 1 := by
    rw [div_pow,h,div_self (pow_ne_zero _ hx)]
  obtain ⟨c,hc⟩ := χ.covers he
  exact ⟨c,by rw [hc,div_mul_cancel₀ _ hx]⟩

variable [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O E]
    (hπ : Irreducible π) (hf : Function.Injective (algebraMap O E))
    (ht : ∀ z : E, IsIntegral O z ∨ IsIntegral O z⁻¹)

include hπ hf in
theorem separated_orbit (χ : Frequency C E) (hx : x ≠ 0) :
    ∃ m, (¬Near π m x 0) ∧
      ∀ a b : C, Near π m (χ.value a * x) (χ.value b * x) → a = b := by
  let S := insert 0 (Finset.univ.image (fun c ↦ χ.value c * x))
  choose k hk using fun a : C ↦ finite_separation hπ hf (χ.value a * x) S
  let m := Finset.univ.sup k
  have hm (a : C) := Finset.le_sup (f:=k) (Finset.mem_univ a)
  refine ⟨m,?_,?_⟩
  · intro h
    apply hx
    simpa using hk 1 0 (Finset.mem_insert_self ..) (by simpa using h.weaken (hm 1))
  · intro a b h
    exact χ.injective (mul_right_cancel₀ hx (hk a _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
      (h.weaken (hm a))))

include hπ hf ht in
theorem stable (χ : Frequency C E) (hx : x ≠ 0) :
    ∃ m, ∀ b : E, Near π m (x ^ Nat.card C) (b ^ Nat.card C) →
      b ≠ 0 ∧ ∀ σ : E ≃ₐ[O] E, (∀ c, σ (χ.value c) = χ.value c) →
        σ (b ^ Nat.card C) = b ^ Nat.card C →
        ∀ a : C, σ x = χ.value a * x → σ b = χ.value a * b := by
  obtain ⟨n,hn,hs⟩ := separated_orbit hπ hf χ hx
  refine ⟨n * Nat.card C + 1,fun b hb ↦ ?_⟩
  obtain ⟨z,hz,h⟩ := root_close hπ hf ht hp.out.pos hb
  have hne : z ≠ 0 := fun he ↦ hn (he ▸ h)
  have hb' : b ≠ 0 := fun he ↦ (pow_ne_zero _ hne) (hz.trans (by rw [he,zero_pow hp.out.ne_zero]))
  refine ⟨hb',fun σ hc he a ha ↦ ?_⟩
  have he' : (σ z) ^ Nat.card C = z ^ Nat.card C := by rw [← map_pow,hz,he]
  obtain ⟨c,hc'⟩ := orbit_of_power χ hne he'
  have h₁ := h.algebra σ
  rw [ha,hc'] at h₁
  have e := hs a c (h₁.common (near_mul h (integral_value χ c)))
  subst c
  obtain ⟨t,ht'⟩ := orbit_of_power χ hne hz.symm
  rw [ht',map_mul,hc,hc',mul_left_comm]


end BUFM.PositiveBG.Grunwald
end

end


-- GrunIntegral
section


/-! # Clearing denominators without changing a local character -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open Reduction
variable {C : Type u} [CommGroup C] [Fintype C] [hp : Fact (Nat.card C).Prime]
variable {K : Type u} [Field K] [CharZero K]

variable {f : GK K →* C}

def Target.scale (T : Target f) (r : K) (hr : r ≠ 0) : Target f where
  a t := r ^ Nat.card C * T.a t
  b χ := algebraMap K (AlgebraicClosure K) r * T.b χ
  nonzero χ := mul_ne_zero
    ((map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr hr) (T.nonzero χ)
  power χ := by
    rw [mul_pow,T.power,coefficient,coefficient,fourier,fourier,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Function.comp_apply,map_mul,map_pow]
    ring
  eigen g χ he := by
    rw [map_mul,(actOn g).commutes,T.eigen g χ he,mul_left_comm]

open scoped nonZeroDivisors
variable {O : Type u} [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K]

theorem integral_target (T : Target f) :
    ∃ T' : Target f, ∃ a : C → O, ∀ c, algebraMap O K (a c) = T'.a c := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite O⁰ T.a
  have h : algebraMap O K (b : O) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (nonZeroDivisors.ne_zero b.prop)
  let d := Nat.card C - 1
  have hd : Nat.card C = d + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  have hi (c : C) : ∃ a : O, algebraMap O K a = algebraMap O K b.val ^ Nat.card C * T.a c := by
    obtain ⟨a,ha⟩ := hb c
    refine ⟨(b:O)^d * a,?_⟩
    change algebraMap O K a = (b:O) • T.a c at ha
    rw [map_mul,map_pow,ha,Algebra.smul_def,← mul_assoc,← pow_succ,←hd]
  choose a ha using hi
  exact ⟨T.scale _ h,a,ha⟩


end BUFM.PositiveBG.Grunwald
end

end


-- GrunCRT
section



/-! # Simultaneous finite approximation with control at all real places -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}

variable [Fintype S] (m : S → ℕ)

theorem crt (x : ∀ v : S, O v.val) :
    ∃ y : 𝓞 K, ∀ v : S, eval v.val.val (m v) (incl v.val.val y) =
      eval v.val.val (m v) (x v) := by
  let I (a : S) : Ideal (𝓞 K) := a.val.val ^ m a
  have hp : Pairwise (Function.onFun IsCoprime I) := by
    intro a b hab
    haveI : (show Ideal (𝓞 K) from a.val.val).IsMaximal := res_max a.val
    haveI : (show Ideal (𝓞 K) from b.val.val).IsMaximal := res_max b.val
    exact (Ideal.isCoprime_of_isMaximal (I:=show Ideal (𝓞 K) from a.val.val)
      (J:=show Ideal (𝓞 K) from b.val.val)
      (fun e ↦ hab (Subtype.ext (Subtype.ext e)))).pow
  obtain ⟨a,ha⟩ := Ideal.quotientInfToPiQuotient_surj hp
    (fun i : S ↦ eval i.val.val (m i) (x i))
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨y,fun v ↦ congrFun ha v⟩

theorem common_multiple :
    ∃ N : ℕ, 0 < N ∧ ∀ v : S, eval v.val.val (m v) (incl v.val.val (N : 𝓞 K)) = 0 := by
  let z (v : S) := Primes.below v.val ^ m v
  refine ⟨∏ v, z v, Finset.prod_pos (fun v _ ↦ ?_), fun v ↦ ?_⟩
  · apply pow_pos
    exact Nat.pos_of_ne_zero (RationalSet.prime v.val).ne_zero
  · rw [eval_incl]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem z (Finset.mem_univ v)
    rw [hb,Nat.cast_mul]
    apply Ideal.mul_mem_right
    unfold z
    rw [Nat.cast_pow]
    apply Ideal.pow_mem_pow
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
    exact CharP.cast_eq_zero _ (ringChar (OK K ⧸ v.val.val))

def TotallyPositive (x : K) := ∀ s : K →+* ℂ, 0 < (s x).re

theorem positive_crt (x : ∀ v : S, O v.val) :
    ∃ y : 𝓞 K, TotallyPositive (y:K) ∧
      ∀ v : S, eval v.val.val (m v) (incl v.val.val y) = eval v.val.val (m v) (x v) := by
  obtain ⟨a,ha⟩ := crt m x
  obtain ⟨N,hN,he⟩ := common_multiple m
  obtain ⟨B,hB⟩ := (Set.finite_range (fun s : K →ₐ[ℚ] ℂ ↦ -(s a).re)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt B
  refine ⟨a + n * (N:𝓞 K),?_,fun v ↦ ?_⟩
  · intro s
    have h : -(s a).re ≤ B := hB (Set.mem_range_self s.toRatAlgHom)
    change 0 < (s ((a:K) + (n:𝓞 K).val * (N:𝓞 K).val)).re
    have hn' : (n:ℝ) ≤ (n:ℝ) * (N:ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg n)
      (by exact_mod_cast hN)
    have cast (j : ℕ) : (j:𝓞 K).val = (j:K) := map_natCast (algebraMap (𝓞 K) K) j
    simp only [cast,map_add,map_mul,map_natCast,Complex.add_re,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    linarith
  · rw [map_add,map_add,map_mul,map_mul,he,mul_zero,add_zero,ha]


end BUFM.PositiveBG.Grunwald
end

end


-- GrunSigned
section


/-! # Real splitting, including the quadratic case -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}

variable {C : Type u} [CommGroup C] [Fintype C] [hp : Fact (Nat.card C).Prime]

def Signed (a : C → K) : Prop :=
  TotallyPositive (a 1) ∧ ∀ i, i ≠ 1 → TotallyPositive (-a i)

theorem signed_crt [Fintype S] (m : S → ℕ) (x : ∀ v : S, C → O v.val) :
    ∃ a : C → 𝓞 K, Signed (fun t ↦ (a t : K)) ∧
    ∀ (v : S) (t : C), eval v.val.val (m v) (incl v.val.val (a t)) = eval v.val.val (m v) (x v t) := by
  have e (t : C) : ∃ a : 𝓞 K, (if t = 1 then TotallyPositive (a:K) else TotallyPositive (-(a:K))) ∧
      ∀ v : S, eval v.val.val (m v) (incl v.val.val a) = eval v.val.val (m v) (x v t) := by
    split
    · exact positive_crt m (fun v ↦ x v t)
    · obtain ⟨y,hy,he⟩ := positive_crt m (fun v ↦ -x v t)
      refine ⟨-y,?_,fun v ↦ ?_⟩
      · change TotallyPositive (- -(y : K))
        rwa [neg_neg]
      · rw [map_neg,map_neg,he,map_neg,neg_neg]
  choose a h he using e
  exact ⟨a,⟨by simpa using h 1,fun t ht ↦ by simpa [ht] using h t⟩,fun v t ↦ he t v⟩

theorem sign_value (hc : Nat.card C = 2) (χ : Tone C K) {i : C} (h : i ≠ 1) :
    χ.value i = -1 := by
  have he := χ.power i
  rw [hc] at he
  exact (sq_eq_one_iff.mp he).resolve_left (fun he' ↦
    h (χ.injective (he'.trans χ.value_one.symm)))

theorem real_root {z : ℂ} (h : (star z)^2 = z^2) (hp : 0 < (z^2).re) : star z = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hz|hz
  · exact hz
  have e := congrArg Complex.re hz
  simp at e
  rw [sq,Complex.mul_re] at hp
  nlinarith [sq_nonneg z.im]

theorem Radical.real (R : Radical C K) (ha : Signed R.a) {σ : K →+* ℂ}
    {g : GK K} (hg : RealLift σ g) : R.character g = 1 := by
  by_cases hc : Nat.card C = 2
  · obtain ⟨ι,hι,hg'⟩ := hg.lift
    have hm (χ : Tone C K) : move g χ = χ := by
      apply Frequency.eq_of_value
      intro i
      by_cases hi : i = 1
      · simp [hi]
      rw [sign_value hc _ hi,sign_value hc _ hi]
    refine R.fixed g hm (fun χ ↦ ?_)
    apply ι.injective
    rw [show ι (actOn g (R.b χ)) = star (ι (R.b χ)) from hg' _]
    apply real_root
    · rw [← hg',←map_pow ι,← map_pow ι]
      change ι ((actOn g (R.b χ))^2) = ι ((R.b χ)^2)
      rw [← map_pow,← hc,R.power,move_coeff,hm]
    · rw [← map_pow,← hc,R.power,coefficient,fourier,map_sum,Complex.re_sum]
      apply Finset.sum_pos _ Finset.univ_nonempty
      intro i _
      by_cases hi : i = 1
      · subst i
        rw [Frequency.value_one,one_mul,Function.comp_apply,hι]
        exact ha.1 σ
      rw [sign_value hc χ hi,neg_one_mul,map_neg,Function.comp_apply,hι]
      simpa only [map_neg] using ha.2 i hi σ
  · have hcop : (Nat.card C).Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr hc
    apply (powCoprime (G:=C) hcop).injective
    change R.character g ^ 2 = (1:C)^2
    rw [sq,← map_mul,hg.square,map_one,one_pow]


end BUFM.PositiveBG.Grunwald
end

end


-- GrunPreset
section


/-! # Comparison of contracted global and local resolvents -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
open Primes.Scaling
open AlgebraicUnits.Chart
variable {C : Type u} [CommGroup C] [Fintype C] [hp : Fact (Nat.card C).Prime]
variable {v : Place K} {w : RootIdeal K} {f : Loc v →* C}

/-- One integral set of resolvents for the local problem. -/
structure Preset (f : Loc v →* C) where
  T : Target (K:=FractionRing (O v)) f
  x : C → O v
  specification : ∀ t, into (O v) (x t) = T.a t

theorem prepare (H : Nonempty (Target (K:=FractionRing (O v)) f)) : Nonempty (Preset f) := by
  obtain ⟨T,x,hx⟩ := integral_target (O:=O v) H.some
  exact ⟨⟨T,x,hx⟩⟩

def Matches (v : Place K) (m : ℕ) (x : C → O v) (a : C → 𝓞 K) : Prop :=
  ∀ t, eval v.val m (incl v.val (a t)) = eval v.val m (x t)

def num (a : C → 𝓞 K) (t : C) := (a t : K)

variable (P : Preset f) (Y : Chart v w) {π : O v} {m : ℕ} {a : C → 𝓞 K}

theorem mapped_coefficient (χ : Tone C K) (a : C → 𝓞 K) :
    Y.i (coefficient (num a) χ) = fourier
      (fun t ↦ algebraMap (O v) (Ω v) (incl v.val (a t))) (χ.change Y.i) := by
  rw [coefficient,fourier_change]
  congr 1
  funext t
  exact DFunLike.congr_fun Y.agrees (a t)

theorem compare_coefficient (hπ : Irreducible π) (h : Matches v m P.x a) (χ : Tone C K) :
    Near π m ((P.T.b (χ.change Y.i)) ^ Nat.card C) (Y.i (coefficient (num a) χ)) := by
  rw [P.T.power,coefficient,mapped_coefficient,fourier,fourier]
  apply near_sum
  intro i
  apply near_mul _ (integral_value _ _)
  dsimp only [Function.comp_apply]
  rw [← P.specification]
  change Near π m (algebraMap (O v) (Ω v) (P.x i)) _
  have he : P.x i - incl v.val (a i) ∈ IsLocalRing.maximalIdeal (O v) ^ m := by
    rw [← eval_kernel,RingHom.mem_ker,map_sub,sub_eq_zero]
    exact (h i).symm
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at he
  obtain ⟨z,hz⟩ := he
  refine ⟨_,isIntegral_algebraMap (x:=z),?_⟩
  rw [← map_sub,hz,map_mul,map_pow]


end BUFM.PositiveBG.Grunwald
end

end


-- GrunPrecision
section


/-! # A single congruence level controls all local restrictions -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
open Primes.Scaling
open AlgebraicUnits.Chart
variable {C : Type u} [CommGroup C] [Fintype C] [hp : Fact (Nat.card C).Prime]
variable {v : Place K} {w : RootIdeal K} {f : Loc v →* C}

def Good (Y : Chart v w) (f : Loc v →* C) (a : C → 𝓞 K) : Prop :=
  ∀ χ : Tone C K, ∀ y : AlgebraicClosure K,
    y ^ Nat.card C = coefficient (num a) χ →
    y ≠ 0 ∧ ∀ g : Loc v, move (Y.ρ g) χ = χ →
        χ.value (f g) * y = actOn (Y.ρ g) y

theorem precision (Y : Chart v w) (P : Preset f) :
    ∃ m : ℕ, ∀ a : C → 𝓞 K, Matches v m P.x a → Good Y f a := by
  haveI := Coefficient.closure_algebraic (O v)
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (O v)
  choose d hd using fun χ : Tone C K ↦ stable hπ (Coefficient.closure_injective (O v))
    (closure_total (O v)) (χ.change Y.i) (P.T.nonzero (χ.change Y.i))
  refine ⟨Finset.univ.sup d,fun a ha χ y hy ↦ ?_⟩
  have he := compare_coefficient P Y hπ ha χ
  rw [← hy,map_pow] at he
  obtain ⟨hne,hs⟩ := hd χ (Y.i y) (he.weaken (Finset.le_sup (f:=d) (Finset.mem_univ χ)))
  refine ⟨fun h ↦ hne (by rw [h,map_zero]),fun g hg ↦ ?_⟩
  have hc (t : C) : g ((χ.change Y.i).value t) = (χ.change Y.i).value t := by
    rw [Frequency.change_value,Y.ρ_apply,← move_apply,hg]
  have hp' : g (Y.i y ^ Nat.card C) = Y.i y ^ Nat.card C := by
    rw [← map_pow,Y.ρ_apply,hy,move_coeff,hg]
  have hh := hs (g.restrictScalars (O v)) hc hp' (f g) (P.T.eigen g _ hc)
  apply Y.i.injective
  rw [map_mul,← Y.ρ_apply]
  exact hh.symm

theorem Good.ne {Y : Chart v w} {a : C → 𝓞 K} (h : Good Y f a) (χ : Tone C K) :
    coefficient (num a) χ ≠ 0 := by
  intro he
  exact (h χ 0 ((zero_pow hp.out.ne_zero).trans he.symm)).1 rfl

theorem Good.restrict {Y : Chart v w} {a : C → 𝓞 K} (h : Good Y f a)
    (R : Radical C K) (he : R.a = num a) (g : Loc v) :
    R.character (Y.ρ g) = 1 ↔ f g = 1 := by
  apply R.kernel_iff
  intro t hm χ
  exact (h χ _ (he ▸ R.power χ)).2 t (hm χ)


end BUFM.PositiveBG.Grunwald
end

end


-- GrunGlobal
section



/-! # Realizing the kernels of local prime-degree characters -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
open Primes.Scaling
open AlgebraicUnits.Chart
variable {C : Type u} [CommGroup C] [Fintype C] [hp : Fact (Nat.card C).Prime]
variable {v : Place K} {w : RootIdeal K} {f : Loc v →* C}

/-- Prime-degree Grunwald, with split real places.  The local data here are
kernels, so no choice of a generator of the prime cyclic group is required. -/
theorem prescribe [Fintype S] [Nonempty S]
    (W : S → RootIdeal K) (hw : ∀ i, Above (W i) i.val)
    (f : ∀ i, decomp (W i) →* C) (hf : ∀ i, IsLocallyConstant (f i))
    (hq : ∀ i, Function.Surjective (f i) ∨ f i = 1) :
    ∃ g : GK K →* C, IsLocallyConstant g ∧
      (∀ {σ : K →+* ℂ} {s : GK K}, RealLift σ s → g s = 1) ∧
      ∀ (i : S) (x : decomp (W i)), g x.val = 1 ↔ f i x = 1 := by
  let Y (i : S) := (chart_exists (hw i)).some
  let H (i : S) := (Y i).onto (hw i)
  let φ (i : S) : Loc i.val →* C := (f i).comp (H i).toMonoidHom
  have e (i : S) : Nonempty (Preset (φ i)) := by
    apply prepare
    rcases hq i with he|he
    · exact local_target (K:=FractionRing (O i.val)) (φ i)
        ((hf i).comp_continuous (H i).continuous) (he.comp (H i).surjective)
    · have h : φ i = 1 := by unfold φ; rw [he]; rfl
      rw [h]
      exact ⟨split_target _ _⟩
  let P (i : S) := (e i).some
  choose m hm using fun i : S ↦ precision (Y i) (P i)
  obtain ⟨a,ha,hm'⟩ := signed_crt m (fun i ↦ (P i).x)
  let R := Radical.take (num a) ((hm (Classical.arbitrary S) a
    (hm' (Classical.arbitrary S))).ne)
  refine ⟨R.character,R.smooth,fun h ↦ R.real ha h,fun i x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := (H i).surjective x
  exact (hm i a (hm' i)).restrict R rfl y


end BUFM.PositiveBG.Grunwald
end

end


-- RedGFromDual
section







/-! # The rational three-generator input follows from other arithmetic inputs

The Euler formula and injectivity of the local Brauer invariant yield a
cubic bound on the cardinality of the crossed-homomorphism groups. The
wild inertia sequence implies that all finite local quotients are soluble. Induction through chief quotients and compactness then give three
generators. No local generation hypothesis is used.
-/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

open Reduction Primes Completions PlaceRing PlaceRing.DirectArtin Published
open AlgebraicUnits FiniteComparison.FiniteExtensions.Independent
open SinglePlace.Induction SinglePlace.OrdinaryGrading
variable {d : FiniteReciprocity.{u}}

theorem local_soluble {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} (hw : Above w v)
    (U : OpenNormalSubgroup (decomp w)) : IsSolvable (decomp w ⧸ U.toSubgroup) := by
  let ℓ := Primes.below v
  haveI : Fact ℓ.Prime := ⟨RationalSet.prime v⟩
  haveI : CharP (IsLocalRing.ResidueField (O v)) ℓ := residue_char v rfl
  obtain ⟨S⟩ := deriveTame ℓ (O v) (TameGeometry.padic_integers ℓ (O v))
  let e := (chart_exists hw).some.onto hw
  let f := (QuotientGroup.mk' U.toSubgroup).comp e.toMonoidHom
  haveI := top_group (K:=K)
  haveI := compact_decomp w
  haveI := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen'
  have hf : IsLocallyConstant f :=
    (Marked.lc_quot U.toOpenSubgroup.isOpen').comp_continuous e.continuous
  exact wild_soluble S f hf ((QuotientGroup.mk'_surjective _).comp e.surjective)

theorem brauer_inputs (P : ∀ (K : Type u) [Field K] [NumberField K], KernelPairings d K) :
    Traces.{u} := by
  intro K _ _ v w hw
  obtain ⟨I,_⟩ := (P K).exactness
  let D := traceOfCyclic (d:=d) (v:=v) (I v)
  exact ⟨_,AtCompletion.induced_injective (AtCompletion.geometric D.pair)
    (chart_exists hw).some hw⟩

theorem from_dual (P : ∀ (K : Type u) [Field K] [NumberField K], KernelPairings d K)
    : RationalGenerators := by
  intro p _
  let K := ULift.{u} ℚ
  letI : NumberField K := NumberField.of_module_finite ℚ _
  have h : Module.finrank ℚ K = 1 :=
    (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).finrank_eq.trans (Module.finrank_self _)
  obtain ⟨t⟩ := pointAt K p
  have hd := degree_of_rank_one h t.v
  haveI := top_group (K:=K)
  haveI := compact_decomp t.w
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨b,hb⟩ := compact_triple (cubic (brauer_inputs P) t.above (P K).finite hd.le)
    (local_soluble t.above)
  let e := (chart_exists t.above).some.onto t.above
  letI := structureMap t
  haveI := SinglePlace.OrdinaryGrading.finite t
  have h₁ : Module.finrank ℚ_[p] (localField t) = 1 := (local_degree t).trans hd
  exact across ℚ_[p] h₁ (triple_image e.symm.toMonoidHom e.symm.continuous e.symm.surjective hb)

end BUFM.PositiveBG.LocalRank
end



end


-- GrunSimple
section



/-! # Prime factors of finite solvable groups -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Grunwald
universe u v w
open scoped BigOperators Classical
open Function

theorem quotientNontrivial {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    (h : H ≠ ⊤) : Nontrivial (G ⧸ H) := by
  rw [ne_eq, ← Subgroup.index_eq_one, Subgroup.index_eq_card] at h
  exact not_subsingleton_iff_nontrivial.mp fun a ↦ h (Nat.card_eq_one_iff_unique.mpr ⟨a, inferInstance⟩)

theorem primeQuotient (G : Type u) [Group G] [Nontrivial G] [Finite G] [IsSolvable G] :
    ∃ (C : Type u) (_ : CommGroup C) (_ : Fintype C), (Nat.card C).Prime ∧
      ∃ f : G →* C, Surjective f := by
  let A := Abelianization G
  let a : G →* A := Abelianization.of
  have sa : Surjective a := QuotientGroup.mk'_surjective (commutator G)
  haveI : Finite A := Finite.of_surjective a sa
  haveI : Nontrivial A := quotientNontrivial (IsSolvable.commutator_lt_top_of_nontrivial G).ne
  obtain ⟨M,hM,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup A)).resolve_left bot_ne_top
  let q := QuotientGroup.mk' M
  have sq : Surjective q := QuotientGroup.mk'_surjective M
  haveI := quotientNontrivial hM.1
  haveI : IsSimpleGroup (A ⧸ M) := by
    constructor
    intro H _
    have le : M ≤ H.comap q := fun x hx ↦ show q x ∈ H from
      (show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx).symm ▸ H.one_mem
    rcases hM.le_iff.mp le with h|h
    · exact Or.inr (Subgroup.comap_injective sq (h.trans (Subgroup.comap_top q).symm))
    · exact Or.inl (Subgroup.comap_injective sq (h.trans (QuotientGroup.ker_mk' M).symm))
  exact ⟨A ⧸ M, inferInstance, Fintype.ofFinite _, IsSimpleGroup.prime_card, q.comp a, sq.comp sa⟩

open NumberField Reduction Primes PlaceRing
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}

theorem primeFactor {v : Place K} {w : RootIdeal K} (hw : Above w v)
    (N : OpenNormalSubgroup (decomp w)) (hN : N.toSubgroup ≠ ⊤) :
    ∃ (C : Type u) (_ : CommGroup C) (_ : Fintype C), (Nat.card C).Prime ∧
      ∃ f : decomp w →* C, IsLocallyConstant f ∧ Surjective f ∧ N.toSubgroup ≤ f.ker := by
  haveI := top_group (K:=K)
  haveI := compact_decomp w
  haveI := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen'
  haveI := quotientNontrivial hN
  haveI := LocalRank.local_soluble hw N
  obtain ⟨C,c,t,p,f,hf⟩ := primeQuotient (decomp w ⧸ N.toSubgroup)
  refine ⟨C,c,t,p,f.comp (QuotientGroup.mk' N.toSubgroup),
    (Marked.lc_quot N.toOpenSubgroup.isOpen').comp f, hf.comp (QuotientGroup.mk'_surjective _), ?_⟩
  intro x hx
  exact (congrArg f ((QuotientGroup.eq_one_iff x).mpr hx)).trans (map_one _)


end BUFM.PositiveBG.Grunwald
end

end
