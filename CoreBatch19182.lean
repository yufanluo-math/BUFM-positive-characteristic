import CoreBatch19178


-- KMAnalytic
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

section Series
variable (g : ℕ → ℝ → ℂ)

lemma monomial_deriv (m : ℕ) (C x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ C * t^(m+1) / ((m+1).factorial : ℝ))
      (C * x^m / (m.factorial : ℝ)) x := by
  have h := (((hasDerivAt_id' x).pow (m+1)).const_mul C).div_const ((m+1).factorial : ℝ)
  convert h using 1
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    mul_one]
  field_simp;ring

lemma line_bound (h : ∀ m x, HasDerivAt (g m) (g (m+1) x) x)
    (hz : ∀ m, g m 0 = 0) (m j : ℕ) (C : ℝ)
    (hc : ∀ x : ℝ, ‖g (j+m) x‖ ≤ C) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖g j x‖ ≤ C * x^m / (m.factorial:ℝ) := by
  induction m generalizing j x with
  | zero => simpa using hc x
  | succ m ih =>
    rw [show j+m.succ=j+1+m by omega] at hc
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ ↦ (h j t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (h j t).hasDerivWithinAt) ?_ (monomial_deriv m C) ?_ hx
    · simp [hz]
    · intro t ht
      exact ih (j+1) hc t ⟨ht.1,ht.2.le⟩

lemma line_zero (h : ∀ m x, HasDerivAt (g m) (g (m+1) x) x)
    (hz : ∀ m, g m 0 = 0) (M R : ℝ)
    (hr : 0 ≤ R) (ht : R < 1) (hc : ∀ m x, ‖g m x‖ ≤ M * R^m * (m.factorial:ℝ)) :
    g 0 1 = 0 := by
  have he (m : ℕ) : ‖g 0 1‖ ≤ M*R^m := by
    have ha := line_bound g h hz m 0 (M*R^m*(m.factorial:ℝ))
      (fun x ↦ by simpa using hc m x) 1 ⟨zero_le_one,le_rfl⟩
    simpa [mul_div_cancel_right₀ _ (show (m.factorial:ℝ) ≠ 0 by positivity)] using ha
  apply norm_le_zero_iff.mp
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one hr ht).const_mul M
  rw [mul_zero] at hs
  exact ge_of_tendsto' hs he

lemma local_flat (h : ∀ m x, HasDerivAt (g m) (g (m+1) x) x)
    (M R : ℝ) (hr : 0 ≤ R) (hc : ∀ m x, ‖g m x‖ ≤ M * R^m * (m.factorial:ℝ))
    (s : ℝ) (hs : ∀ m, g m s = 0) (d : ℝ) (hd : |d| * R < 1) : g 0 (s+d) = 0 := by
  let f (m : ℕ) (t : ℝ) := (d:ℂ)^m * g m (s+d*t)
  have hf (m : ℕ) (t : ℝ) : HasDerivAt (f m) (f (m+1) t) t := by
    have hi : HasDerivAt (fun u ↦ s+d*u) d t := by
      simpa using ((hasDerivAt_id' t).const_mul d).const_add s
    have hh := ((h m _).scomp t hi).const_mul ((d:ℂ)^m)
    rw [Complex.real_smul,←mul_assoc,←pow_succ] at hh
    exact hh
  have hz (m : ℕ) : f m 0 = 0 := by simp [f,hs]
  have hb (m : ℕ) (t : ℝ) : ‖f m t‖ ≤ M * (|d| * R)^m * (m.factorial:ℝ) := by
    unfold f;rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hc _ _) (by positivity)).trans ?_
    rw [mul_pow];exact le_of_eq (by ring)
  simpa [f] using line_zero f hf hz M _ (by positivity) hd hb

theorem entire_flat (h : ∀ m x, HasDerivAt (g m) (g (m+1) x) x)
    (M R : ℝ) (hr : 0 ≤ R) (hc : ∀ m x, ‖g m x‖ ≤ M * R^m * (m.factorial:ℝ))
    (hz : ∀ m, g m 0 = 0) (t : ℝ) : g 0 t = 0 := by
  let S := {s : ℝ | ∀ m, g m s = 0}
  have closed : IsClosed S := by
    rw [show S = ⋂ m, {s | g m s = 0} by ext; simp [S]]
    exact isClosed_iInter fun m ↦ isClosed_eq (continuous_iff_continuousAt.mpr
      (fun x ↦ (h m x).continuousAt)) continuous_const
  have opened : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    let T := {x : ℝ | |x-s| * R < 1}
    have ht : IsOpen T := isOpen_lt
      ((continuous_id.sub continuous_const).abs.mul continuous_const) continuous_const
    have he (m : ℕ) (x : ℝ) (hx : x ∈ T) : g m x = 0 := by
      induction m generalizing x with
      | zero =>
        simpa using local_flat g h M R hr hc s hs (x-s) hx
      | succ m ih =>
        have hf : g m =ᶠ[𝓝 x] (fun _ ↦ 0) := by
          filter_upwards [ht.mem_nhds hx] with y hy
          exact ih y hy
        exact (h m x).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq hf)
    exact Filter.mem_of_superset (ht.mem_nhds (show s ∈ T by simp [T])) fun x hx m ↦ he m x hx
  have ht : t ∈ S := by
    rw [IsClopen.eq_univ ⟨closed,opened⟩ (show S.Nonempty from ⟨0,hz⟩)]
    exact Set.mem_univ _
  exact ht 0
end Series

variable (D : Chart K n) (W : Window)

theorem bracket_path_zero (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x : X.V) (a : Ambient K n) (h : ∀ y : Y.V, bracket D W x y a = 0)
    (Z : Mat K n) (t : ℝ) (y : Y.V) :
    bracket D W x y (a * path Z t) = 0 := by
  obtain ⟨M,R,hm,hr,hc⟩ := factorial_control D W hy y Z
  let v (m : ℕ) := (diffOp Y Z ^ m) y
  let g (m : ℕ) (u : ℝ) := bracket D W x (v m) (a * path Z u)
  have hd (m : ℕ) (u : ℝ) : HasDerivAt (g m) (g (m+1) u) u := by
    have he : v (m+1) = diffOp Y Z (v m) := by unfold v;rw [pow_succ',Module.End.mul_apply]
    unfold g
    rw [he];exact bracket_path D W hx hy _ _ _ _ _
  have hb (m : ℕ) (u : ℝ) :
      ‖g m u‖ ≤ (size D W x*M) * R^m * (m.factorial:ℝ) :=
    (cauchy_bound D W hx hy _ _ _).trans ((mul_le_mul_of_nonneg_left (hc m)
      (size_nonneg D W x)).trans (le_of_eq (by ring)))
  have hz (m : ℕ) : g m 0 = 0 := by simp only [g,path_zero,mul_one,h]
  exact entire_flat g hd _ R hr.le hb hz t
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Rankin.Pivot
open Matrix Finset
open scoped Classical
universe u v
variable {R : Type v} [CommRing R] {I : Type u} [Fintype I] [DecidableEq I]


structure Generation (H : Subgroup (GL I R)) : Prop where
  upper : ∀ i {x : I → R} (hx : x i = 0), Pivot.upper i hx ∈ H
  lower : ∀ i {x : I → R} (hx : x i = 0), Pivot.lower i hx ∈ H
  focus : ∀ i r, Pivot.focus i r ∈ H

variable {H : Subgroup (GL I R)} (h : Generation H)
include h

lemma Generation.pivot (hs : Stable R) (i : I) (g : GL I R) :
    ∃ f : GL I R, (f ∈ H ↔ g ∈ H) ∧ IsUnit (f.val i i) ∧
      ∀ j, Fixed g j → j ≠ i → Fixed f j := by
  obtain ⟨r,hr⟩ := hs (g.val i i) ((g⁻¹).val i i)
  let u (k : I) := r * ((g⁻¹).val i k - if k = i then (g⁻¹).val i i else 0)
  have hu : u i = 0 := by simp [u]
  refine ⟨Pivot.upper i hu * g,H.mul_mem_cancel_left (h.upper _ hu),?_,?_⟩
  · rw [upper_mul,if_pos rfl]
    have he : ∑ k, u k * g.val k i =
        r * (1 - (g⁻¹).val i i * g.val i i) := by
      simp only [u,mul_assoc,sub_mul,←Finset.mul_sum,Finset.sum_sub_distrib,←Matrix.mul_apply,
        show (g⁻¹).val * g.val = 1 from g.inv_val,Matrix.one_apply_eq]
      simp
    rwa [he]
  intro j hj hji
  apply Fixed.comp _ hj
  intro a
  have hz : u j = 0 := by
    simp only [u,hj.inv i,if_neg (Ne.symm hji),if_neg hji,sub_zero,mul_zero]
  change (1 + spike i u) a j = _
  simp [Matrix.one_apply,spike,hz]

lemma Generation.column (hs : Stable R)
    (i : I) (g : GL I R) :
    ∃ f : GL I R, (f ∈ H ↔ g ∈ H) ∧ Fixed f i ∧ ∀ j, Fixed g j → j ≠ i → Fixed f j := by
  obtain ⟨a,ha,hu,hj⟩ := h.pivot hs i g
  obtain ⟨z,hz⟩ := hu
  let b := Pivot.focus i z⁻¹ * a
  have hb : b.val i i = 1 := by
    unfold b
    rw [focus_mul,if_pos rfl,←hz]
    exact z.inv_val
  have hc (j : I) (hg : Fixed g j) (hji : j ≠ i) : Fixed b j := by
    apply Fixed.comp _ (hj j hg hji)
    intro k
    have h' := focus_mul i z⁻¹ 1 k j
    rw [mul_one,Units.val_one,Matrix.one_apply] at h'
    rw [h']
    by_cases hk : k = j
    · subst k; simp [hji]
    simp [hk]
  let u (k : I) := (if k = i then 1 else 0) - b.val k i
  have hu : u i = 0 := by simp [u,hb]
  refine ⟨Pivot.lower i hu * b,?_,?_,?_⟩
  · unfold b
    rw [H.mul_mem_cancel_left (h.lower _ hu), H.mul_mem_cancel_left (h.focus _ _),ha]
  · intro k
    rw [lower_mul,hb,mul_one]
    simp only [u]
    ring
  intro j hg hji
  apply Fixed.comp _ (hc j hg hji)
  intro k
  change (1+(spike i u)ᵀ) k j = _
  simp [spike,hji,Matrix.one_apply]

theorem Generation.top (hs : Stable R)
    (g : GL I R) : g ∈ H := by
  have Hs (s : Finset I) : ∃ f : GL I R, (f ∈ H ↔ g ∈ H) ∧ ∀ i ∈ s, Fixed f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨g,Iff.rfl,by simp⟩
    | insert i s hi ih =>
      obtain ⟨a,ha,hs'⟩ := ih
      obtain ⟨f,hf,hfi,hfj⟩ := h.column hs i a
      refine ⟨f,hf.trans ha,fun j hj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact hfi
      exact hfj j (hs' j hj) (ne_of_mem_of_not_mem hj hi)
  obtain ⟨f,hf,h'⟩ := Hs univ
  have he : f = 1 := by
    apply Units.ext
    ext i j
    rw [h' j (mem_univ j) i,Units.val_one,Matrix.one_apply]
  rw [←hf,he];exact H.one_mem


end BUFM.PositiveBG.Rankin.Pivot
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

open Rankin.Pivot

lemma exp_short (N : Mat K n) (h : N*N = 0) : orbit N 1 = shear N h := by
  apply Units.ext
  change NormedSpace.exp ℝ ((1:ℝ) • N) = 1 + N
  rw [one_smul,NormedSpace.exp_eq_tsum]
  dsimp only;rw [tsum_eq_sum (s:=Finset.range 2)]
  · simp [Finset.sum_range_succ]
  intro m hm
  have hm' : 2 ≤ m := le_of_not_gt (mt Finset.mem_range.mpr hm)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm'
  rw [pow_add,pow_two,h,zero_mul]
  exact (smul_zero (((2+k).factorial:ℝ)⁻¹) : _ = (0 : Mat K n))

def evalArch (s : Emb K) : realRing K →+* ℂ :=
  (Pi.evalRingHom (fun _ : Emb K ↦ ℂ) s).comp (realRing K).subtype

lemma evalArch_continuous (s : Emb K) : Continuous (evalArch s) :=
  (continuous_apply s).comp continuous_subtype_val

def logArch (r : (realRing K)ˣ) : realRing K :=
  ⟨fun s ↦ (Real.log ‖r.val.val s‖ : ℂ), fun s ↦ by
    dsimp only;rw [show r.val.val (mate s) = conj (r.val.val s) from r.val.property s,
      Complex.norm_conj,Complex.conj_ofReal]⟩

lemma arch_exp (r : (realRing K)ˣ) (s : Emb K) :
    evalArch s (expo (logArch r)).val = (‖evalArch s r.val‖ : ℂ) := by
  have hn : evalArch s r.val ≠ 0 := (Units.map (evalArch s).toMonoidHom r).ne_zero
  change evalArch s (NormedSpace.exp ℝ (logArch r)) = _
  rw [NormedSpace.map_exp ℝ (evalArch s) (evalArch_continuous s)]
  change NormedSpace.exp ℝ (Complex.ofRealHom (Real.log ‖evalArch s r.val‖)) = _
  rw [←NormedSpace.map_exp ℝ Complex.ofRealHom Complex.continuous_ofReal,
    ←Real.exp_eq_exp_ℝ,Real.exp_log (norm_pos_iff.mpr hn)]
  rfl

lemma polar_entry (r : (realRing K)ˣ) :
    ∃ (b : realRing K) (u : (realRing K)ˣ), r = expo b * u ∧ (u⁻¹).val = flipRing u.val := by
  let b := logArch r
  let u := (expo b)⁻¹ * r
  refine ⟨b,u,(mul_inv_cancel_left _ _).symm,?_⟩
  apply (Units.mul_right_inj u).mp
  rw [Units.mul_inv]
  apply Subtype.ext;funext s
  change (1:ℂ) = evalArch s u.val * u.val.val (mate s)
  rw [show u.val.val (mate s) = conj (evalArch s u.val) from u.val.property s,
    Complex.mul_conj']
  have hu : evalArch s (expo b).val * evalArch s u.val = evalArch s r.val := by
    rw [←map_mul]
    exact congrArg (fun v : (realRing K)ˣ ↦ evalArch s v.val) (mul_inv_cancel_left _ _)
  have hn : ‖evalArch s r.val‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Units.map (evalArch s).toMonoidHom r).ne_zero
  have he : ‖evalArch s u.val‖ = 1 := by
    apply mul_left_cancel₀ hn
    have hh := congrArg Norm.norm hu;dsimp only [b] at hh
    rw [norm_mul,arch_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
    rwa [mul_one]
  rw [he,Complex.ofReal_one,one_pow]

lemma diagonal_unitary (u : Ix.{u} n → (realRing K)ˣ)
    (hu : ∀ i, ((u i)⁻¹).val = flipRing (u i).val) :
    diagonalGL u ∈ unitary K n := by
  apply Units.ext
  change (Matrix.diagonal (fun i ↦ ((u i)⁻¹).val))ᵀ =
    (Matrix.diagonal (fun i ↦ (u i).val)).map flipRing
  rw [Matrix.diagonal_transpose]
  ext i j
  by_cases h : i = j
  · subst j; simp [hu]
  simp [h]

lemma exp_diagonal_arch (b : Ix.{u} n → realRing K) :
    orbit (Matrix.diagonal b) 1 = diagonalGL (fun i ↦ expo (b i)) := by
  apply Units.ext
  change NormedSpace.exp ℝ ((1:ℝ) • Matrix.diagonal b) = Matrix.diagonal
    (fun i ↦ NormedSpace.exp ℝ (b i))
  rw [one_smul,Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  exact funext fun i ↦ NormedSpace.map_exp ℝ
    (Pi.evalRingHom (fun _ : Ix.{u} n ↦ realRing K) i) (continuous_apply i) b

theorem arch_generate (H : Subgroup (Factor K n)) (hc : unitary K n ≤ H)
    (he : ∀ (A : Mat K n) (t : ℝ), orbit A t ∈ H) : ∀ g, g ∈ H := by
  have ha : Generation H := by
    constructor
    · intro i x hx;unfold Rankin.Pivot.upper
      rw [←exp_short];apply he
    · intro i x hx;unfold Rankin.Pivot.lower
      rw [←exp_short];apply he
    intro i r
    let v := Pi.mulSingle (f:=fun _ : Ix.{u} n ↦ (realRing K)ˣ) i r
    choose b u hv hu using fun j ↦ polar_entry (v j)
    have eq : focus i r = orbit (Matrix.diagonal b) 1 * diagonalGL u := by
      rw [exp_diagonal_arch,←map_mul]
      exact congrArg diagonalGL (funext hv)
    rw [eq]
    exact H.mul_mem (he _ _) (hc (diagonal_unitary u hu))
  exact ha.top (stable_real K)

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

def rightSymmetry {G : Type u} [Group G] (P : G → Prop) : Subgroup G where
  carrier := {a | ∀ b, P b ↔ P (b*a)}
  one_mem' _ := by rw [mul_one]
  mul_mem' := by
    intro a c ha hc b
    rw [←mul_assoc]
    exact (ha b).trans (hc _)
  inv_mem' := by
    intro a ha b
    have he := ha (b*a⁻¹)
    rw [inv_mul_cancel_right] at he
    exact he.symm

lemma rightSymmetry_of {G : Type u} [Group G] {P : G → Prop} {a : G}
    (h : ∀ b, P b → P (b*a)) (h' : ∀ b, P b → P (b*a⁻¹)) : a ∈ rightSymmetry P := by
  intro b
  exact ⟨h b,fun hb ↦ by simpa using h' _ hb⟩

def archPart (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Factor K n →* Ambient K n :=
  (split K n).symm.toMonoidHom.comp (MonoidHom.inl _ _)

variable (D : Chart K n) (W : Window)

theorem extend_zero (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x : X.V) (h : ∀ y : Y.V, bracket D W x y 1 = 0) (a : Ambient K n) :
    ∀ y : Y.V, bracket D W x y a = 0 := by
  let P (b : Ambient K n) := ∀ y : Y.V, bracket D W x y b = 0
  let H := (rightSymmetry P).comap (archPart K n)
  have hrot (b : Ambient K n) (hb : P b) (k : unitary K n) : P (b*archPart K n k.val) := by
    intro y
    rw [←hb (rotateOp Y k y),bracket,bracket]
    apply integral_congr_ae
    filter_upwards with g
    rw [density,density,rotate_sample,←mul_assoc g];rfl
  have hc : unitary K n ≤ H := by
    intro k hk
    change archPart K n k ∈ rightSymmetry P
    apply rightSymmetry_of (fun b hb ↦ hrot b hb ⟨k,hk⟩)
    rw [←map_inv]
    exact fun b hb ↦ hrot b hb ⟨_,(unitary K n).inv_mem hk⟩
  have he (A : Mat K n) (t : ℝ) : orbit A t ∈ H := by
    change path A t ∈ rightSymmetry P
    apply rightSymmetry_of (fun b hb ↦ bracket_path_zero D W hx hy x b hb A t)
    rw [path_neg]
    exact fun b hb ↦ bracket_path_zero D W hx hy x b hb A (-t)
  have hf (f : FiniteGL K n) : P (finitePart K n f) := by
    intro y
    rw [←h (finiteRep Y f y),bracket,bracket]
    apply integral_congr_ae
    filter_upwards with g
    rw [density,density,mul_one,finite_sample];rfl
  have hp : a = finitePart K n (split K n a).2 * archPart K n (split K n a).1 := by
    change a = (split K n).symm (1,(split K n a).2) * (split K n).symm ((split K n a).1,1)
    rw [←map_mul,Prod.mk_mul_mk,one_mul,mul_one,Prod.mk.eta,ContinuousMulEquiv.symm_apply_apply]
  have ht : archPart K n (split K n a).1 ∈ rightSymmetry P :=
    arch_generate H hc he _
  rw [hp]
  exact (ht _).mp (hf _)

open CyclicForms CyclicForms.Journal

theorem orthogonal_full (A B : IntegralSpace K n) (hg : growth A = growth B)
    (hh : Common (Estimate.normalize A) (Estimate.normalize B))
    (hne : ¬Isomorphic (K:=K) ⟨n,A⟩ ⟨n,B⟩)
    (x : (Estimate.normalize A).V) (y : (Estimate.normalize B).V)
    (a : Ambient K n) : bracket D W x y a = 0 :=
  extend_zero D W hh.left hh.right x (orthogonal D W A B hg hh hne x) a y

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMAdjoint
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 590000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic
variable (D : Periodic.Chart K n) (W : Window) {x : X.V}

lemma local_paired (hu : OnUnitarySpectrum X) (x y : X.V) (g : LocalGL n v) :
    bracket D W ((functions X).localAt v g x) y 1 =
      bracket D W x ((functions X).localAt v g⁻¹ y) 1 := by
  have e := finite_paired D W (Periodic.Common.self hu) x y (onePlace v n g)
  rw [←map_inv] at e
  exact e

lemma local_left (hu : OnUnitarySpectrum X) (hx : Fixed X v x)
    (g : LocalGL n v) (k : (panel v).hyp (Ix.{u} n)) :
    bracket D W ((functions X).localAt v (k.val*g) x) x 1 =
      bracket D W ((functions X).localAt v g x) x 1 := by
  rw [map_mul,Module.End.mul_apply,local_paired D W hu,←Subgroup.coe_inv,hx k⁻¹]

lemma local_right (hx : Fixed X v x) (g : LocalGL n v)
    (k : (panel v).hyp (Ix.{u} n)) :
    bracket D W ((functions X).localAt v (g*k.val) x) x 1 =
      bracket D W ((functions X).localAt v g x) x 1 := by
  rw [map_mul,Module.End.mul_apply,hx]

lemma paired_line (hu : OnUnitarySpectrum X) (hx : Fixed X v x)
    (S : Finset (Ix.{u} n)) (k : (panel v).hyp (Ix.{u} n)) :
    bracket D W ((functions X).localAt v (Hermitian.dual (k.val * step (panel v) S)) x) x 1 =
      conj (bracket D W ((functions X).localAt v (k.val * step (panel v) S) x) x 1) := by
  rw [map_mul Hermitian.dual,Mirror.dual_step,local_left D W hu hx,
    local_left D W hu hx _ ⟨_,Mirror.dual_hyp _ k.property⟩,
    local_paired D W hu x x (step (panel v) S),bracket_star]

lemma paired_lines (hu : OnUnitarySpectrum X) (hx : Fixed X v x)
    {j : ℕ} {A B : Isobaric.Chamber.Places (Ix.{u} n) j}
    {I J : Type u} [Fintype I] [Fintype J]
    (R : OrdinaryReps ((panel v).hyp (Ix.{u} n)) (step (panel v) A.val) I)
    (T : OrdinaryReps ((panel v).hyp (Ix.{u} n)) (step (panel v) B.val) J) :
    (∑ y, bracket D W ((functions X).localAt v (Hermitian.dual (T.line y)) x) x 1) =
      conj (∑ y, bracket D W ((functions X).localAt v (R.line y) x) x 1) := by
  rw [map_sum]
  refine Fintype.sum_equiv ((enumeration T).trans (enumeration R).symm) _ _ ?_
  intro y
  dsimp only [Equiv.trans_apply]
  refine (paired_line D W hu hx B.val (T.c y)).trans ?_
  change conj (bracket D W ((functions X).localAt v (T.line y) x) x 1) = _
  obtain ⟨k,hk⟩ := choose_matrix T y
  obtain ⟨l,hl⟩ := choose_matrix R ((enumeration R).symm (enumeration T y))
  rw [Equiv.apply_symm_apply] at hl
  rw [hk,hl,local_right D W hx _ k,local_right D W hx _ l]

lemma pairing_sum (hu : OnUnitarySpectrum X) (x : X.V)
    {I : Type u} [Fintype I] (f : I → X.V) :
    bracket D W (∑ i,f i) x 1 = ∑ i, bracket D W (f i) x 1 := by
  let F : X.V →+ ℂ :=
   { toFun := fun z ↦ bracket D W z x 1,
     map_zero' := congrArg ULift.down (map_zero (linearTest D W hu hu x)),
     map_add' := fun a b ↦ bracket_add D W hu hu a b x 1 }
  exact map_sum F _ _

lemma paired_values (hu : OnUnitarySpectrum X) (hx : Fixed X v x) (hne : x ≠ 0)
    (hX : Admissibility X.discrete.toMinimal)
    (hD : Admissibility X.dual.discrete.toMinimal)
    (h : (functions X).hecke v z)
    (j : ℕ) (hj : 0 < j) (hn : j ≤ Fintype.card (Ix.{u} n)) :
    normalizedValue v (fun i ↦ (z i)⁻¹) j = conj (normalizedValue v z j) := by
  let D := Periodic.chart K n
  let W := standardWindow
  have hy : Fixed X.dual v (Mirror.onDual X x) := by
    intro k
    rw [Mirror.dual_local,hx ⟨_,Mirror.dual_hyp _ k.property⟩]
  obtain ⟨A,I,hI,R,hr⟩ := all_fixed hX h hx j hj hn
  obtain ⟨B,J,hJ,T,ht⟩ := all_fixed hD (Mirror.dual_hecke X v z h) hy j hj hn
  have he := paired_lines D W hu hx R T
  rw [←pairing_sum D W hu,←pairing_sum D W hu] at he
  have he' : ∑ i, (functions X).localAt v (Hermitian.dual (T.line i)) x =
      complexLift.{u} (normalizedValue v (fun i ↦ (z i)⁻¹) j) • x := by
    apply (Mirror.onDual X).injective
    rw [map_sum,map_smul]
    simp only [LinearMap.sum_apply,Mirror.dual_local] at ht
    exact ht
  rw [LinearMap.sum_apply] at hr
  rw [he',hr,bracket_smul,bracket_smul,map_mul,bracket_star] at he
  have hnt : bracket D W x x 1 ≠ 0 := fun hz ↦ hne (bracket_eq_zero D W hu hz)
  exact mul_right_cancel₀ hnt he

open Rankin.Chamber

lemma normalized_es (v : Place K) (z : Ix.{u} n → ℂ) (j : ℕ) :
    normalizedValue v z j = (sqrtNorm v).val ^ (j*(Fintype.card (Ix.{u} n)-j)) *
      es (fun i : Fin n ↦ z ⟨i⟩) j := by
  rw [normalizedValue,Isobaric.sphericalValues,Finset.esymm_map_val,
    Minuscule.sum_up (f:=fun s ↦ ∏ i ∈ s,z i),es]
  simp only [Finset.prod_map]
  rfl

lemma paired_es (hu : OnUnitarySpectrum X) (hx : Fixed X v x) (hne : x ≠ 0)
    (hX : Admissibility X.discrete.toMinimal)
    (hD : Admissibility X.dual.discrete.toMinimal)
    (h : (functions X).hecke v z) (j : ℕ) :
    es (fun i : Fin n ↦ (z ⟨i⟩)⁻¹) j = conj (es (fun i : Fin n ↦ z ⟨i⟩) j) := by
  by_cases hj : j = 0
  · simp [hj,es]
  by_cases hn : j ≤ Fintype.card (Ix.{u} n)
  · have he := paired_values hu hx hne hX hD h j (Nat.pos_of_ne_zero hj) hn
    have hr : conj (sqrtNorm v).val = (sqrtNorm v).val := Complex.conj_ofReal _
    rw [normalized_es,normalized_es,map_mul,map_pow,hr] at he
    exact mul_left_cancel₀ (pow_ne_zero _ (sqrtNorm v).ne_zero) he
  have h' : Finset.powersetCard j (Finset.univ : Finset (Fin n)) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa [Ix] using Nat.lt_of_not_ge hn)
  simp [es,h']

lemma conj_pieri {a b : Fin n → ℂ} {U : Rankin.Chamber.V (Fin n)}
    (h : Pieri a U) (he : ∀ j, es b j = conj (es a j)) :
    Pieri b (fun l ↦ conj (U l)) := by
  intro l hl k
  have e := congrArg conj (h l hl k)
  simp only [map_sum,map_mul,apply_ite (starRingEnd ℂ),map_zero] at e
  rw [he];exact e

variable {S : Set (Place K)}

theorem paired_table (hu : OnUnitarySpectrum X)
    (hX : Admissibility X.discrete.toMinimal)
    (hD : Admissibility X.dual.discrete.toMinimal)
    (h : Spherical X S) (A : Seed X S) (B : Seed X.dual S) (v : Good S)
    {l : Grid (Fin n)} (hl : Antitone l) :
    B.table v l = conj (A.table v l) := by
  have ha : Table X v.val (A.table v) := (A.primitive v).table hX (A.fixed v) A.nonzero
  have hb : Table X.dual v.val (B.table v) := (B.primitive v).table hD (B.fixed v) B.nonzero
  have hn : A.vector ≠ 0 := fun he ↦ A.nonzero (he ▸ map_zero A.test)
  obtain ⟨z,hz⟩ := h v
  exact (hb.action _ (Mirror.dual_hecke X v.val z hz)).unique
    (conj_pieri (ha.action z hz) (paired_es hu (A.fixed v) hn hX hD hz))
    (by simp only [ha.base,hb.base,map_one]) hl

theorem paired_coefficient (hu : OnUnitarySpectrum X)
    (hX : Admissibility X.discrete.toMinimal)
    (hD : Admissibility X.dual.discrete.toMinimal)
    (h : Spherical X S) (A : Seed X S) (B : Seed X.dual S) {d : ℕ} (hd : d ≤ n)
    (l : Exponents S d) : B.coefficient l = conj (A.coefficient l) := by
  rw [B.coefficient_eq hD h.dual hd,A.coefficient_eq hX h hd]
  unfold Finsupp.prod
  rw [map_prod]
  exact Finset.prod_congr rfl fun v _ ↦
    paired_table hu hX hD h A B v ((pad_antitone hd).mpr (l v).property)


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMParseval
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 470000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.Fourier
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate
universe u v w
namespace Parseval
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] {B : Type w}
  [MeasurableSpace X] [OpensMeasurableSpace X] {e : B → C(X,ℂ)}
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

def pairing (μ : Measure X) (f g : C(X,ℂ)) := ∫ x, f x * conj (g x) ∂μ

def energy (μ : Measure X) (f : C(X,ℂ)) := (pairing μ f f).re

def Ortho (μ : Measure X) (e : B → C(X,ℂ)) :=
  ∀ b c, pairing μ (e b) (e c) = if b = c then 1 else 0

lemma pair_int (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f g : C(X,ℂ)) :
    Integrable (fun x ↦ f x * conj (g x)) μ :=
  (f.continuous.mul (Complex.continuous_conj.comp g.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma pair_star (μ : Measure X) (f g : C(X,ℂ)) :
    conj (pairing μ f g) = pairing μ g f := by
  simp only [pairing,←integral_conj,map_mul,starRingEnd_self_apply,mul_comm (conj _)]

lemma pair_linear (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (g : C(X,ℂ)) :
    ∃ L : C(X,ℂ) →ₗ[ℂ] ℂ, ∀ f, L f = pairing μ f g := by
  let L : C(X,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ pairing μ f g
      map_add' := fun f h ↦ by
        simp only [pairing,ContinuousMap.add_apply,add_mul]
        exact integral_add (pair_int μ f g) (pair_int μ h g)
      map_smul' := fun c f ↦ by
        simp only [pairing,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
        exact integral_const_mul _ _ }
  exact ⟨L,fun _ ↦ rfl⟩

lemma pair_energy (μ : Measure X) (f : C(X,ℂ)) :
    pairing μ f f = (↑(∫ x, ‖f x‖^2 ∂μ : ℝ) : ℂ) := by
  simp only [pairing,Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal]

lemma energy_eq (μ : Measure X) (f : C(X,ℂ)) : energy μ f = ∫ x, ‖f x‖^2 ∂μ := by
  rw [energy,pair_energy,Complex.ofReal_re]

lemma energy_nonneg (μ : Measure X) (f : C(X,ℂ)) : 0 ≤ energy μ f := by
  rw [energy_eq];exact integral_nonneg fun _ ↦ sq_nonneg _

lemma energy_cont (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : Continuous (energy μ) := by
  simp only [funext (energy_eq μ)]
  apply continuous_iff_continuousOn_univ.mpr
  apply continuousOn_integral_of_compact_support (f:=fun v : C(X,ℂ) ↦ fun x ↦ ‖v x‖^2)
    isCompact_univ _ (fun _ x _ hx ↦ (hx (Set.mem_univ x)).elim)
  exact (continuous_eval.norm.pow 2).continuousOn

lemma pair_bound (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f g : C(X,ℂ)) :
    ‖pairing μ f g‖ ≤ energy μ f + energy μ g := by
  have i (v : C(X,ℂ)) : Integrable (fun x ↦ ‖v x‖^2) μ :=
    (v.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [energy_eq,energy_eq,←integral_add (i f) (i g)]
  refine norm_integral_le_of_norm_le ((i f).add (i g)) ?_
  filter_upwards with x
  rw [norm_mul,Complex.norm_conj]
  nlinarith only [sq_nonneg (‖f x‖-‖g x‖),sq_nonneg ‖f x‖,sq_nonneg ‖g x‖]

end Parseval
end BUFM.Fourier
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 470000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.Fourier
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate
universe u v w
namespace Parseval
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] {B : Type w}
  [MeasurableSpace X] [OpensMeasurableSpace X] {e : B → C(X,ℂ)}
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

def partialSum (μ : Measure X) (e : B → C(X,ℂ)) (s : Finset B) (f : C(X,ℂ)) :=
  ∑ b ∈ s, pairing μ f (e b) • e b

def remainder (μ : Measure X) (e : B → C(X,ℂ)) (s : Finset B) (f : C(X,ℂ)) :=
  f - partialSum μ e s f

lemma pair_sub (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f g h : C(X,ℂ)) :
    pairing μ (f-g) h = pairing μ f h - pairing μ g h := by
  obtain ⟨L,he⟩ := pair_linear μ h
  simp only [←he,map_sub]

lemma pair_sum (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (e : B → C(X,ℂ))
    (s : Finset B) (f g : C(X,ℂ)) :
    pairing μ (partialSum μ e s f) g =
      ∑ b ∈ s, pairing μ f (e b) * pairing μ (e b) g := by
  obtain ⟨L,he⟩ := pair_linear μ g
  simp only [partialSum,←he,map_sum,map_smul,smul_eq_mul]

lemma rem_zero (E : Ortho μ e) (s : Finset B) (f : C(X,ℂ)) {b} (hb : b ∈ s) :
    pairing μ (remainder μ e s f) (e b) = 0 := by
  rw [remainder,pair_sub,pair_sum]
  simp [E _ _,hb]

lemma poly_zero (E : Ortho μ e) {g : C(X,ℂ)} (hg : Poly e g) :
    ∀ᶠ s : Finset B in atTop, ∀ f, pairing μ g (remainder μ e s f) = 0 := by
  induction hg with
  | atom b =>
    filter_upwards [eventually_ge_atTop ({b} : Finset B)] with s hs f
    rw [←pair_star,rem_zero E s f (hs (Finset.mem_singleton.mpr rfl)),map_zero]
  | scalar a g _ ih =>
    filter_upwards [ih] with s hs f
    obtain ⟨L,he⟩ := pair_linear μ (remainder μ e s f)
    rw [←he,map_smul,he,hs f,smul_zero]
  | sum g h _ _ ih ih' =>
    filter_upwards [ih,ih'] with s hs hs' f
    obtain ⟨L,he⟩ := pair_linear μ (remainder μ e s f)
    rw [←he,map_add,he,he,hs f,hs' f,zero_add]

lemma partial_zero (E : Ortho μ e) (s : Finset B) (f g : C(X,ℂ)) :
    pairing μ (partialSum μ e s f) (remainder μ e s g) = 0 := by
  rw [pair_sum]
  exact Finset.sum_eq_zero fun b hb ↦ by rw [← pair_star _ _ (e b),rem_zero E s g hb,map_zero,mul_zero]

lemma partial_rest (E : Ortho μ e) (s : Finset B) (f g : C(X,ℂ)) :
    pairing μ f g - ∑ b ∈ s, pairing μ f (e b) * conj (pairing μ g (e b)) =
      pairing μ (remainder μ e s f) (remainder μ e s g) := by
  rw [remainder,pair_sub,partial_zero E,sub_zero,←pair_star μ (remainder μ e s g) f,remainder,pair_sub,
    pair_sum,map_sub,pair_star,map_sum]
  simp only [map_mul,pair_star,mul_comm]

lemma energy_proj (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {f g : C(X,ℂ)}
    (h : pairing μ (f-g) g = 0) : energy μ g ≤ energy μ f := by
  rw [pair_sub,sub_eq_zero] at h
  have he := energy_nonneg μ (f-g)
  rw [energy,pair_sub,←pair_star μ (f-g) f,pair_sub,map_sub,pair_star,pair_star,
    ←pair_star μ (f-g) g,pair_sub,h,sub_self,map_zero,sub_zero,Complex.sub_re] at he
  exact sub_nonneg.mp he

lemma energy_limit (H : Characters e) (E : Ortho μ e) (f : C(X,ℂ)) :
    Tendsto (fun s ↦ energy μ (remainder μ e s f)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall
    (fun s ↦ ha.trans_le (energy_nonneg μ _)),?_⟩
  intro a ha
  have h : Continuous (fun g ↦ energy μ (f-g)) :=
    (energy_cont μ).comp (continuous_const.sub continuous_id)
  have hs : f ∈ {g | energy μ (f-g) < a} := by
    simpa [energy_eq] using ha
  obtain ⟨g,hg,hg'⟩ := H.dense.inter_open_nonempty _
    (isOpen_lt h continuous_const) ⟨f,hs⟩
  filter_upwards [poly_zero E hg'] with s he
  apply lt_of_le_of_lt _ (show energy μ (f-g) < a from hg)
  refine energy_proj μ ?_
  rw [show f-g-remainder μ e s f = partialSum μ e s f - g by unfold remainder;abel,
    pair_sub,partial_zero E,he,sub_zero]

theorem parseval (H : Characters e) (E : Ortho μ e) (f g : C(X,ℂ)) :
    HasSum (fun b ↦ pairing μ f (e b) * conj (pairing μ g (e b))) (pairing μ f g) := by
  have h := (energy_limit H E f).add (energy_limit H E g)
  rw [add_zero] at h
  have he : Tendsto
      (fun s ↦ pairing μ (remainder μ e s f) (remainder μ e s g)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun s ↦ pair_bound μ _ _) h
  have ha := tendsto_const_nhds (x:=pairing μ f g) |>.sub he
  simp only [←partial_rest E, sub_sub_cancel,sub_zero] at ha
  exact ha

end Parseval
end BUFM.Fourier
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 470000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.Fourier
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate
universe u v w
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}
namespace Data
variable (D : Data K A) [Fintype I]

lemma wave_conj (b : I → K) (x : I → A) : conj (D.wave b x) = D.wave (-b) x := by
  simp only [wave,Pi.neg_apply,map_neg,neg_mul,Finset.sum_neg_distrib,D.neg,
    Complex.inv_eq_conj (D.unit _)]

lemma wave_active (ht : ∃ a, D.χ a ≠ 1) {b : I → K} (hb : b ≠ 0) :
    ∃ x, D.wave b x ≠ 1 := by
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! he;exact hb (funext he)
  obtain ⟨a,ha⟩ := ht
  let x : I → A := Pi.single i (D.ι (b i)⁻¹ * a)
  refine ⟨x,?_⟩
  unfold wave
  rw [Finset.sum_eq_single i]
  · simpa [x,←mul_assoc,←map_mul,hi] using ha
  · exact fun j _ hj ↦ by simp [x,Pi.single_eq_of_ne hj]
  · simp

theorem wave_mean (ht : ∃ a, D.χ a ≠ 1) (b : I → K) :
    D.avg (D.wave b) = if b = 0 then 1 else 0 := by
  split_ifs with hb
  · subst b
    unfold wave; simp only [Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,D.zero,D.avg_const]
  obtain ⟨x,hx⟩ := D.wave_active ht hb
  have he := (D.wave_periodic b).translate x
  simp only [D.wave_at_add] at he
  rw [D.avg_factor] at he
  exact (mul_eq_zero.mp (show (D.wave b x-1)*D.avg (D.wave b) = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hx)

theorem signals_ortho (ht : ∃ a, D.χ a ≠ 1) :
    Parseval.Ortho (D.mass I) D.signal := by
  intro b c
  change D.avg (fun x ↦ D.wave b x * conj (D.wave c x)) = _
  simp only [D.wave_conj,←D.wave_add,D.wave_mean ht,←sub_eq_add_neg,sub_eq_zero]
  split_ifs <;> rfl

def harmonic (f : (I → A) → ℂ) (b : I → K) :=
  D.avg fun x ↦ f x * conj (D.wave b x)

lemma parseval (ht : ∃ a, D.χ a ≠ 1) {f g : (I → A) → ℂ}
    (hf : D.Periodic f) (hg : D.Periodic g) (h : Continuous f) (k : Continuous g) :
    HasSum (fun b ↦ D.harmonic f b * conj (D.harmonic g b))
      (D.avg (fun x ↦ f x * conj (g x))) :=
  Parseval.parseval (D.signals I) (D.signals_ortho ht)
    ⟨fun t ↦ f (D.rep t),hf.descend h⟩ ⟨fun t ↦ g (D.rep t),hg.descend k⟩

lemma harmonic_zero (f : (I → A) → ℂ) : D.harmonic f 0 = D.avg f := by
  simp only [harmonic,wave,Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,D.zero,
    map_one,mul_one]

end Data
end BUFM.Fourier
end


end


-- KMMixture
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

def mix (p q : Measure G) : Measure G :=
  (p.prod q).map (fun z ↦ z.1*z.2)

infixr:71 " ⋆ₘ " => BUFM.PositiveBG.Rankin.Stages.mix

instance [SFinite p] [SFinite q] : SFinite (p ⋆ₘ q) :=
  by unfold mix;infer_instance

def act (p : Measure G) (f : G → ℝ≥0∞) (g : G) := ∫⁻ u, f (u*g) ∂p

lemma act_meas [SFinite p] {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (act p f) :=
  Measurable.lintegral_prod_right (hf.comp (measurable_snd.mul measurable_fst))

lemma mix_int [SFinite q] {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f u ∂p ⋆ₘ q) = ∫⁻ u, ∫⁻ v, f (u*v) ∂q ∂p := by
  rw [mix,lintegral_map hf measurable_mul,lintegral_prod _ (by fun_prop)]

lemma act_mix [SFinite p] [SFinite q] {f : G → ℝ≥0∞} (hf : Measurable f) (g : G) :
    act (p ⋆ₘ q) f g = act q (act p f) g := by
  rw [act,mix_int (f:=fun z ↦ f (z*g)) (by fun_prop)]
  simp only [act,mul_assoc]
  exact lintegral_lintegral_swap
    (hf.comp (measurable_fst.mul (measurable_snd.mul measurable_const))).aemeasurable

lemma mix_assoc [SFinite p] [SFinite q] [SFinite r] :
    (p ⋆ₘ q) ⋆ₘ r = p ⋆ₘ (q ⋆ₘ r) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have a : Measurable (fun z : G × G ↦ f (z.1*z.2)) := hf.comp measurable_mul
  rw [mix_int hf,mix_int (Measurable.lintegral_prod_right a),mix_int hf]
  exact lintegral_congr fun g ↦ by
    rw [mix_int (f:=fun z ↦ f (g*z)) (by fun_prop)]
    simp only [mul_assoc]

lemma mix_inv [SFinite p] [SFinite q] :
    (p ⋆ₘ q).inv = q.inv ⋆ₘ p.inv := by
  apply Measure.ext_of_lintegral
  intro f hf
  have ha : Measurable (fun g ↦ ∫⁻ h, f (g*h) ∂p.inv) :=
    Measurable.lintegral_prod_right (hf.comp measurable_mul)
  rw [Measure.inv_def,lintegral_map hf measurable_inv,
    mix_int (f:=fun z ↦ f z⁻¹) (by fun_prop),mix_int hf]
  conv_rhs => rw [Measure.inv_def q,lintegral_map ha measurable_inv]
  rw [lintegral_lintegral_swap (f:=fun x y ↦ f (x*y)⁻¹) (by fun_prop)]
  apply lintegral_congr;intro v
  rw [Measure.inv_def,lintegral_map (f:=fun z ↦ f (v⁻¹*z)) (by fun_prop) measurable_inv]
  simp only [_root_.mul_inv_rev]

lemma act_adjoint [SFinite p] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {f h : G → ℝ≥0∞} (hf : Measurable f) (hh : Measurable h) :
    (∫⁻ g, act p f g * h g ∂μ) = ∫⁻ g, f g * act p.inv h g ∂μ := by
  have a (g : G) : act p f g * h g = ∫⁻ u, f (u*g)*h g ∂p :=
    (lintegral_mul_const _ (by fun_prop : Measurable (fun u ↦ f (u*g)))).symm
  have b (g : G) : f g * act p.inv h g = ∫⁻ u, f g*h (u*g) ∂p.inv :=
    (lintegral_const_mul _ (by fun_prop : Measurable (fun u ↦ h (u*g)))).symm
  simp only [a,b]
  rw [lintegral_lintegral_swap (f:=fun g u ↦ f (u*g)*h g) (by fun_prop),
    lintegral_lintegral_swap (f:=fun g u ↦ f g*h (u*g)) (by fun_prop),Measure.inv_def,
    lintegral_map (f:=fun u ↦ ∫⁻ g, f g*h (u*g) ∂μ)
      (Measurable.lintegral_prod_right (by fun_prop)) measurable_inv]
  apply lintegral_congr;intro u
  rw [←lintegral_mul_left_eq_self (μ:=μ) (fun g ↦ f g * h (u⁻¹*g)) u]
  simp only [inv_mul_cancel_left]

end BUFM.PositiveBG.Rankin.Stages
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

variable {E : Type v} {V : Type w}

def Stable (p : Measure G) (f : G → E) :=
  ∀ x : G, ∀ᵐ g ∂p, f (g*x) = f x

lemma Stable.comp {f : G → E} (h : Stable p f) (g : E → V) :
    Stable p (g ∘ f) := by
  intro x; filter_upwards [h x] with a ha
  exact congrArg g ha

lemma Stable.zip {f : G → E} {g : G → V} (h : Stable p f) (k : Stable p g)
    {T : Type*} (F : E → V → T) : Stable p (fun x ↦ F (f x) (g x)) := by
  intro x;filter_upwards [h x,k x] with a ha hb
  simp only [ha,hb]

lemma Stable.mix [SFinite p] [SFinite q] [MeasurableSpace E] [MeasurableSingletonClass E]
    {f : G → E} (hf : Measurable f) (h : Stable p f) (k : Stable q f) :
    Stable (p ⋆ₘ q) f := by
  intro x
  have hm : MeasurableSet {a : G | f (a*x) = f x} :=
    (show Measurable (fun a ↦ f (a*x)) by fun_prop) (measurableSet_singleton (f x))
  unfold Stages.mix
  rw [←Measure.prod_swap (μ:=q) (ν:=p),Measure.map_map measurable_mul measurable_swap]
  have ht : Measurable (fun z : G × G ↦ z.2*z.1) := by fun_prop
  apply (ae_map_iff ht.aemeasurable hm).mpr
  apply (Measure.ae_prod_iff_ae_ae (ht hm)).mpr
  filter_upwards [k x] with b hb
  filter_upwards [h (b*x)] with a ha
  simp only [mul_assoc,ha,hb]

def Balanced (p : Measure G) :=
  ∀ f : G → ℝ≥0∞, Measurable f → Stable p (act p f)

lemma act_mul [SFinite p] {f h : G → ℝ≥0∞} (hf : Measurable f) (hh : Stable p h) (g : G) :
    act p (fun a ↦ f a * h a) g = act p f g * h g := by
  unfold act
  rw [←lintegral_mul_const (h g) (by fun_prop : Measurable (fun a ↦ f (a*g)))]
  apply lintegral_congr_ae
  filter_upwards [hh g] with a ha
  rw [ha]

structure Window (p : Measure G) where
  w : G → ℝ≥0∞
  meas : Measurable w
  normalized : ∀ g, act p w g = 1

namespace Window

variable {μ : Measure G}

def base (D : Window p) (μ : Measure G) := μ.withDensity D.w

instance (D : Window p) [SFinite μ] : SFinite (D.base μ) := by unfold base; infer_instance

lemma formula (D : Window p) (μ : Measure G) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂D.base μ = ∫⁻ g, D.w g * f g ∂μ :=
  lintegral_withDensity_eq_lintegral_mul μ D.meas hf

theorem project (D : Window p) [SFinite p] [SFinite μ] [μ.IsMulLeftInvariant]
    (h : p.inv = p) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, act p f g ∂D.base μ = ∫⁻ g, f g ∂μ := by
  rw [D.formula μ (act_meas hf)]
  simp only [mul_comm (D.w _)]
  rw [act_adjoint hf D.meas,h]
  simp only [D.normalized,mul_one]

theorem transfer (D D' : Window p) [SFinite p] [SFinite μ] [μ.IsMulLeftInvariant]
    (h : p.inv = p) {f : G → ℝ≥0∞} (hf : Measurable f) (hs : Stable p f) :
    ∫⁻ g, f g ∂D.base μ = ∫⁻ g, f g ∂D'.base μ := by
  rw [D'.formula μ hf,←D.project h (D'.meas.mul hf)]
  simp only [act_mul D'.meas hs,D'.normalized,one_mul]

def normalize (p : Measure G) [SFinite p] (w : G → ℝ≥0∞)
    (hw : Measurable w) (h : Balanced p)
    (hp : ∀ g, act p w g ≠ 0) (hb : ∀ g, act p w g ≠ ⊤) : Window p where
  w g := w g * (act p w g)⁻¹
  meas := hw.mul (act_meas hw).inv
  normalized g := by
    rw [act_mul (h:=fun g ↦ (act p w g)⁻¹) hw ((h w hw).comp (fun c ↦ c⁻¹))]
    exact ENNReal.mul_inv_cancel (hp g) (hb g)

end Window

end BUFM.PositiveBG.Rankin.Stages
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

namespace Window

variable {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
  {ν : Measure X} [SFinite ν] {a : X → G}
  [SFinite p] [SFinite q]

lemma stationarity (D : Window p) (S : Window q)
    (ha : Measurable a) (h : p ⋆ₘ (ν.map a) = q) (hq : q.inv = q)
    {f : G → ℝ≥0∞} (hf : Measurable f) (hs : Stable p f) :
    (∫⁻ g, ∫⁻ t, f (a t*g) ∂ν ∂S.base μ) = ∫⁻ g, f g ∂D.base μ := by
  rw [D.formula μ hf,←S.project hq (D.meas.mul hf)]
  apply lintegral_congr;intro g
  rw [←h,act_mix (D.meas.mul hf),act]
  simp only [act_mul D.meas hs,D.normalized,one_mul]
  exact (lintegral_map (f:=fun u ↦ f (u*g)) (by fun_prop) ha).symm

lemma distrib (D : Window p) (S : Window q)
    (ha : Measurable a) (h : p ⋆ₘ (ν.map a) = q) (hq : q.inv = q)
    {f : G → Y} (hf : Measurable f) (hs : Stable p f) :
    ((S.base μ).prod ν).map (fun z ↦ f (a z.2 * z.1)) = (D.base μ).map f := by
  have ht : Measurable (fun z : G × X ↦ f (a z.2*z.1)) := by fun_prop
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF ht,lintegral_map hF hf,lintegral_prod _ (by fun_prop)]
  exact D.stationarity S ha h hq (hF.comp hf) (hs.comp F)

lemma integrability (D : Window p) (S : Window q)
    (ha : Measurable a) (h : p ⋆ₘ (ν.map a) = q) (hq : q.inv = q)
    {f : G → ℂ} (hf : Measurable f) (hs : Stable p f) :
    Integrable (fun z : G × X ↦ f (a z.2*z.1)) ((S.base μ).prod ν) ↔
      Integrable f (D.base μ) := by
  have ht : Measurable (fun z : G × X ↦ f (a z.2*z.1)) := by fun_prop
  have he := D.distrib (μ:=μ) S ha h hq hf hs
  apply Iff.trans (integrable_map_measure (g:=id) measurable_id.aestronglyMeasurable
    ht.aemeasurable).symm
  rw [he]
  exact integrable_map_measure (g:=id) measurable_id.aestronglyMeasurable hf.aemeasurable

lemma integral (D : Window p) (S : Window q)
    (ha : Measurable a) (h : p ⋆ₘ (ν.map a) = q) (hq : q.inv = q)
    {f : G → ℂ} (hf : Measurable f) (hs : Stable p f)
    (hi : Integrable f (D.base μ)) :
    (∫ g, ∫ t, f (a t*g) ∂ν ∂S.base μ) = ∫ g, f g ∂D.base μ := by
  have ht : Measurable (fun z : G × X ↦ f (a z.2*z.1)) := by fun_prop
  have he := D.distrib (μ:=μ) S ha h hq hf hs
  rw [←integral_prod _ ((D.integrability S ha h hq hf hs).mpr hi)]
  exact (integral_map (f:=id) ht.aemeasurable measurable_id.aestronglyMeasurable).symm.trans
    ((congrArg (fun μ ↦ ∫ x, (id x : ℂ) ∂μ) he).trans
      (integral_map hf.aemeasurable measurable_id.aestronglyMeasurable))

end Window

end BUFM.PositiveBG.Rankin.Stages
end


end


-- KMNormal
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

def Normal (p : Measure G) (a : G) :=
  ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ u, f (u*a) ∂p = ∫⁻ u, f (a*u) ∂p

lemma Normal.mix [SFinite p] [SFinite q] {a : G} (hp : Normal p a) (hq : Normal q a) :
    Normal (p ⋆ₘ q) a := by
  intro f hf
  rw [mix_int (f:=fun u ↦ f (u*a)) (by fun_prop),
    mix_int (f:=fun u ↦ f (a*u)) (by fun_prop)]
  have he : Measurable (fun u ↦ ∫⁻ v, f (u*v) ∂q) := Measurable.lintegral_prod_right
    (by fun_prop)
  have hv := hp _ he
  simp only [mul_assoc] at hv ⊢
  refine Eq.trans ?_ hv
  apply lintegral_congr;intro u
  simpa only [mul_assoc] using hq (fun v ↦ f (u*v)) (by fun_prop)

lemma Normal.swap [SFinite p] {ν : Measure X} [SFinite ν] {a : X → G} (ha : Measurable a)
    (h : ∀ x, Normal p (a x)) : p ⋆ₘ (ν.map a) = (ν.map a) ⋆ₘ p := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [mix_int hf,mix_int hf,lintegral_lintegral_swap (f:=fun u v ↦ f (u*v)) (by fun_prop)]
  have he : Measurable (fun v ↦ ∫⁻ u, f (u*v) ∂p) :=
    Measurable.lintegral_prod_right (by fun_prop)
  have ht : Measurable (fun v ↦ ∫⁻ u, f (v*u) ∂p) :=
    Measurable.lintegral_prod_right (by fun_prop)
  rw [lintegral_map he ha,lintegral_map ht ha]
  exact lintegral_congr fun x ↦ h x f hf

lemma Normal.map {ν : Measure X} {a : X → G} (ha : Measurable a) (b : G)
    {T : X → X} (ht : MeasurePreserving T ν ν)
    (h : ∀ x, a (T x)*b = b*a x) : Normal (ν.map a) b := by
  intro f hf
  rw [lintegral_map (f:=fun u ↦ f (u*b)) (by fun_prop) ha,
    lintegral_map (f:=fun u ↦ f (b*u)) (by fun_prop) ha,
    ←ht.lintegral_comp (f:=fun x ↦ f (a x*b)) (by fun_prop)]
  simp only [h]

lemma Balanced.mix [SFinite p] [SFinite q] (hp : Balanced p) (hq : Balanced q)
    (he : p ⋆ₘ q = q ⋆ₘ p) : Balanced (p ⋆ₘ q) := by
  intro f hf
  apply Stable.mix (act_meas hf)
  · rw [he,show act (q ⋆ₘ p) f = act p (act q f) from funext (act_mix hf)]
    exact hp _ (act_meas hf)
  rw [show act (p ⋆ₘ q) f = act q (act p f) from funext (act_mix hf)]
  exact hq _ (act_meas hf)

lemma Balanced.image {ν : Measure X} [SFinite ν] {a : X → G} (ha : Measurable a)
    (h : ∀ x, ∃ T : X → X, MeasurePreserving T ν ν ∧ ∀ y, a (T y) = a y*a x) :
    Balanced (ν.map a) := by
  intro f hf g
  have hm := act_meas (p:=ν.map a) hf
  apply (ae_map_iff ha.aemeasurable
    (show MeasurableSet {u | act (ν.map a) f (u*g) = act (ν.map a) f g} from
      (show Measurable (fun u ↦ act (ν.map a) f (u*g)) by fun_prop)
        (measurableSet_singleton _))).mpr
  refine Eventually.of_forall fun x ↦ ?_
  obtain ⟨T,hT,ht⟩ := h x
  rw [act,act,lintegral_map (f:=fun u ↦ f (u*(a x*g))) (by fun_prop) ha,
    lintegral_map (f:=fun u ↦ f (u*g)) (by fun_prop) ha,
    ←hT.lintegral_comp (f:=fun x ↦ f (a x*g)) (by fun_prop)]
  simp only [ht,mul_assoc]

lemma inv_image {ν : Measure X} {a : X → G} (ha : Measurable a) {T : X → X}
    (ht : MeasurePreserving T ν ν) (h : ∀ x, a (T x) = (a x)⁻¹) :
    (ν.map a).inv = ν.map a := by
  rw [Measure.inv_def,Measure.map_map measurable_inv ha,
    show Inv.inv ∘ a = a ∘ T by funext x;exact (h x).symm,
    ←Measure.map_map ha ht.measurable,ht.map_eq]

lemma mix_symmetric [SFinite p] [SFinite q] (hp : p.inv = p) (hq : q.inv = q)
    (he : p ⋆ₘ q = q ⋆ₘ p) : (p ⋆ₘ q).inv = p ⋆ₘ q := by
  rw [mix_inv,hp,hq,he]

lemma mix_ne_zero [SFinite p] [SFinite q] (hp : p ≠ 0) (hq : q ≠ 0) :
    p ⋆ₘ q ≠ 0 := by
  rw [←Measure.measure_univ_ne_zero,mix,Measure.map_apply measurable_mul MeasurableSet.univ,
    Set.preimage_univ,←Set.univ_prod_univ,Measure.prod_prod] 
  exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr hp) (Measure.measure_univ_ne_zero.mpr hq)

structure Law (p : Measure G) : Prop where
  finite : SFinite p
  nonzero : p ≠ 0
  symmetric : p.inv = p
  balanced : Balanced p

theorem Law.mix (hp : Law p) (hq : Law q) (he : p ⋆ₘ q = q ⋆ₘ p) : Law (p ⋆ₘ q) := by
  haveI := hp.finite
  haveI := hq.finite
  exact ⟨inferInstance,mix_ne_zero hp.nonzero hq.nonzero,
    mix_symmetric hp.symmetric hq.symmetric he,hp.balanced.mix hq.balanced he⟩

theorem Law.map {ν : Measure X} [SFinite ν] (hn : ν ≠ 0) {a : X → G} (ha : Measurable a)
    (h : ∀ x, ∃ T : X → X, MeasurePreserving T ν ν ∧ ∀ y, a (T y) = a y*a x)
    {T : X → X} (ht : MeasurePreserving T ν ν) (hT : ∀ x, a (T x) = (a x)⁻¹) :
    Law (ν.map a) :=
  ⟨inferInstance,mt (Measure.map_eq_zero_iff ha.aemeasurable).mp hn,
    inv_image ha ht hT,Balanced.image ha h⟩

theorem Law.dirac [MeasurableSingletonClass G] : Law (Measure.dirac (1:G)) := by
  constructor
  · infer_instance
  · simp
  · rw [Measure.inv_def,Measure.map_dirac measurable_inv,inv_one]
  intro f hf x
  filter_upwards [ae_eq_dirac (a:=(1:G)) (id:G→G)] with g hg
  change g = 1 at hg;rw [hg,one_mul]

lemma Normal.dirac [MeasurableSingletonClass G] (a : G) : Normal (Measure.dirac (1:G)) a := by
  intro f hf
  simp

structure Cover (p : Measure G) where
  w : G → ℝ≥0∞
  meas : Measurable w
  pos : ∀ g, w g ≠ 0
  small : ∀ g, act p w g ≤ 1

lemma Cover.act_pos (D : Cover p) (hp : Law p) (g : G) : act p D.w g ≠ 0 := by
  unfold act
  apply ne_of_gt
  rw [lintegral_pos_iff_support (show Measurable (fun u ↦ D.w (u*g)) from D.meas.comp (measurable_id.mul measurable_const))]
  rw [show Function.support (fun u ↦ D.w (u*g)) = Set.univ by
    ext u;simp only [Function.mem_support,Function.comp_apply,Set.mem_univ,iff_true];apply D.pos]
  exact pos_of_ne_zero (Measure.measure_univ_ne_zero.mpr hp.nonzero)

def Cover.cut (D : Cover p) (hp : Law p) : Window p :=
  letI := hp.finite
  Window.normalize p D.w D.meas hp.balanced (D.act_pos hp)
    (fun g ↦ ne_of_lt ((D.small g).trans_lt ENNReal.one_lt_top))

end BUFM.PositiveBG.Rankin.Stages
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

variable {B : Type v} {C : Type w}

def atoms (a : B → G) := Measure.sum fun i ↦ Measure.dirac (a i)

instance [Countable B] (a : B → G) : SFinite (atoms a) := by unfold atoms;infer_instance

lemma atoms_int (a : B → G) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂atoms a = ∑' i,f (a i) := by
  rw [atoms,lintegral_sum_measure]
  simp only [lintegral_dirac' _ hf]

lemma atoms_map [MeasurableSpace B] [MeasurableSingletonClass B] [Countable B]
    (a : B → G) : Measure.count.map a = atoms a := by
  apply Measure.ext_of_lintegral;intro f hf
  rw [lintegral_map hf (measurable_of_countable a),lintegral_count,atoms_int a hf]

lemma Stable.atoms [Countable B] [MeasurableSingletonClass G] {E : Type w} {f : G → E} {a : B → G}
    (h : ∀ i g, f (a i*g) = f g) : Stable (atoms a) f := by
  intro g
  rw [Stages.atoms,Measure.ae_sum_iff]
  intro i
  filter_upwards [ae_eq_dirac (a:=a i) (id:G→G)] with z hz
  change z = a i at hz
  rw [hz,h]

lemma count_equiv [MeasurableSpace B] [MeasurableSingletonClass B] [Countable B]
    (e : Equiv.Perm B) : MeasurePreserving e Measure.count Measure.count := by
  refine ⟨measurable_of_countable _,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_of_countable _),lintegral_count,lintegral_count,e.tsum_eq]

lemma atoms_law [Group B] [Countable B] (a : B →* G) : Law (atoms a) := by
  letI : MeasurableSpace B := ⊤
  letI : MeasurableSingletonClass B := ⟨fun _ ↦ trivial⟩
  rw [←atoms_map]
  refine Law.map (Measure.measure_univ_ne_zero.mp (Measure.count_ne_zero Set.univ_nonempty))
    (measurable_of_countable _) ?_ (count_equiv (Equiv.inv B)) (fun x ↦ map_inv a x)
  exact fun x ↦ ⟨_,count_equiv (Equiv.mulRight x),fun y ↦ map_mul a _ _⟩

lemma atoms_mix [Countable B] [Countable C] (a : B → G) (b : C → G) :
    atoms a ⋆ₘ atoms b = atoms (fun z : B × C ↦ a z.1*b z.2) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [mix_int hf,atoms_int _ (Measurable.lintegral_prod_right
    (by fun_prop : Measurable (Function.uncurry fun x y ↦ f (x*y)))),
    atoms_int _ hf,ENNReal.tsum_prod (f:=fun i j ↦ f (a i*b j))]
  exact tsum_congr fun i ↦ atoms_int b (by fun_prop)

lemma atoms_equiv (a : B → G) (b : C → G) (e : B ≃ C) (h : ∀ i, a i = b (e i)) :
    atoms a = atoms b := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [atoms_int _ hf,atoms_int _ hf,←e.tsum_eq]
  simp only [h]

lemma Normal.atoms [Countable B] [SFinite p] {a : B → G} (h : ∀ x, Normal p (a x)) :
    p ⋆ₘ Stages.atoms a = Stages.atoms a ⋆ₘ p := by
  letI : MeasurableSpace B := ⊤
  letI : MeasurableSingletonClass B := ⟨fun _ ↦ trivial⟩
  rw [←atoms_map]
  exact Normal.swap (measurable_of_countable _) h

lemma act_atoms {a : B → G} {f : G → ℝ≥0∞} (hf : Measurable f) (g : G) :
    act (atoms a) f g = ∑' i, f (a i*g) := atoms_int a (by fun_prop)

def Cover.rows (D : Cover q) [SFinite p] [Countable B] [Nonempty B]
    {a : B → G} (h : p ⋆ₘ atoms a = q) : Cover p where
  w := D.w
  meas := D.meas
  pos := D.pos
  small g := by
    obtain ⟨i⟩ := ‹Nonempty B›
    have he := D.small ((a i)⁻¹*g)
    conv_lhs at he => arg 1;rw [←h]
    rw [act_mix D.meas,act_atoms (act_meas D.meas)] at he
    simpa using (ENNReal.le_tsum (f:=fun j ↦ act p D.w (a j*((a i)⁻¹*g))) i).trans he

def Cover.prob (D : Cover p) [SFinite p] {ν : Measure X} [IsProbabilityMeasure ν]
    {a : X → G} (ha : Measurable a) (h : p ⋆ₘ (ν.map a) = q) : Cover q where
  w := D.w
  meas := D.meas
  pos := D.pos
  small g := by
    rw [←h,act_mix D.meas,act]
    have hi : ∀ x : G, act p D.w (x*g) ≤ 1 := fun _ ↦ D.small _
    refine (lintegral_mono hi).trans ?_
    rw [lintegral_const]
    have hu : ν.map a Set.univ ≤ 1 :=
      by rw [Measure.map_apply ha MeasurableSet.univ];simp
    simpa using hu

end BUFM.PositiveBG.Rankin.Stages
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

namespace Window
variable {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
  [SFinite p] [SFinite q] {B : Type v} [Countable B] {a : B → G}

theorem sums (D : Window p) (S : Window q)
    (h : p ⋆ₘ atoms a = q) (hq : q.inv = q)
    {f : G → ℝ≥0∞} (hf : Measurable f) (hs : Stable p f) :
    (∫⁻ g, ∑' i, f (a i*g) ∂S.base μ) = ∫⁻ g, f g ∂D.base μ := by
  letI : MeasurableSpace B := ⊤
  letI : MeasurableSingletonClass B := ⟨fun _ ↦ trivial⟩
  have he := D.stationarity (μ:=μ) (ν:=Measure.count) S
    (measurable_of_countable a) (by rwa [atoms_map]) hq hf hs
  simpa only [lintegral_count] using he

theorem series (D : Window p) (S : Window q)
    (h : p ⋆ₘ atoms a = q) (hq : q.inv = q)
    {f : G → ℂ} (hf : Measurable f) (hs : Stable p f) (hi : Integrable f (D.base μ)) :
    (∫ g, ∑' i, f (a i*g) ∂S.base μ) = ∫ g, f g ∂D.base μ := by
  letI : MeasurableSpace B := ⊤
  letI : MeasurableSingletonClass B := ⟨fun _ ↦ trivial⟩
  have h' : p ⋆ₘ Measure.count.map a = q := by rwa [atoms_map]
  have hu := (D.integrability S (measurable_of_countable a) h' hq hf hs).mpr hi
  refine Eq.trans ?_ (D.integral S (measurable_of_countable a) h' hq hf hs hi)
  apply integral_congr_ae
  filter_upwards [hu.prod_right_ae] with g hg
  rw [integral_countable' hg]
  simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]

theorem integrable_series (D : Window p) (S : Window q)
    (h : p ⋆ₘ atoms a = q) (hq : q.inv = q)
    {f : G → ℂ} (hf : Measurable f) (hs : Stable p f) :
    Integrable f (D.base μ) ↔ (∫⁻ g, ∑' i, ‖f (a i*g)‖ₑ ∂S.base μ) < ⊤ := by
  rw [D.sums S h hq (f:=fun g ↦ ‖f g‖ₑ) (by fun_prop) (hs.comp _)]
  exact ⟨fun hi ↦ hi.hasFiniteIntegral,fun hi ↦ ⟨hf.aestronglyMeasurable,hi⟩⟩

end Window

variable {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
  {ν : Measure X} [SFinite ν] {c : X → G}
  [SFinite p] [SFinite q] [SFinite r] {B : Type w} [Countable B] {a : B → G}

structure Transition (p q r : Measure G) (ν : Measure X) (c : X → G) (a : B → G) : Prop where
  column : p ⋆ₘ ν.map c = q
  rows : r ⋆ₘ atoms a = q
  symmetric : q.inv = q
  measurable : Measurable c

namespace Transition
variable (T : Transition p q r ν c a)
include T

theorem transfer (D : Window p) (S : Window q) (U : Window r)
    {f h : G → ℝ≥0∞} (hf : Measurable f) (hs : Stable p f)
    (hh : Measurable h) (ht : Stable r h)
    (he : ∀ g, (∫⁻ x, f (c x*g) ∂ν) = ∑' i, h (a i*g)) :
    ∫⁻ g, f g ∂D.base μ = ∫⁻ g, h g ∂U.base μ := by
  rw [←D.stationarity S T.measurable T.column T.symmetric hf hs,←U.sums S T.rows T.symmetric hh ht]
  exact lintegral_congr he

theorem complex (D : Window p) (S : Window q) (U : Window r)
    {f h : G → ℂ} (hf : Measurable f) (hs : Stable p f) (hi : Integrable f (D.base μ))
    (hh : Measurable h) (ht : Stable r h) (hj : Integrable h (U.base μ))
    (he : ∀ g, (∫ x, f (c x*g) ∂ν) = ∑' i, h (a i*g)) :
    ∫ g, f g ∂D.base μ = ∫ g, h g ∂U.base μ := by
  rw [←D.integral S T.measurable T.column T.symmetric hf hs hi,←U.series S T.rows T.symmetric hh ht hj]
  exact integral_congr_ae (Eventually.of_forall he)

end Transition

end BUFM.PositiveBG.Rankin.Stages
end


end
