import CoreBatch10319


-- Positive.TheCyclotomicPeriodAsASemistableBasis
section



/-! # The invertible cyclotomic period and invariance under Tate twist -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
variable {k : Type v} [Field k] {I G F R T : Type u} [Group I] [Group G]
    [Field F] [Algebra k F] [CommRing R] [Algebra k R] [Nontrivial R] [CommRing T]
    {S : I → R →ₐ[k] R} {c : I → R} {u₁ : I →* G} {ε : I → F} {d : ℕ}

def TatePeriod (S : I → R →ₐ[k] R) (χ : I → kˣ) : Prop :=
  ∃ t : Rˣ, ∀ g, S g t.val = algebraMap k R (χ g).val * t.val

variable {χ : I → kˣ} {κ : I →* F}
omit [Nontrivial R] in
theorem TatePeriod.basis (h : TatePeriod S χ) (c : I → R)
    (hκ : ∀ g, κ g = algebraMap k F (χ g).val) :
    ∃ P, Based S c κ 1 P := by
  obtain ⟨t,ht⟩ := h
  let r := (C : F ⊗[k] R →+* (F ⊗[k] R)[X]).comp (rightInc k F (R:=R))
  let Q := Units.map r.toMonoidHom t
  have hq : Based S c 1 κ Q := by
    intro g
    change C (algebraMap F _ 1) * semistable F (S g) (c g) (C (rightInc k F t.val)) =
      C (algebraMap F _ (κ g)) * C (rightInc k F t.val)
    rw [map_one,map_one,one_mul,semistable_constant,over_right,ht,map_mul,right_scalar,hκ,map_mul]
  exact ⟨_,hq.reciprocal⟩

variable [TopologicalSpace I] {δ ω ξ : I →* F} {P Q : ((F ⊗[k] R)[X])ˣ}

theorem Based.twist (h : Based S c δ ω P) (j : Based S c (δ*κ) ξ Q)
    (hf : SameFixed S) (ht : TatePeriod S χ) (hκ : ∀ g, κ g = algebraMap k F (χ g).val)
    (hw : IsLocallyConstant ω) (hx : IsLocallyConstant ξ) : ξ = ω := by
  obtain ⟨W,hw'⟩ := ht.basis c hκ
  have he := h.product hw'
  rw [mul_one] at he
  exact j.unique he hf hx hw

end BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods

end
end


-- Positive.RankOneSemistablePeriodsWithDescent
section


/-! # Rank one semistable comparison with a fixed rational period ring -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
variable {k : Type v} [Field k] {I G F R T : Type u} [Group I] [Group G]
    [Field F] [Algebra k F] [CommRing R] [Algebra k R] [Nontrivial R] [CommRing T]
    {S : I → R →ₐ[k] R} {c : I → R} {u₁ : I →* G} {ε : I → F} {d : ℕ}

variable [TopologicalSpace I]

def scalarCyc (F : Type u) [Field F] [Algebra k F] (χ : G →* kˣ) : G →* F :=
  (algebraMap k F).toMonoidHom.comp ((Units.coeHom k).comp χ)

def HasPeriod (S : I → R →ₐ[k] R) (c : I → R) (δ ω : I →* F) : Prop :=
  IsLocallyConstant ω ∧ ∃ P, Based S c δ ω P

/-- Rank one data over a finite coefficient field read in its algebraic closure.
The comparison basis after extension of scalars is a unit in the
polynomial presentation of the semistable period ring. -/
structure Table (S : I → R →ₐ[k] R) (c : I → R) (u₁ : I →* G)
    (χ : G →* kˣ) (F : Type u) [Field F] [Algebra k F] (d : ℕ) where
  [top : TopologicalSpace F]
  [hausdorff : T1Space F]
  recorded : (G →* F) → Prop
  level : (G →* F) → ℤ → ℕ
  tate : ∀ δ, recorded δ → recorded (δ * scalarCyc F χ)
  shift : ∀ δ, recorded δ → ∀ j, level (δ * scalarCyc F χ) j = level δ (j+1)
  continuous : ∀ δ, recorded δ → Continuous (δ.comp u₁)
  sen : ∀ δ, recorded δ → level δ 0 = d → level δ 1 = 0 →
    Set.Finite (Set.range (δ.comp u₁))
  comparison : ∀ δ, recorded δ → ∃ ω, HasPeriod S c (δ.comp u₁) ω

variable {χ : G →* kˣ} (D : Table S c u₁ χ F d)
omit [Nontrivial R]

def Table.action (δ : G →* F) : I →* F :=
  if h : D.recorded δ then (D.comparison δ h).choose else 1

theorem Table.has (δ : G →* F) (h : D.recorded δ) :
    HasPeriod S c (δ.comp u₁) (D.action δ) := by
  rw [Table.action,dif_pos h]
  exact (D.comparison δ h).choose_spec

end BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods

end
end


-- Positive.RankOneInertialTypesFromThePeriodBases
section


/-! # Recovering the inertia action, the scalar and the effect of a Tate twist -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open Polynomial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
variable {k : Type v} [Field k] {I G F R T : Type u} [Group I] [Group G]
    [Field F] [Algebra k F] [CommRing R] [Algebra k R] [Nontrivial R] [CommRing T]
    {S : I → R →ₐ[k] R} {c : I → R} {u₁ : I →* G} {ε : I → F} {d : ℕ}

variable [TopologicalSpace I] {χ : G →* kˣ} (D : Table S c u₁ χ F d)

theorem Table.action_of_period (hf : SameFixed S)
    {δ : G →* F} {ω : I →* F} (hd : D.recorded δ) (hw : HasPeriod S c (δ.comp u₁) ω) :
    D.action δ = ω := by
  obtain ⟨h,_,H⟩ := D.has δ hd
  obtain ⟨h',_,H'⟩ := hw
  exact H.unique H' hf h h'

theorem Table.unchanged (hf : SameFixed S) (ht : TatePeriod S (fun g ↦ χ (u₁ g)))
    (δ : G →* F) (hd : D.recorded δ) : D.action (δ * scalarCyc F χ) = D.action δ := by
  obtain ⟨hw,P,hp⟩ := D.has δ hd
  obtain ⟨hx,Q,hq⟩ := D.has _ (D.tate _ hd)
  exact hp.twist (κ:=(scalarCyc F χ).comp u₁) hq hf ht (fun _ ↦ rfl) hw hx

def Table.data (hf : SameFixed S) (ht : TatePeriod S (fun g ↦ χ (u₁ g)))
    (he : ∀ t, ε t = (scalarCyc F χ (u₁ t))⁻¹) : Data k u₁ ε d where
  onInertia := inferInstance
  top := D.top
  hausdorff := D.hausdorff
  cyc := scalarCyc F χ
  convention := he
  recorded := D.recorded
  level := D.level
  weil := D.action
  tate := D.tate
  shift := D.shift
  crystalline := D.unchanged hf ht
  continuous := D.continuous
  smooth δ hd := (D.has δ hd).1
  sen := D.sen
  ring := R
  period := inferInstance
  scalar := inferInstance
  σ := S
  fixed := hf
  vector δ hd := by
    obtain ⟨P,hp⟩ := (D.has δ hd).2
    exact hp.coefficient

end BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods

end
end


-- Positive.ChangingTheCoefficientFieldOfASemistablePeriod
section


/-! # Extension of coefficients commutes with the semistable action -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Spectral.LineScalars
open Module BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K E F R W Z T : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra k E] [Field F] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [CommRing R] [Algebra k R] [Nontrivial R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]
variable {B : Type u} [CommRing B] {U V : Submodule K W} {L : E → W →ₗ[K] W}
    {i : K ⊗[k] E →+* B}
variable {A : Type u} [CommRing A] {f : A →+* B} {P : Set B}

open CharacterPeriods Polynomial

def scalars (k E F R : Type*) [Field k] [Field E] [Field F] [CommRing R] [Algebra k E]
    [Algebra k F] [Algebra E F] [IsScalarTower k E F] [Algebra k R] :
    E ⊗[k] R →+* F ⊗[k] R :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k E F) (AlgHom.id k R)).toRingHom

def enlarge (k E F R : Type*) [Field k] [Field E] [Field F] [CommRing R] [Algebra k E]
    [Algebra k F] [Algebra E F] [IsScalarTower k E F] [Algebra k R] :
    (E ⊗[k] R)[X] →+* (F ⊗[k] R)[X] :=
  mapRingHom (scalars k E F R)

omit [Nontrivial R] in
theorem enlarge_apply (x : (E ⊗[k] R)[X]) :
    enlarge k E F R x = x.map (scalars k E F R) := rfl

omit [Nontrivial R] in
theorem scalars_over (σ : R →ₐ[k] R) (x : E ⊗[k] R) :
    scalars k E F R (over E σ x) = over F σ (scalars k E F R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

omit [Nontrivial R] in
theorem enlarge_right (a : R) :
    enlarge k E F R (C (1 ⊗ₜ[k] a)) = C (1 ⊗ₜ[k] a) := by
  rw [enlarge_apply,map_C]
  change C (algebraMap E F 1 ⊗ₜ[k] a) = _
  rw [map_one]

omit [Nontrivial R] in
theorem enlarge_left (a : E) :
    enlarge k E F R (C (algebraMap E _ a)) = C (algebraMap F _ (algebraMap E F a)) := by
  rw [enlarge_apply,map_C]
  rfl

omit [Nontrivial R] in
theorem enlarge_action (σ : R →ₐ[k] R) (a : R) (x : (E ⊗[k] R)[X]) :
    enlarge k E F R (semistable E σ a x) = semistable F σ a (enlarge k E F R x) := by
  suffices h : (enlarge k E F R).comp (semistable E σ a) =
      (semistable F σ a).comp (enlarge k E F R) from DFunLike.congr_fun h x
  apply Polynomial.ringHom_ext
  · intro b
    rw [RingHom.comp_apply,RingHom.comp_apply,semistable_constant,enlarge_apply,map_C,enlarge_apply,map_C,semistable_constant,scalars_over]
  · have he (T : Type u) [Field T] [Algebra k T] :
        semistable T σ a X = X + C (1 ⊗ₜ[k] a) := by
      change ((X.map (over T σ)).comp _) = _
      rw [map_X,X_comp]
    rw [RingHom.comp_apply,RingHom.comp_apply,he,map_add,enlarge_right,
      show enlarge k E F R X = X by rw [enlarge_apply,map_X],he]

end BUFM.Periods.Weil.Splitting.Spectral.LineScalars

end
end
